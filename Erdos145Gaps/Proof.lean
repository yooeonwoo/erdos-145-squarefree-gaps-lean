/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos145Gaps.Defs
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev

/-!
# Moments of Gaps Between Squarefree Numbers for $0 \le \alpha \le 2$ (Erdős 1951)

We prove `Erdos145.erdos_145.variants.le_two`: for every $\alpha \in [0, 2]$, the limit
$$
\lim_{x \to \infty} \frac{1}{x} \sum_{s_n \le x} (s_{n+1} - s_n)^\alpha
$$
exists, where $s_0 < s_1 < \cdots$ is the sequence of squarefree positive integers.

Our proof follows Erdős (1951):
1. For each fixed gap $d \ge 1$, approximating squarefreeness by avoiding squares of primes
   $p \le y$ yields a periodic predicate modulo $\prod_{p \le y} p^2$, and the error from primes
   $p > y$ is bounded by $(d + 1)(x + d)/y$, showing that the density $c_d = \lim_{x \to \infty}
   N_d(x) / x$ exists by the Cauchy criterion.
2. Using Chebyshev's upper bound $\pi(t) \le C_0 t / \log t$, we prove the prime-square tail
   bound $\sum_{M < p \le N} 1/p^2 \le 4 C_0 / (M \log M)$ by dyadic decomposition.
3. For any dyadic scale $L \ge L_0$, every gap $(s_n, s_{n+1})$ of length in $[L, 2L)$ has at
   least $L/6$ elements not divisible by $p^2$ for any prime $p \le M(L) \asymp L \log L$, hence
   divisible by $p^2$ for some prime $p > M(L)$. Summing over disjoint gaps inside $[1, 2x]$
   yields $t_L(x) \ll x / (L^2 (\log L)^2)$, so the quadratic tail
   $\frac{1}{x} \sum_{s_n \le x,\, s_{n+1}-s_n \ge D} (s_{n+1} - s_n)^2$ is uniformly small for
   large $D$.
4. Since $(s_{n+1} - s_n)^\alpha \le (s_{n+1} - s_n)^2$ for $\alpha \in [0, 2]$, splitting at
   height $D$ shows the full average is Cauchy as $x \to \infty$, hence converges in $\mathbb{R}$.
-/

namespace Erdos145Proof

open Filter Finset
open scoped Topology

section Helpers

/-- Elementary telescoping bound: `∑ k ∈ Ioc a b, 1 / (k : ℝ)^2 ≤ 1 / (a : ℝ)` for `a ≥ 1`. -/
private lemma sum_inv_sq_Ioc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hab
    have htel : ∑ k ∈ Finset.Ioc a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
        1 / (a : ℝ) - 1 / (b : ℝ) := by
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases hba : b ≤ a
        · have heq : b = a := by omega
          subst heq
          have hIoc : Finset.Ioc b (b + 1) = {b + 1} := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          rw [hIoc, Finset.sum_singleton]
          simp
        · push Not at hba
          have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnotmem : b + 1 ∉ Finset.Ioc a b := by simp
          rw [hIoc, Finset.sum_insert hnotmem, ih hba]
          simp only [Nat.add_sub_cancel]
          ring
    have hstep : ∀ k ∈ Finset.Ioc a b,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk1 : a < k := (Finset.mem_Ioc.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        have : 0 < k - 1 := by omega
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [div_sub_div _ _ hkm1_pos.ne' hk_pos.ne', hcast]
      have hnum : 1 * (k : ℝ) - ((k : ℝ) - 1) * 1 = 1 := by ring
      rw [hnum]
      apply one_div_le_one_div_of_le (mul_pos (by linarith) hk_pos)
      nlinarith
    calc
      ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Ioc a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum hstep
      _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htel
      _ ≤ 1 / (a : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
            linarith

/-- Cauchy criterion for existence of a limit along `atTop : Filter ℝ`. -/
private lemma exists_tendsto_of_cauchy_atTop (f : ℝ → ℝ)
    (hc : ∀ ε > 0, ∃ X : ℝ, ∀ x ≥ X, ∀ y ≥ X, |f x - f y| < ε) :
    ∃ β : ℝ, atTop.Tendsto f (𝓝 β) := by
  have hCauchy : Cauchy (Filter.map f atTop) := by
    rw [cauchy_iff]
    refine ⟨Filter.map_neBot, ?_⟩
    intro s hs
    rw [Metric.mem_uniformity_dist] at hs
    obtain ⟨ε, hε, hεs⟩ := hs
    obtain ⟨X, hX⟩ := hc ε hε
    refine ⟨f '' Set.Ici X, Filter.image_mem_map (Filter.mem_atTop X), ?_⟩
    rintro ⟨a, b⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    exact hεs (by simpa [Real.dist_eq] using hX x hx y hy)
  exact CompleteSpace.complete hCauchy

/-- Number of multiples of `q ≥ 1` inside `Icc 1 M` is at most `M / q`. -/
private lemma card_Icc_dvd_le (M q : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 M).filter (fun m => q ∣ m)).card ≤ M / q := by
  have hsub : (Finset.Icc 1 M).filter (fun m => q ∣ m) ⊆
      (Finset.Icc 1 (M / q)).image (fun k => q * k) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmM⟩, k, rfl⟩ := hm
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hm1
    · exact (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hmM)
  calc
    ((Finset.Icc 1 M).filter (fun m => q ∣ m)).card
        ≤ ((Finset.Icc 1 (M / q)).image (fun k => q * k)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (M / q)).card := Finset.card_image_le
    _ = M / q := by simp

/-- Number of multiples of `q ≥ 1` in any interval `Ico a (a + K)` is at most `K / q + 1`. -/
private lemma card_Ico_dvd_le (a K q : ℕ) (hq : 0 < q) :
    ((Finset.Ico a (a + K)).filter (fun m => q ∣ m)).card ≤ K / q + 1 := by
  let S := (Finset.Ico a (a + K)).filter (fun m => q ∣ m)
  by_cases hS : S.Nonempty
  · let m₀ := S.min' hS
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hS
    have hm₀_a : a ≤ m₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₀_mem).1).1
    have hm₀_dvd : q ∣ m₀ := (Finset.mem_filter.mp hm₀_mem).2
    have hsub : S ⊆ (Finset.Icc 0 (K / q)).image (fun j => m₀ + q * j) := by
      intro m hm
      have hge : m₀ ≤ m := Finset.min'_le S m hm
      have hlt : m < a + K := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
      have hdvd : q ∣ m := (Finset.mem_filter.mp hm).2
      have hsub_dvd : q ∣ m - m₀ := Nat.dvd_sub hdvd hm₀_dvd
      obtain ⟨j, hj⟩ := hsub_dvd
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, ?_⟩, by omega⟩
      have hqj : q * j ≤ K := by omega
      exact (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hqj)
    calc
      S.card ≤ ((Finset.Icc 0 (K / q)).image (fun j => m₀ + q * j)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 0 (K / q)).card := Finset.card_image_le
      _ = K / q + 1 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change S.card ≤ K / q + 1
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _

/-- Number of integers `m ∈ Icc 1 M` with `q ∣ m + j` is at most `(M + j) / q`. -/
private lemma card_Icc_add_dvd_le (M j q : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 M).filter (fun m => q ∣ m + j)).card ≤ (M + j) / q := by
  have hmap : ((Finset.Icc 1 M).filter (fun m => q ∣ m + j)).card ≤
      ((Finset.Icc 1 (M + j)).filter (fun t => q ∣ t)).card := by
    refine Finset.card_le_card_of_injOn (fun m => m + j) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, hm.2⟩
    · intro m₁ _ m₂ _ h
      dsimp at h
      omega
  exact hmap.trans (card_Icc_dvd_le (M + j) q hq)

/-- Squarefree characterization in terms of prime squares, valid for all `m : ℕ`. -/
private lemma squarefree_iff_forall_prime_sq (m : ℕ) :
    Squarefree m ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp [sq]

/-- Union bound for finite sums of nonnegative real-valued functions. -/
private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤
        (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg (fun a _ => hf a)
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

end Helpers

section GapDensity

/-- `m` is not divisible by `p^2` for any prime `p ≤ y`. -/
private def SF (y m : ℕ) : Prop :=
  ∀ p ∈ Finset.Icc 1 y, p.Prime → ¬ p ^ 2 ∣ m

private instance (y m : ℕ) : Decidable (SF y m) := by
  unfold SF; infer_instance

/-- Period `∏_{p ≤ y} p^2`. -/
private def P (y : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ 2

private lemma P_pos (y : ℕ) : 0 < P y := by
  unfold P
  apply Finset.prod_pos
  intro p hp
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  exact pow_pos hp'.pos 2

private lemma SF_periodic (y m : ℕ) : SF y (m + P y) ↔ SF y m := by
  unfold SF
  constructor <;> intro h p hp hpr hdvd
  · have hp_mem : p ∈ (Finset.Icc 1 y).filter Nat.Prime := Finset.mem_filter.mpr ⟨hp, hpr⟩
    have hpP : p ^ 2 ∣ P y := Finset.dvd_prod_of_mem (fun q => q ^ 2) hp_mem
    exact h p hp hpr (dvd_add hdvd hpP)
  · have hp_mem : p ∈ (Finset.Icc 1 y).filter Nat.Prime := Finset.mem_filter.mpr ⟨hp, hpr⟩
    have hpP : p ^ 2 ∣ P y := Finset.dvd_prod_of_mem (fun q => q ^ 2) hp_mem
    exact h p hp hpr ((Nat.dvd_add_left hpP).mp hdvd)

private lemma SF_of_squarefree {y m : ℕ} (hm : Squarefree m) : SF y m := by
  intro p _ hpr
  exact (squarefree_iff_forall_prime_sq m).mp hm p hpr

/-- Exact squarefree gap predicate: `m` and `m + d` are squarefree with no squarefree in between. -/
private def E (d m : ℕ) : Prop :=
  Squarefree m ∧ Squarefree (m + d) ∧ ∀ j ∈ Finset.Ioo 0 d, ¬ Squarefree (m + j)

/-- Truncated squarefree gap predicate modulo primes `≤ y`. -/
private def Ey (y d m : ℕ) : Prop :=
  SF y m ∧ SF y (m + d) ∧ ∀ j ∈ Finset.Ioo 0 d, ¬ SF y (m + j)

private instance (y d m : ℕ) : Decidable (Ey y d m) := by
  unfold Ey; infer_instance

private lemma Ey_periodic (y d m : ℕ) : Ey y d (m + P y) ↔ Ey y d m := by
  unfold Ey
  have h0 : SF y (m + P y) ↔ SF y m := SF_periodic y m
  have hd : SF y (m + P y + d) ↔ SF y (m + d) := by
    rw [show m + P y + d = m + d + P y by omega]; exact SF_periodic y (m + d)
  have hj : ∀ j, SF y (m + P y + j) ↔ SF y (m + j) := fun j => by
    rw [show m + P y + j = m + j + P y by omega]; exact SF_periodic y (m + j)
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨h0.mp a, hd.mp b, fun j hjm => mt (hj j).mpr (c j hjm)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨h0.mpr a, hd.mpr b, fun j hjm => mt (hj j).mp (c j hjm)⟩

/-- Any periodic predicate on `ℕ` with period `q > 0` has an asymptotic density. -/
private lemma periodic_count_tendsto (Q : ℕ → Prop) [DecidablePred Q] (q : ℕ) (hq : 0 < q)
    (hper : ∀ m, Q (m + q) ↔ Q m) :
    Tendsto (fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter Q).card : ℝ) / x) atTop
      (𝓝 ((((Finset.Icc 1 q).filter Q).card : ℝ) / (q : ℝ))) := by
  have hper_mul : ∀ k m, Q (m + k * q) ↔ Q m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [show m + (k + 1) * q = (m + k * q) + q by ring, hper, ih]
  let r : ℕ := ((Finset.Icc 1 q).filter Q).card
  have hblock : ∀ k : ℕ, ((Finset.Icc 1 (k * q)).filter Q).card = k * r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hkq : (k + 1) * q = k * q + q := by ring
      have hsplit : Finset.Icc 1 ((k + 1) * q) =
          Finset.Icc 1 (k * q) ∪ Finset.Icc (k * q + 1) ((k + 1) * q) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (k * q)) (Finset.Icc (k * q + 1) ((k + 1) * q)) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
      have hshift : ((Finset.Icc (k * q + 1) ((k + 1) * q)).filter Q).card = r := by
        symm
        refine Finset.card_nbij (fun m => m + k * q) ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact ⟨⟨by omega, by omega⟩, (hper_mul k m).mpr hm.2⟩
        · intro m₁ _ m₂ _ h
          dsimp at h
          omega
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
          refine ⟨m - k * q, ?_, by dsimp; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hEq : m - k * q + k * q = m := by omega
          exact (hper_mul k (m - k * q)).mp (by rw [hEq]; exact hm.2)
      rw [hshift]; ring
  have hbound : ∀ M : ℕ,
      |(((Finset.Icc 1 M).filter Q).card : ℝ) - ((r : ℝ) / (q : ℝ)) * (M : ℝ)| ≤ (q : ℝ) := by
    intro M
    let k := M / q
    have hk1 : k * q ≤ M := Nat.div_mul_le_self M q
    have hk2 : M ≤ (k + 1) * q := by
      have hlt : M < k * q + q := Nat.lt_div_mul_add (a := M) hq
      have hkq : (k + 1) * q = k * q + q := by ring
      omega
    have hlo : k * r ≤ ((Finset.Icc 1 M).filter Q).card := by
      rw [← hblock k]
      apply Finset.card_le_card
      apply Finset.filter_subset_filter
      intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    have hhi : ((Finset.Icc 1 M).filter Q).card ≤ (k + 1) * r := by
      rw [← hblock (k + 1)]
      apply Finset.card_le_card
      apply Finset.filter_subset_filter
      intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    have hr_le : r ≤ q := by
      calc r ≤ (Finset.Icc 1 q).card := Finset.card_filter_le _ _
        _ = q := by simp
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hloR : (k : ℝ) * (r : ℝ) ≤ (((Finset.Icc 1 M).filter Q).card : ℝ) := by exact_mod_cast hlo
    have hhiR : (((Finset.Icc 1 M).filter Q).card : ℝ) ≤ ((k : ℝ) + 1) * (r : ℝ) := by
      exact_mod_cast hhi
    have hM1 : (k : ℝ) * (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk1
    have hM2 : (M : ℝ) ≤ ((k : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hk2
    have hrR : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_le
    have hrm1 : (k : ℝ) * (r : ℝ) ≤ ((r : ℝ) / (q : ℝ)) * (M : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq_pos]
      nlinarith
    have hrm2 : ((r : ℝ) / (q : ℝ)) * (M : ℝ) ≤ ((k : ℝ) + 1) * (r : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
      nlinarith
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (((q : ℝ) + 1) / ε + 1), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := by linarith
  have hfl1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfl2 : x - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hr_le : (r : ℝ) / (q : ℝ) ≤ 1 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [div_le_one hq_pos]
    have : r ≤ q := by calc r ≤ (Finset.Icc 1 q).card := Finset.card_filter_le _ _
      _ = q := by simp
    exact_mod_cast this
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) / (q : ℝ) := by positivity
  have hdiff : |(((Finset.Icc 1 ⌊x⌋₊).filter Q).card : ℝ) - ((r : ℝ) / (q : ℝ)) * x| ≤
      (q : ℝ) + 1 := by
    have hb := hbound ⌊x⌋₊
    have hstep : |((r : ℝ) / (q : ℝ)) * (⌊x⌋₊ : ℝ) - ((r : ℝ) / (q : ℝ)) * x| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hr_nonneg, abs_of_nonpos (by linarith)]
      nlinarith
    calc
      |(((Finset.Icc 1 ⌊x⌋₊).filter Q).card : ℝ) - ((r : ℝ) / (q : ℝ)) * x|
          = |((((Finset.Icc 1 ⌊x⌋₊).filter Q).card : ℝ) - ((r : ℝ) / (q : ℝ)) * (⌊x⌋₊ : ℝ)) +
              (((r : ℝ) / (q : ℝ)) * (⌊x⌋₊ : ℝ) - ((r : ℝ) / (q : ℝ)) * x)| := by ring_nf
      _ ≤ |(((Finset.Icc 1 ⌊x⌋₊).filter Q).card : ℝ) - ((r : ℝ) / (q : ℝ)) * (⌊x⌋₊ : ℝ)| +
            |((r : ℝ) / (q : ℝ)) * (⌊x⌋₊ : ℝ) - ((r : ℝ) / (q : ℝ)) * x| := abs_add_le _ _
      _ ≤ (q : ℝ) + 1 := by linarith
  rw [Real.dist_eq]
  have heq : (((Finset.Icc 1 ⌊x⌋₊).filter Q).card : ℝ) / x - (r : ℝ) / (q : ℝ) =
      ((((Finset.Icc 1 ⌊x⌋₊).filter Q).card : ℝ) - ((r : ℝ) / (q : ℝ)) * x) / x := by
    field_simp
  rw [heq, abs_div, abs_of_pos hx_pos, div_lt_iff₀ hx_pos]
  have hxbig : ((q : ℝ) + 1) / ε + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hqε : (q : ℝ) + 1 < ε * x := by
    have : (q : ℝ) + 1 = ε * (((q : ℝ) + 1) / ε) := by field_simp
    nlinarith
  linarith

/-- Symmetric difference bound between exact gap count and `y`-truncated gap count. -/
private lemma abs_gap_count_sub_truncated_le (d y M : ℕ) (hy : 1 ≤ y) :
    letI := Classical.decPred (E d)
    |(((Finset.Icc 1 M).filter (E d)).card : ℝ) -
      (((Finset.Icc 1 M).filter (Ey y d)).card : ℝ)| ≤
      ((d + 1 : ℕ) : ℝ) * ((M + d : ℕ) : ℝ) / (y : ℝ) := by
  classical
  let S1 := (Finset.Icc 1 M).filter (E d)
  let S2 := (Finset.Icc 1 M).filter (Ey y d)
  let Bad := (Finset.Icc 1 M).filter (fun m =>
    ∃ j ∈ Finset.Icc 0 d, ∃ p ∈ Finset.Ioc y (M + d), p.Prime ∧ p ^ 2 ∣ m + j)
  have hdiff_bad : ∀ m ∈ Finset.Icc 1 M, (E d m ↔ Ey y d m) ∨ m ∈ Bad := by
    intro m hm
    by_cases hbad : m ∈ Bad
    · exact Or.inr hbad
    · left
      have hsf_eq : ∀ j ∈ Finset.Icc 0 d, Squarefree (m + j) ↔ SF y (m + j) := by
        intro j hj
        constructor
        · exact SF_of_squarefree
        · intro hsf
          rw [squarefree_iff_forall_prime_sq]
          intro p hpr hdvd
          by_cases hpy : p ≤ y
          · exact hsf p (Finset.mem_Icc.mpr ⟨hpr.one_le, hpy⟩) hpr hdvd
          · exfalso
            apply hbad
            rw [Finset.mem_filter]
            refine ⟨hm, j, hj, p, Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, hpr, hdvd⟩
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
            have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
            have hple : p ^ 2 ≤ m + j := Nat.le_of_dvd (by omega) hdvd
            have hp_le_sq : p ≤ p ^ 2 := by nlinarith
            omega
      unfold E Ey
      have h0 := hsf_eq 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩)
      simp only [add_zero] at h0
      have hd := hsf_eq d (Finset.mem_Icc.mpr ⟨Nat.zero_le d, le_rfl⟩)
      constructor
      · rintro ⟨a, b, c⟩
        refine ⟨h0.mp a, hd.mp b, fun j hj => ?_⟩
        have hj' : j ∈ Finset.Icc 0 d := by
          simp only [Finset.mem_Ioo, Finset.mem_Icc] at hj ⊢; omega
        exact mt (hsf_eq j hj').mpr (c j hj)
      · rintro ⟨a, b, c⟩
        refine ⟨h0.mpr a, hd.mpr b, fun j hj => ?_⟩
        have hj' : j ∈ Finset.Icc 0 d := by
          simp only [Finset.mem_Ioo, Finset.mem_Icc] at hj ⊢; omega
        exact mt (hsf_eq j hj').mp (c j hj)
  have hS1_sub : S1 \ S2 ⊆ Bad := by
    intro m hm
    rw [Finset.mem_sdiff] at hm
    have hmem : m ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hm.1).1
    rcases hdiff_bad m hmem with hiff | hbad
    · exfalso
      exact hm.2 (Finset.mem_filter.mpr ⟨hmem, hiff.mp (Finset.mem_filter.mp hm.1).2⟩)
    · exact hbad
  have hS2_sub : S2 \ S1 ⊆ Bad := by
    intro m hm
    rw [Finset.mem_sdiff] at hm
    have hmem : m ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hm.1).1
    rcases hdiff_bad m hmem with hiff | hbad
    · exfalso
      exact hm.2 (Finset.mem_filter.mpr ⟨hmem, hiff.mpr (Finset.mem_filter.mp hm.1).2⟩)
    · exact hbad
  have hcard_diff : |(S1.card : ℝ) - (S2.card : ℝ)| ≤ (Bad.card : ℝ) := by
    have h1 : S1.card ≤ S2.card + (S1 \ S2).card := by
      have : S1 ⊆ S2 ∪ (S1 \ S2) := fun x hx => by
        by_cases hx2 : x ∈ S2
        · exact Finset.mem_union_left _ hx2
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx2⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have h2 : S2.card ≤ S1.card + (S2 \ S1).card := by
      have : S2 ⊆ S1 ∪ (S2 \ S1) := fun x hx => by
        by_cases hx1 : x ∈ S1
        · exact Finset.mem_union_left _ hx1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx1⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have hb1 : (S1 \ S2).card ≤ Bad.card := Finset.card_le_card hS1_sub
    have hb2 : (S2 \ S1).card ≤ Bad.card := Finset.card_le_card hS2_sub
    have h1R : (S1.card : ℝ) ≤ (S2.card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast (show S1.card ≤ S2.card + Bad.card by omega)
    have h2R : (S2.card : ℝ) ≤ (S1.card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast (show S2.card ≤ S1.card + Bad.card by omega)
    rw [abs_le]
    constructor <;> linarith
  have hBad_card : (Bad.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * ((M + d : ℕ) : ℝ) / (y : ℝ) := by
    have hBad_sub : Bad ⊆ (Finset.Icc 0 d).biUnion fun j =>
        (Finset.Ioc y (M + d)).biUnion fun p =>
          (Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m + j) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨hmI, j, hj, p, hp, _, hdvd⟩ := hm
      rw [Finset.mem_biUnion]
      refine ⟨j, hj, Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hmI, hdvd⟩⟩⟩
    have hle1 : Bad.card ≤ ∑ j ∈ Finset.Icc 0 d, ∑ p ∈ Finset.Ioc y (M + d),
        ((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m + j)).card := by
      calc
        Bad.card ≤ _ := Finset.card_le_card hBad_sub
        _ ≤ ∑ j ∈ Finset.Icc 0 d, ((Finset.Ioc y (M + d)).biUnion fun p =>
            (Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m + j)).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.Icc 0 d, ∑ p ∈ Finset.Ioc y (M + d),
            ((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m + j)).card :=
            Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
    have hle2 : (Bad.card : ℝ) ≤ ∑ j ∈ Finset.Icc 0 d, ∑ p ∈ Finset.Ioc y (M + d),
        ((M + d : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      have hcast : (Bad.card : ℝ) ≤ ∑ j ∈ Finset.Icc 0 d, ∑ p ∈ Finset.Ioc y (M + d),
          (((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m + j)).card : ℝ) := by exact_mod_cast hle1
      refine hcast.trans (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => ?_)
      have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hp).1; omega
      have hdiv := card_Icc_add_dvd_le M j (p ^ 2) (pow_pos hp_pos 2)
      have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
      have hle_div : (M + j) / p ^ 2 ≤ (M + d) / p ^ 2 := Nat.div_le_div_right (by omega)
      have hnat : ((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m + j)).card ≤ (M + d) / p ^ 2 :=
        hdiv.trans hle_div
      calc
        (((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m + j)).card : ℝ)
            ≤ (((M + d) / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        _ ≤ ((M + d : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = ((M + d : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by push_cast; ring
    calc
      (Bad.card : ℝ)
          ≤ ∑ _j ∈ Finset.Icc 0 d, ∑ p ∈ Finset.Ioc y (M + d),
              ((M + d : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := hle2
      _ = ((d + 1 : ℕ) : ℝ) * (((M + d : ℕ) : ℝ) *
            ∑ p ∈ Finset.Ioc y (M + d), (1 : ℝ) / (p : ℝ) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
            congr 1
            rw [← Finset.mul_sum]
      _ ≤ ((d + 1 : ℕ) : ℝ) * (((M + d : ℕ) : ℝ) * (1 / (y : ℝ))) := by
            gcongr
            exact sum_inv_sq_Ioc_le y (M + d) hy
      _ = ((d + 1 : ℕ) : ℝ) * ((M + d : ℕ) : ℝ) / (y : ℝ) := by ring
  exact hcard_diff.trans hBad_card

/-- For every fixed `d ≥ 1`, the asymptotic density of squarefree gaps of length `d` exists. -/
private lemma exists_gap_density (d : ℕ) :
    letI := Classical.decPred (E d)
    ∃ c : ℝ, Tendsto (fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter (E d)).card : ℝ) / x) atTop (𝓝 c) := by
  classical
  apply exists_tendsto_of_cauchy_atTop
  intro ε hε
  obtain ⟨y, hy_gt⟩ := exists_nat_gt (6 * ((d + 1 : ℕ) : ℝ) / ε + 1)
  have hy1 : 1 ≤ y := by
    have h0 : (0 : ℝ) < 6 * ((d + 1 : ℕ) : ℝ) / ε := by positivity
    have : (1 : ℝ) < (y : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hy_bound : ((d + 1 : ℕ) : ℝ) * 2 / (y : ℝ) < ε / 3 := by
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    rw [div_lt_iff₀ hy_pos]
    have h6 : 6 * ((d + 1 : ℕ) : ℝ) / ε < (y : ℝ) := by linarith
    have hmul : 6 * ((d + 1 : ℕ) : ℝ) < (y : ℝ) * ε := (div_lt_iff₀ hε).mp h6
    linarith
  have htend := periodic_count_tendsto (Ey y d) (P y) (P_pos y) (Ey_periodic y d)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨X₁, hX₁⟩ := htend (ε / 6) (by linarith)
  refine ⟨max X₁ (max 1 (d : ℝ)), fun x₁ hx₁ x₂ hx₂ => ?_⟩
  have herr : ∀ x : ℝ, max 1 (d : ℝ) ≤ x →
      |(((Finset.Icc 1 ⌊x⌋₊).filter (E d)).card : ℝ) / x -
        (((Finset.Icc 1 ⌊x⌋₊).filter (Ey y d)).card : ℝ) / x| < ε / 3 := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hxd : (d : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hx_pos : 0 < x := by linarith
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    rw [← sub_div, abs_div, abs_of_pos hx_pos]
    have habs := abs_gap_count_sub_truncated_le d y ⌊x⌋₊ hy1
    have hMd : ((⌊x⌋₊ + d : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
    calc
      |(((Finset.Icc 1 ⌊x⌋₊).filter (E d)).card : ℝ) -
          (((Finset.Icc 1 ⌊x⌋₊).filter (Ey y d)).card : ℝ)| / x
          ≤ (((d + 1 : ℕ) : ℝ) * ((⌊x⌋₊ + d : ℕ) : ℝ) / (y : ℝ)) / x := by
            gcongr
      _ ≤ (((d + 1 : ℕ) : ℝ) * (2 * x) / (y : ℝ)) / x := by
            gcongr
      _ = ((d + 1 : ℕ) : ℝ) * 2 / (y : ℝ) := by field_simp
      _ < ε / 3 := hy_bound
  have he1 := herr x₁ (le_trans (le_max_right _ _) hx₁)
  have he2 := herr x₂ (le_trans (le_max_right _ _) hx₂)
  have hc1 := hX₁ x₁ (le_trans (le_max_left _ _) hx₁)
  have hc2 := hX₁ x₂ (le_trans (le_max_left _ _) hx₂)
  rw [Real.dist_eq] at hc1 hc2
  have htr : |(((Finset.Icc 1 ⌊x₁⌋₊).filter (Ey y d)).card : ℝ) / x₁ -
      (((Finset.Icc 1 ⌊x₂⌋₊).filter (Ey y d)).card : ℝ) / x₂| < ε / 3 := by
    calc
      _ = |((((Finset.Icc 1 ⌊x₁⌋₊).filter (Ey y d)).card : ℝ) / x₁ -
              (((Finset.Icc 1 (P y)).filter (Ey y d)).card : ℝ) / (P y : ℝ)) -
            ((((Finset.Icc 1 ⌊x₂⌋₊).filter (Ey y d)).card : ℝ) / x₂ -
              (((Finset.Icc 1 (P y)).filter (Ey y d)).card : ℝ) / (P y : ℝ))| := by ring_nf
      _ ≤ _ + _ := abs_sub _ _
      _ < ε / 6 + ε / 6 := add_lt_add hc1 hc2
      _ = ε / 3 := by ring
  let a1 := (((Finset.Icc 1 ⌊x₁⌋₊).filter (E d)).card : ℝ) / x₁
  let b1 := (((Finset.Icc 1 ⌊x₁⌋₊).filter (Ey y d)).card : ℝ) / x₁
  let a2 := (((Finset.Icc 1 ⌊x₂⌋₊).filter (E d)).card : ℝ) / x₂
  let b2 := (((Finset.Icc 1 ⌊x₂⌋₊).filter (Ey y d)).card : ℝ) / x₂
  have htri : |a1 - a2| ≤ |a1 - b1| + |b1 - b2| + |b2 - a2| := by
    calc
      |a1 - a2| = |(a1 - b1 + (b1 - b2)) + (b2 - a2)| := by ring_nf
      _ ≤ |a1 - b1 + (b1 - b2)| + |b2 - a2| := abs_add_le _ _
      _ ≤ (|a1 - b1| + |b1 - b2|) + |b2 - a2| := add_le_add (abs_add_le _ _) le_rfl
  change |a1 - a2| < ε
  rw [abs_sub_comm b2 a2] at htri
  linarith

end GapDensity

section PrimeTail

/-- Dyadic prime-square tail bound derived from Chebyshev's upper bound `π(x) ≤ C₀ x / log x`. -/
private lemma prime_sq_tail_bound :
    ∃ (C₀ : ℝ) (X₀ : ℝ), 1 < C₀ ∧ 4 ≤ X₀ ∧
      (∀ t : ℝ, X₀ ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C₀ * t / Real.log t) ∧
      (∀ M N : ℕ, X₀ ≤ (M : ℝ) →
        ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
          4 * C₀ / ((M : ℝ) * Real.log M)) := by
  let C₀ : ℝ := Real.log 4 + 1
  have hC₀ : 1 < C₀ := by
    dsimp [C₀]
    have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hev := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₁, hX₁⟩ := hev
  let X₀ : ℝ := max 4 X₁
  have hX₀_ge4 : 4 ≤ X₀ := le_max_left _ _
  have hpi : ∀ t : ℝ, X₀ ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C₀ * t / Real.log t := fun t ht =>
    hX₁ t (le_trans (le_max_right _ _) ht)
  refine ⟨C₀, X₀, hC₀, hX₀_ge4, hpi, ?_⟩
  intro M N hM
  have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := le_trans hX₀_ge4 hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  let K : ℕ := N
  have hcov : (Finset.Ioc M N).filter Nat.Prime ⊆
      (Finset.range K).biUnion fun j =>
        (Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hMp, hpN⟩, hpr⟩ := hp
    have hM1 : 1 ≤ M := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
    have hex : ∃ j, j < K ∧ 2 ^ j * M < p ∧ p ≤ 2 ^ (j + 1) * M := by
      have h2K : p ≤ 2 ^ K * M := by
        have h1 : K < 2 ^ K := Nat.lt_two_pow_self
        have h2 : K ≤ 2 ^ K * M := le_trans (le_of_lt h1) (Nat.le_mul_of_pos_right _ (by omega))
        omega
      let S := (Finset.range (K + 1)).filter (fun j => p ≤ 2 ^ j * M)
      have hKne : S.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self K), h2K⟩⟩
      let j1 := S.min' hKne
      have hj1_mem : j1 ∈ S := Finset.min'_mem S hKne
      have hj1_le : p ≤ 2 ^ j1 * M := (Finset.mem_filter.mp hj1_mem).2
      have hj1_ne0 : j1 ≠ 0 := by
        intro h0; rw [h0] at hj1_le; simp at hj1_le; omega
      refine ⟨j1 - 1, ?_, ?_, ?_⟩
      · have hj1_lt : j1 < K + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj1_mem).1
        omega
      · by_contra hle
        push Not at hle
        have hmem : j1 - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj1_mem).1; omega), hle⟩
        have := Finset.min'_le S (j1 - 1) hmem
        omega
      · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj1_ne0)]
    obtain ⟨j, hjK, hlo, hhi⟩ := hex
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_range.mpr hjK, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hpr⟩⟩
  have hsum_le : ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ j ∈ Finset.range K,
        ∑ p ∈ (Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M)).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ p ∈ (Finset.range K).biUnion (fun j =>
            (Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M)).filter Nat.Prime),
            (1 : ℝ) / (p : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ _ := sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
  have hdyad : ∀ j ∈ Finset.range K,
      ∑ p ∈ (Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        (2 * C₀ / ((M : ℝ) * Real.log M)) * ((1 / 2 : ℝ) ^ j) := by
    intro j _
    let a : ℕ := 2 ^ j * M
    let b : ℕ := 2 ^ (j + 1) * M
    have ha_pos : (0 : ℝ) < (a : ℝ) := by
      dsimp [a]; push_cast; positivity
    have hterm : ∀ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (a : ℝ) ^ 2 := by
      intro p hp
      have hpa : (a : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      apply one_div_le_one_div_of_le (sq_pos_of_pos ha_pos)
      nlinarith
    have hcard_le : (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) ≤ (Nat.primeCounting b : ℝ) := by
      have hsub : (Finset.Ioc a b).filter Nat.Prime ⊆ (Finset.range (b + 1)).filter Nat.Prime := by
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hp.1).2; omega), hp.2⟩
      have hle := Finset.card_le_card hsub
      have hpi_eq : ((Finset.range (b + 1)).filter Nat.Prime).card = Nat.primeCounting b := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rw [hpi_eq] at hle
      exact_mod_cast hle
    have hb_ge : X₀ ≤ (b : ℝ) := by
      have h1 : M ≤ b := by
        dsimp [b]
        exact Nat.le_mul_of_pos_left M (by positivity)
      exact le_trans hM (by exact_mod_cast h1)
    have hpi_b : (Nat.primeCounting b : ℝ) ≤ C₀ * (b : ℝ) / Real.log M := by
      have h1 := hpi (b : ℝ) hb_ge
      rw [Nat.floor_natCast] at h1
      have hlog_le : Real.log (M : ℝ) ≤ Real.log (b : ℝ) := by
        apply Real.log_le_log hM_pos
        have : M ≤ b := Nat.le_mul_of_pos_left M (by positivity)
        exact_mod_cast this
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hlogM_pos hlog_le)
    calc
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ _p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (a : ℝ) ^ 2 :=
            Finset.sum_le_sum hterm
      _ = (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * (1 / (a : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₀ * (b : ℝ) / Real.log M) * (1 / (a : ℝ) ^ 2) := by
            gcongr; exact hcard_le.trans hpi_b
      _ = (2 * C₀ / ((M : ℝ) * Real.log M)) * ((1 / 2 : ℝ) ^ j) := by
            dsimp [a, b]
            push_cast
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            rw [pow_succ, one_div_pow]
            field_simp [h2j, hM_pos.ne', hlogM_pos.ne']
  have hgeom : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have hEq : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
    rw [hEq]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    linarith
  calc
    ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.range K, (2 * C₀ / ((M : ℝ) * Real.log M)) * ((1 / 2 : ℝ) ^ j) :=
          hsum_le.trans (Finset.sum_le_sum hdyad)
    _ = (2 * C₀ / ((M : ℝ) * Real.log M)) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
          rw [← Finset.mul_sum]
    _ ≤ (2 * C₀ / ((M : ℝ) * Real.log M)) * 2 := by
          gcongr
    _ = 4 * C₀ / ((M : ℝ) * Real.log M) := by ring

end PrimeTail

section QuadraticTail

open Erdos145

private lemma s_strictMono : StrictMono s :=
  Nat.nth_strictMono Nat.squarefree_infinite

private lemma s_squarefree (n : ℕ) : Squarefree (s n) :=
  Nat.nth_mem_of_infinite Nat.squarefree_infinite n

private lemma s_pos (n : ℕ) : 0 < s n := by
  have hsf := s_squarefree n
  by_contra h0
  have heq : s n = 0 := by omega
  rw [heq] at hsf
  exact not_squarefree_zero hsf

private lemma s_succ_le_two_mul (n : ℕ) : s (n + 1) ≤ 2 * s n := by
  obtain ⟨p, hpr, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (s n) (s_pos n).ne'
  have hsf : Squarefree p := hpr.prime.squarefree
  have hcnt : n + 1 ≤ Nat.count Squarefree p := by
    have hlt : Nat.count Squarefree (s n) < Nat.count Squarefree p :=
      Nat.count_strict_mono (s_squarefree n) hgt
    rw [Nat.count_nth_of_infinite Nat.squarefree_infinite] at hlt
    omega
  have hnth : s (Nat.count Squarefree p) = p := Nat.nth_count hsf
  have hmono : s (n + 1) ≤ s (Nat.count Squarefree p) := s_strictMono.monotone hcnt
  omega

private lemma not_squarefree_of_between {n m : ℕ} (h1 : s n < m) (h2 : m < s (n + 1)) :
    ¬ Squarefree m := by
  intro hsf
  let k := Nat.count Squarefree m
  have hk_eq : s k = m := Nat.nth_count hsf
  have hk1 : n < k := by
    by_contra hle; push Not at hle
    have := s_strictMono.monotone hle
    omega
  have hk2 : k < n + 1 := by
    by_contra hle; push Not at hle
    have := s_strictMono.monotone hle
    omega
  omega

private lemma mem_A_iff {x : ℝ} {n : ℕ} : n ∈ A x ↔ s n ≤ ⌊x⌋₊ := by
  simp [A]

/-- Bijection between `{ n ∈ A x | s (n + 1) - s n = d }` and `{ m ∈ Icc 1 ⌊x⌋₊ | E d m }`. -/
private lemma card_A_filter_gap_eq (x : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    letI := Classical.decPred (E d)
    ((A x).filter (fun n => s (n + 1) - s n = d)).card =
      ((Finset.Icc 1 ⌊x⌋₊).filter (E d)).card := by
  classical
  refine Finset.card_nbij s ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, mem_A_iff, Finset.mem_Icc] at hn ⊢
    have hsn1 : 1 ≤ s n := s_pos n
    have hlt : s n < s (n + 1) := s_strictMono (show n < n + 1 by omega)
    have hadd : s n + d = s (n + 1) := by omega
    refine ⟨⟨hsn1, hn.1⟩, s_squarefree n, ?_, ?_⟩
    · rw [hadd]; exact s_squarefree (n + 1)
    · intro j hj
      rw [Finset.mem_Ioo] at hj
      exact not_squarefree_of_between (n := n) (by omega) (by omega)
  · intro n₁ _ n₂ _ h
    exact Nat.nth_injective Nat.squarefree_infinite h
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨_, hmM⟩, hsf_m, hsf_md, hmid⟩ := hm
    let n := Nat.count Squarefree m
    have hsn : s n = m := Nat.nth_count hsf_m
    refine ⟨n, ?_, hsn⟩
    simp only [Finset.mem_coe, Finset.mem_filter, mem_A_iff]
    refine ⟨by omega, ?_⟩
    have hgt : m < s (n + 1) := by
      rw [← hsn]; exact s_strictMono (show n < n + 1 by omega)
    have hle : s (n + 1) ≤ m + d := by
      have hlt_cnt : n < Nat.count Squarefree (m + d) :=
        Nat.count_strict_mono hsf_m (by omega : m < m + d)
      have hmono : s (n + 1) ≤ s (Nat.count Squarefree (m + d)) :=
        s_strictMono.monotone (show n + 1 ≤ Nat.count Squarefree (m + d) by omega)
      have hnth : s (Nat.count Squarefree (m + d)) = m + d := Nat.nth_count hsf_md
      omega
    have hge : m + d ≤ s (n + 1) := by
      by_contra hlt2
      push Not at hlt2
      have hbad := hmid (s (n + 1) - m) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
      have heq : m + (s (n + 1) - m) = s (n + 1) := by omega
      rw [heq] at hbad
      exact hbad (s_squarefree (n + 1))
    omega

/-- Erdős (1951) uniform quadratic tail bound on large gaps between squarefree numbers. -/
private lemma uniform_quadratic_tail :
    ∀ ε > 0, ∃ D : ℕ, 1 ≤ D ∧ ∀ x : ℝ, 1 ≤ x →
      (1 / x) * ∑ n ∈ (A x).filter (fun n => D ≤ s (n + 1) - s n),
        ((s (n + 1) - s n : ℕ) : ℝ) ^ 2 ≤ ε := by
  obtain ⟨C₀, X₀, hC₀, hX₀, hpi, htail⟩ := prime_sq_tail_bound
  let c : ℝ := 1 / (16 * C₀)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hlog_ev : ∀ᶠ t : ℝ in atTop,
      2 ≤ Real.log t ∧
      2 ≤ c * t * Real.log t ∧
      X₀ + 1 ≤ c * t * Real.log t ∧
      2 * |Real.log (c / 2)| ≤ Real.log t := by
    have h1 : ∀ᶠ t : ℝ in atTop, 2 ≤ Real.log t :=
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 2)
    have h2 : ∀ᶠ t : ℝ in atTop, (2 + X₀ + 1) / c ≤ t :=
      Filter.eventually_ge_atTop ((2 + X₀ + 1) / c)
    have h3 : ∀ᶠ t : ℝ in atTop, 2 * |Real.log (c / 2)| ≤ Real.log t :=
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (2 * |Real.log (c / 2)|))
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    have hct : 2 + X₀ + 1 ≤ c * t := by
      have := (div_le_iff₀ hc_pos).mp ht2
      linarith
    have hctlog : c * t ≤ c * t * Real.log t := by
      have hct_nonneg : 0 ≤ c * t := by linarith
      nlinarith
    exact ⟨ht1, by linarith, by linarith, ht3⟩
  rw [Filter.eventually_atTop] at hlog_ev
  obtain ⟨T₀, hT₀⟩ := hlog_ev
  let L₀ : ℕ := max 100 (⌈T₀⌉₊ + 1)
  have hdyadic_bound : ∀ (L : ℕ), L₀ ≤ L → ∀ x : ℝ, 1 ≤ x →
      (((A x).filter (fun n => L ≤ s (n + 1) - s n ∧ s (n + 1) - s n < 2 * L)).card : ℝ) ≤
        (192 * C₀ / c) * x / ((L : ℝ) ^ 2 * (Real.log L) ^ 2) := by
    intro L hL x hx
    have hL100 : 100 ≤ L := le_trans (le_max_left _ _) hL
    have hLT0 : T₀ ≤ (L : ℝ) := by
      have h1 : ⌈T₀⌉₊ ≤ L := by have := le_trans (le_max_right _ _) hL; omega
      exact (Nat.le_ceil T₀).trans (by exact_mod_cast h1)
    obtain ⟨hlogL2, hcL2, hcLX, hlogLc⟩ := hT₀ (L : ℝ) hLT0
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hlogL_pos : 0 < Real.log (L : ℝ) := by linarith
    let M : ℕ := ⌊c * (L : ℝ) * Real.log L⌋₊
    have hM_le : (M : ℝ) ≤ c * (L : ℝ) * Real.log L := Nat.floor_le (by positivity)
    have hM_gt : c * (L : ℝ) * Real.log L - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM_ge_X0 : X₀ ≤ (M : ℝ) := by linarith
    have hM_ge_half : (c / 2) * (L : ℝ) * Real.log L ≤ (M : ℝ) := by linarith
    have hlogM_ge : (1 / 2) * Real.log (L : ℝ) ≤ Real.log (M : ℝ) := by
      have h1 : (c / 2) * (L : ℝ) ≤ (M : ℝ) := by nlinarith
      have h2 : Real.log ((c / 2) * (L : ℝ)) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by positivity) hL_pos.ne'] at h2
      have h3 : -|Real.log (c / 2)| ≤ Real.log (c / 2) := neg_abs_le _
      linarith
    have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
    have hpiM : (Nat.primeCounting M : ℝ) ≤ (1 / 8) * (L : ℝ) := by
      have h1 := hpi (M : ℝ) hM_ge_X0
      rw [Nat.floor_natCast] at h1
      calc
        (Nat.primeCounting M : ℝ) ≤ C₀ * (M : ℝ) / Real.log M := h1
        _ ≤ C₀ * (c * (L : ℝ) * Real.log L) / ((1 / 2) * Real.log L) := by
              gcongr
        _ = (1 / 8) * (L : ℝ) := by
              dsimp [c]
              field_simp [hlogL_pos.ne']
              ring
    let G := (A x).filter (fun n => L ≤ s (n + 1) - s n ∧ s (n + 1) - s n < 2 * L)
    let Big (n : ℕ) := (Finset.Ico (s n + 1) (s (n + 1))).filter (fun m =>
      ∃ p ∈ Finset.Ioc M (2 * ⌊x⌋₊), p.Prime ∧ p ^ 2 ∣ m)
    have hBig_card : ∀ n ∈ G, (1 / 6 : ℝ) * (L : ℝ) ≤ ((Big n).card : ℝ) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnA, hLle, _⟩ := hn
      have hsn_le : s n ≤ ⌊x⌋₊ := mem_A_iff.mp hnA
      have hsn1_le : s (n + 1) ≤ 2 * ⌊x⌋₊ := (s_succ_le_two_mul n).trans (by omega)
      let K : ℕ := s (n + 1) - s n - 1
      have hK_ge : L - 1 ≤ K := by omega
      have hIco_eq : Finset.Ico (s n + 1) (s (n + 1)) = Finset.Ico (s n + 1) (s n + 1 + K) := by
        congr 1; omega
      let Small := (Finset.Ico (s n + 1) (s (n + 1))).filter (fun m =>
        ∃ p ∈ (Finset.Icc 1 M).filter Nat.Prime, p ^ 2 ∣ m)
      have hcov_gap : Finset.Ico (s n + 1) (s (n + 1)) ⊆ Small ∪ Big n := by
        intro m hm
        have hlt1 : s n < m := by have := (Finset.mem_Ico.mp hm).1; omega
        have hlt2 : m < s (n + 1) := (Finset.mem_Ico.mp hm).2
        have hnsf : ¬ Squarefree m := not_squarefree_of_between hlt1 hlt2
        rw [squarefree_iff_forall_prime_sq] at hnsf
        push Not at hnsf
        obtain ⟨p, hpr, hdvd⟩ := hnsf
        by_cases hpM : p ≤ M
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, p,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpM⟩, hpr⟩, hdvd⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, p,
            Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, hpr, hdvd⟩)
          have hple : p ^ 2 ≤ m := Nat.le_of_dvd (by omega) hdvd
          have hp_sq : p ≤ p ^ 2 := by nlinarith
          omega
      have hK_le : K ≤ Small.card + (Big n).card := by
        have h1 := Finset.card_le_card hcov_gap
        have h2 := h1.trans (Finset.card_union_le Small (Big n))
        have hcardJ : (Finset.Ico (s n + 1) (s (n + 1))).card = K := by
          rw [Nat.card_Ico]; omega
        rwa [hcardJ] at h2
      have hSmall_sub : Small ⊆ ((Finset.Icc 1 M).filter Nat.Prime).biUnion fun p =>
          (Finset.Ico (s n + 1) (s n + 1 + K)).filter (fun m => p ^ 2 ∣ m) := by
        intro m hm
        rw [Finset.mem_filter] at hm
        obtain ⟨hmI, p, hp, hdvd⟩ := hm
        rw [Finset.mem_biUnion]
        exact ⟨p, hp, Finset.mem_filter.mpr ⟨by rwa [← hIco_eq], hdvd⟩⟩
      have hSmall_nat : Small.card ≤ ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime,
          (K / p ^ 2 + 1) := by
        calc
          Small.card ≤ _ := Finset.card_le_card hSmall_sub
          _ ≤ ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime,
              ((Finset.Ico (s n + 1) (s n + 1 + K)).filter (fun m => p ^ 2 ∣ m)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (K / p ^ 2 + 1) := by
              apply Finset.sum_le_sum
              intro p hp
              exact card_Ico_dvd_le (s n + 1) K (p ^ 2) (pow_pos (Finset.mem_filter.mp hp).2.pos 2)
      have hSmall_R : (Small.card : ℝ) ≤ (11 / 18 : ℝ) * (K : ℝ) + (1 / 8) * (L : ℝ) := by
        have hcast : (Small.card : ℝ) ≤
            (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (K : ℝ) * (1 / (p : ℝ) ^ 2)) +
            (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) := by
          have h1 : (Small.card : ℝ) ≤
              ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (((K / p ^ 2 : ℕ) : ℝ) + 1) := by
            exact_mod_cast hSmall_nat
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
          refine h1.trans (add_le_add (Finset.sum_le_sum fun p _ => ?_) le_rfl)
          calc
            ((K / p ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
            _ = (K : ℝ) * (1 / (p : ℝ) ^ 2) := by push_cast; ring
        have hpi_card : (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) ≤ (1 / 8) * (L : ℝ) := by
          have hsub : (Finset.Icc 1 M).filter Nat.Prime ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
            intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hp.1).2; omega), hp.2⟩
          have hle := Finset.card_le_card hsub
          have hpi_eq : ((Finset.range (M + 1)).filter Nat.Prime).card = Nat.primeCounting M := by
            rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
          rw [hpi_eq] at hle
          exact (by exact_mod_cast hle : _ ≤ (Nat.primeCounting M : ℝ)).trans hpiM
        have hinv_sum : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 11 / 18 := by
          have hsub : (Finset.Icc 1 M).filter Nat.Prime ⊆ {2, 3} ∪ Finset.Ioc 4 M := by
            intro p hp
            rw [Finset.mem_filter, Finset.mem_Icc] at hp
            obtain ⟨⟨_, hpM⟩, hpr⟩ := hp
            rcases hpr.eq_two_or_odd' with rfl | hodd
            · simp
            · by_cases hp3 : p = 3
              · simp [hp3]
              · have hp5 : 5 ≤ p := by
                  have := hpr.two_le
                  obtain ⟨t, ht⟩ := hodd
                  omega
                exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, hpM⟩)
          have hdisj : Disjoint ({2, 3} : Finset ℕ) (Finset.Ioc 4 M) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioc] at h1 h2; omega
          calc
            ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
                ≤ ∑ p ∈ ({2, 3} : Finset ℕ) ∪ Finset.Ioc 4 M, (1 : ℝ) / (p : ℝ) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = (∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2) +
                (∑ p ∈ Finset.Ioc 4 M, (1 : ℝ) / (p : ℝ) ^ 2) :=
                  Finset.sum_union hdisj
            _ ≤ ((1 : ℝ) / 4 + 1 / 9) + 1 / 4 := by
                  have h23 : ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2 = 1 / 4 + 1 / 9 := by
                    norm_num
                  rw [h23]
                  have h4 := sum_inv_sq_Ioc_le 4 M (by omega)
                  norm_num at h4 ⊢
                  linarith
            _ = 11 / 18 := by norm_num
        rw [← Finset.mul_sum] at hcast
        have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
        nlinarith
      have hK_le_R : (K : ℝ) ≤ (Small.card : ℝ) + ((Big n).card : ℝ) := by exact_mod_cast hK_le
      have hKR : (L : ℝ) - 1 ≤ (K : ℝ) := by
        have : L ≤ K + 1 := by omega
        have : (L : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hL100R : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
      linarith
    have hdisj : Set.PairwiseDisjoint (G : Set ℕ) Big := by
      intro n₁ _ n₂ _ hne
      change Disjoint (Big n₁) (Big n₂)
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm1).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : s (n₁ + 1) ≤ s n₂ := s_strictMono.monotone (by omega)
        omega
      · have hle : s (n₂ + 1) ≤ s n₁ := s_strictMono.monotone (by omega)
        omega
    let AllBig := (Finset.Icc 1 (2 * ⌊x⌋₊)).filter (fun m =>
      ∃ p ∈ Finset.Ioc M (2 * ⌊x⌋₊), p.Prime ∧ p ^ 2 ∣ m)
    have hbiU_sub : G.biUnion Big ⊆ AllBig := by
      intro m hm
      rw [Finset.mem_biUnion] at hm
      obtain ⟨n, hnG, hmBig⟩ := hm
      rw [Finset.mem_filter] at hmBig
      obtain ⟨hmI, hex⟩ := hmBig
      have hsn_le : s n ≤ ⌊x⌋₊ := mem_A_iff.mp (Finset.mem_filter.mp hnG).1
      have hsn1_le : s (n + 1) ≤ 2 * ⌊x⌋₊ := (s_succ_le_two_mul n).trans (by omega)
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hmI).1; omega
      have hm2 : m ≤ 2 * ⌊x⌋₊ := by have := (Finset.mem_Ico.mp hmI).2; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm2⟩, hex⟩
    have hsum_Big_le : (∑ n ∈ G, ((Big n).card : ℝ)) ≤ (AllBig.card : ℝ) := by
      have hnat : ∑ n ∈ G, (Big n).card ≤ AllBig.card := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_card hbiU_sub
      exact_mod_cast hnat
    have hAllBig_le : (AllBig.card : ℝ) ≤ (32 * C₀ / c) * x / ((L : ℝ) * (Real.log L) ^ 2) := by
      have hsub : AllBig ⊆ ((Finset.Ioc M (2 * ⌊x⌋₊)).filter Nat.Prime).biUnion fun p =>
          (Finset.Icc 1 (2 * ⌊x⌋₊)).filter (fun m => p ^ 2 ∣ m) := by
        intro m hm
        rw [Finset.mem_filter] at hm
        obtain ⟨hmI, p, hp, hpr, hdvd⟩ := hm
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpr⟩,
          Finset.mem_filter.mpr ⟨hmI, hdvd⟩⟩
      have hnat : AllBig.card ≤ ∑ p ∈ (Finset.Ioc M (2 * ⌊x⌋₊)).filter Nat.Prime,
          (2 * ⌊x⌋₊) / p ^ 2 := by
        calc
          AllBig.card ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ p ∈ (Finset.Ioc M (2 * ⌊x⌋₊)).filter Nat.Prime,
              ((Finset.Icc 1 (2 * ⌊x⌋₊)).filter (fun m => p ^ 2 ∣ m)).card := Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun p hp =>
              card_Icc_dvd_le (2 * ⌊x⌋₊) (p ^ 2) (pow_pos (Finset.mem_filter.mp hp).2.pos 2)
      have hR : (AllBig.card : ℝ) ≤ (2 * x) *
          ∑ p ∈ (Finset.Ioc M (2 * ⌊x⌋₊)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 := by
        have h1 : (AllBig.card : ℝ) ≤ ∑ p ∈ (Finset.Ioc M (2 * ⌊x⌋₊)).filter Nat.Prime,
            (((2 * ⌊x⌋₊) / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Finset.mul_sum]
        refine h1.trans (Finset.sum_le_sum fun p _ => ?_)
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
        calc
          (((2 * ⌊x⌋₊) / p ^ 2 : ℕ) : ℝ)
              ≤ ((2 * ⌊x⌋₊ : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
          _ ≤ (2 * x) / (p : ℝ) ^ 2 := by push_cast; gcongr
          _ = (2 * x) * (1 / (p : ℝ) ^ 2) := by ring
      have ht := htail M (2 * ⌊x⌋₊) hM_ge_X0
      have hdenom : ((c / 2) * (L : ℝ) * Real.log L) * ((1 / 2) * Real.log L) ≤
          (M : ℝ) * Real.log (M : ℝ) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
        exact mul_le_mul hM_ge_half hlogM_ge (by positivity) hM_pos.le
      calc
        (AllBig.card : ℝ)
            ≤ (2 * x) * (4 * C₀ / ((M : ℝ) * Real.log M)) := by
              exact hR.trans (mul_le_mul_of_nonneg_left ht (by positivity))
        _ ≤ (2 * x) * (4 * C₀ / (((c / 2) * (L : ℝ) * Real.log L) * ((1 / 2) * Real.log L))) := by
              gcongr
        _ = (32 * C₀ / c) * x / ((L : ℝ) * (Real.log L) ^ 2) := by
              field_simp [hc_pos.ne', hL_pos.ne', hlogL_pos.ne']
              ring
    have hlow : (G.card : ℝ) * ((1 / 6 : ℝ) * (L : ℝ)) ≤ ∑ n ∈ G, ((Big n).card : ℝ) := by
      calc
        (G.card : ℝ) * ((1 / 6 : ℝ) * (L : ℝ))
            = ∑ _n ∈ G, ((1 / 6 : ℝ) * (L : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ G, ((Big n).card : ℝ) := Finset.sum_le_sum hBig_card
    have hcomb : (G.card : ℝ) * ((1 / 6 : ℝ) * (L : ℝ)) ≤
        (32 * C₀ / c) * x / ((L : ℝ) * (Real.log L) ^ 2) :=
      hlow.trans (hsum_Big_le.trans hAllBig_le)
    have hL6_pos : (0 : ℝ) < (1 / 6 : ℝ) * (L : ℝ) := by positivity
    rw [← le_div_iff₀ hL6_pos] at hcomb
    calc
      (G.card : ℝ) ≤ ((32 * C₀ / c) * x / ((L : ℝ) * (Real.log L) ^ 2)) / ((1 / 6 : ℝ) * (L : ℝ)) :=
        hcomb
      _ = (192 * C₀ / c) * x / ((L : ℝ) ^ 2 * (Real.log L) ^ 2) := by
            field_simp [hc_pos.ne', hL_pos.ne', hlogL_pos.ne']
            ring
  intro ε hε
  let C₁ : ℝ := 768 * C₀ / (c * (Real.log 2) ^ 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (C₁ / ε + 2)
  let k₀ : ℕ := max (max k₁ 2) (L₀ + 1)
  have hk₀_ge2 : 2 ≤ k₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2k₀_ge_L₀ : L₀ ≤ 2 ^ k₀ := by
    have h1 : k₀ < 2 ^ k₀ := Nat.lt_two_pow_self
    have h2 : L₀ + 1 ≤ k₀ := le_max_right _ _
    omega
  have hC₁_div : C₁ / ((k₀ - 1 : ℕ) : ℝ) ≤ ε := by
    have hk0_gt : C₁ / ε + 1 < ((k₀ - 1 : ℕ) : ℝ) := by
      have h1 : k₁ ≤ k₀ := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : (k₁ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hkm1_pos : (0 : ℝ) < ((k₀ - 1 : ℕ) : ℝ) := by
      have : 0 < k₀ - 1 := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hkm1_pos]
    have h4 : C₁ / ε < ((k₀ - 1 : ℕ) : ℝ) := by linarith
    have h3 : C₁ < ((k₀ - 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp h4
    linarith
  refine ⟨2 ^ k₀, Nat.one_le_pow _ _ (by omega), fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  let Kmax : ℕ := 2 * ⌊x⌋₊ + k₀ + 1
  let Tail := (A x).filter (fun n => 2 ^ k₀ ≤ s (n + 1) - s n)
  let Dyad (k : ℕ) := (A x).filter (fun n => 2 ^ k ≤ s (n + 1) - s n ∧ s (n + 1) - s n < 2 * 2 ^ k)
  have hTail_sub : Tail ⊆ (Finset.Ico k₀ Kmax).biUnion Dyad := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnA, hge⟩ := hn
    have hsn_le : s n ≤ ⌊x⌋₊ := mem_A_iff.mp hnA
    have hsn1_le : s (n + 1) ≤ 2 * ⌊x⌋₊ := (s_succ_le_two_mul n).trans (by omega)
    have hd_lt : s (n + 1) - s n < 2 ^ Kmax := by
      have h1 : Kmax < 2 ^ Kmax := Nat.lt_two_pow_self
      omega
    let S := (Finset.range (Kmax + 1)).filter (fun k => s (n + 1) - s n < 2 ^ k)
    have hSne : S.Nonempty := ⟨Kmax, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hd_lt⟩⟩
    let k1 := S.min' hSne
    have hk1_mem : k1 ∈ S := Finset.min'_mem S hSne
    have hk1_lt_pow : s (n + 1) - s n < 2 ^ k1 := (Finset.mem_filter.mp hk1_mem).2
    have hk1_le_K : k1 ≤ Kmax := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk1_mem).1; omega
    have hk1_gt_k0 : k₀ < k1 := by
      by_contra hle; push Not at hle
      have hpow : 2 ^ k1 ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by omega) hle
      omega
    let k := k1 - 1
    have hk_ge : k₀ ≤ k := by omega
    have hk_lt : k < Kmax := by omega
    have hk_lo : 2 ^ k ≤ s (n + 1) - s n := by
      by_contra hlt2; push Not at hlt2
      have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt2⟩
      have := Finset.min'_le S k hmem
      omega
    have hk_hi : s (n + 1) - s n < 2 * 2 ^ k := by
      have : 2 * 2 ^ k = 2 ^ k1 := by
        rw [mul_comm, ← pow_succ, show k + 1 = k1 by omega]
      omega
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk_ge, hk_lt⟩,
      Finset.mem_filter.mpr ⟨hnA, hk_lo, hk_hi⟩⟩
  have hsum_le : ∑ n ∈ Tail, ((s (n + 1) - s n : ℕ) : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Ico k₀ Kmax,
        ∑ n ∈ Dyad k, ((s (n + 1) - s n : ℕ) : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ n ∈ (Finset.Ico k₀ Kmax).biUnion Dyad, ((s (n + 1) - s n : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hTail_sub (fun _ _ _ => by positivity)
      _ ≤ _ := sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
  have hdyad_sq : ∀ k ∈ Finset.Ico k₀ Kmax,
      ∑ n ∈ Dyad k, ((s (n + 1) - s n : ℕ) : ℝ) ^ 2 ≤ C₁ * x * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    intro k hk
    have hk_ge : k₀ ≤ k := (Finset.mem_Ico.mp hk).1
    have hL_ge : L₀ ≤ 2 ^ k := h2k₀_ge_L₀.trans (Nat.pow_le_pow_right (by omega) hk_ge)
    have hcard := hdyadic_bound (2 ^ k) hL_ge x hx
    have hterm : ∀ n ∈ Dyad k, ((s (n + 1) - s n : ℕ) : ℝ) ^ 2 ≤ (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
      intro n hn
      have hlt : s (n + 1) - s n < 2 * 2 ^ k := (Finset.mem_filter.mp hn).2.2
      have hle : ((s (n + 1) - s n : ℕ) : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt
      nlinarith
    have hlog2k : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
      push_cast; exact Real.log_pow 2 k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    calc
      ∑ n ∈ Dyad k, ((s (n + 1) - s n : ℕ) : ℝ) ^ 2
          ≤ ∑ _n ∈ Dyad k, (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = ((Dyad k).card : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((192 * C₀ / c) * x / (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2)) *
            (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by gcongr
      _ = C₁ * x * ((1 : ℝ) / (k : ℝ) ^ 2) := by
            rw [hlog2k]
            dsimp [C₁]
            field_simp [hc_pos.ne', h2k_pos.ne', hk_pos.ne', hlog2_pos.ne']
            ring
  have hIco_eq : Finset.Ico k₀ Kmax = Finset.Ioc (k₀ - 1) (Kmax - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  calc
    (1 / x) * ∑ n ∈ Tail, ((s (n + 1) - s n : ℕ) : ℝ) ^ 2
        ≤ (1 / x) * ∑ k ∈ Finset.Ico k₀ Kmax, C₁ * x * ((1 : ℝ) / (k : ℝ) ^ 2) := by
          gcongr
          exact hsum_le.trans (Finset.sum_le_sum hdyad_sq)
    _ = C₁ * ∑ k ∈ Finset.Ioc (k₀ - 1) (Kmax - 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [← Finset.mul_sum, hIco_eq]
          field_simp [hx_pos.ne']
    _ ≤ C₁ * (1 / ((k₀ - 1 : ℕ) : ℝ)) := by
          gcongr
          exact sum_inv_sq_Ioc_le (k₀ - 1) (Kmax - 1) (by omega)
    _ = C₁ / ((k₀ - 1 : ℕ) : ℝ) := by ring
    _ ≤ ε := hC₁_div

end QuadraticTail

section Main

open Erdos145

/-- Main theorem: Erdős (1951), `erdos_145.variants.le_two`. -/
public theorem erdos_145_le_two {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 2) :
    ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) := by
  classical
  have hα0 : 0 ≤ α := hα.1
  have hα2 : α ≤ 2 := hα.2
  let F : ℝ → ℝ := fun x => 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α
  apply exists_tendsto_of_cauchy_atTop F
  intro ε hε
  obtain ⟨D, hD1, htail⟩ := uniform_quadratic_tail (ε / 3) (by linarith)
  have hex_c : ∀ d : ℕ, ∃ c : ℝ,
      Tendsto (fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter (E d)).card : ℝ) / x) atTop (𝓝 c) :=
    exists_gap_density
  choose c hc using hex_c
  let Fsmall : ℝ → ℝ := fun x =>
    ∑ d ∈ Finset.Ico 1 D, ((((Finset.Icc 1 ⌊x⌋₊).filter (E d)).card : ℝ) / x) * (d : ℝ) ^ α
  let Lsmall : ℝ := ∑ d ∈ Finset.Ico 1 D, c d * (d : ℝ) ^ α
  have hFsmall_tendsto : Tendsto Fsmall atTop (𝓝 Lsmall) := by
    apply tendsto_finsetSum
    intro d _
    exact (hc d).mul_const _
  let Fbig : ℝ → ℝ := fun x =>
    1 / x * ∑ n ∈ (A x).filter (fun n => D ≤ s (n + 1) - s n), (s (n + 1) - s n : ℝ) ^ α
  have hF_split : ∀ x : ℝ, F x = Fsmall x + Fbig x := by
    intro x
    let Ssmall := (A x).filter (fun n => s (n + 1) - s n < D)
    let Sbig := (A x).filter (fun n => D ≤ s (n + 1) - s n)
    have hpart : A x = Ssmall ∪ Sbig := by
      ext n
      simp only [Ssmall, Sbig, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases hlt : s (n + 1) - s n < D
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint Ssmall Sbig := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Ssmall, Sbig, Finset.mem_filter] at h1 h2; omega
    have hcast_gap : ∀ n : ℕ, (s (n + 1) - s n : ℝ) = ((s (n + 1) - s n : ℕ) : ℝ) := fun n => by
      rw [Nat.cast_sub (le_of_lt (s_strictMono (show n < n + 1 by omega)))]
    have hsmall_eq : 1 / x * ∑ n ∈ Ssmall, (s (n + 1) - s n : ℝ) ^ α = Fsmall x := by
      have hfiber : ∑ n ∈ Ssmall, (s (n + 1) - s n : ℝ) ^ α =
          ∑ d ∈ Finset.Ico 1 D, ∑ n ∈ (A x).filter (fun n => s (n + 1) - s n = d), (d : ℝ) ^ α := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => s (n + 1) - s n) (t := Finset.Ico 1 D)]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hfeq : Ssmall.filter (fun n => s (n + 1) - s n = d) =
              (A x).filter (fun n => s (n + 1) - s n = d) := by
            ext n; simp only [Ssmall, Finset.mem_filter]
            constructor
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              have hdD : d < D := (Finset.mem_Ico.mp hd).2
              exact ⟨⟨h1, by omega⟩, h2⟩
          rw [hfeq]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hcast_gap n, (Finset.mem_filter.mp hn).2]
        · intro n hn
          rw [Finset.mem_filter] at hn
          have hlt := s_strictMono (show n < n + 1 by omega)
          exact Finset.mem_Ico.mpr ⟨by omega, hn.2⟩
      rw [hfiber, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_const, nsmul_eq_mul,
        card_A_filter_gap_eq x d (Finset.mem_Ico.mp hd).1]
      ring
    have hF_eq : F x = 1 / x * ∑ n ∈ Ssmall, (s (n + 1) - s n : ℝ) ^ α + Fbig x := by
      dsimp only [F]
      rw [hpart, Finset.sum_union hdisj, mul_add]
    rw [hF_eq, hsmall_eq]
  have hFbig_bound : ∀ x : ℝ, 1 ≤ x → 0 ≤ Fbig x ∧ Fbig x ≤ ε / 3 := by
    intro x hx
    have hcast_gap : ∀ n : ℕ, (s (n + 1) - s n : ℝ) = ((s (n + 1) - s n : ℕ) : ℝ) := fun n => by
      rw [Nat.cast_sub (le_of_lt (s_strictMono (show n < n + 1 by omega)))]
    constructor
    · dsimp [Fbig]
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro n _
      rw [hcast_gap n]
      positivity
    · have hle : Fbig x ≤ 1 / x * ∑ n ∈ (A x).filter (fun n => D ≤ s (n + 1) - s n),
          ((s (n + 1) - s n : ℕ) : ℝ) ^ 2 := by
        dsimp [Fbig]
        gcongr with n _
        rw [hcast_gap n]
        have h1 : (1 : ℝ) ≤ ((s (n + 1) - s n : ℕ) : ℝ) := by
          have := s_strictMono (show n < n + 1 by omega)
          exact_mod_cast (by omega : 1 ≤ s (n + 1) - s n)
        calc
          ((s (n + 1) - s n : ℕ) : ℝ) ^ α
              ≤ ((s (n + 1) - s n : ℕ) : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1 hα2
          _ = ((s (n + 1) - s n : ℕ) : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      exact hle.trans (htail x hx)
  rw [Metric.tendsto_atTop] at hFsmall_tendsto
  obtain ⟨X₁, hX₁⟩ := hFsmall_tendsto (ε / 6) (by linarith)
  refine ⟨max X₁ 1, fun x₁ hx₁ x₂ hx₂ => ?_⟩
  have hb1 := hFbig_bound x₁ (le_trans (le_max_right _ _) hx₁)
  have hb2 := hFbig_bound x₂ (le_trans (le_max_right _ _) hx₂)
  have hc1 := hX₁ x₁ (le_trans (le_max_left _ _) hx₁)
  have hc2 := hX₁ x₂ (le_trans (le_max_left _ _) hx₂)
  rw [Real.dist_eq] at hc1 hc2
  rw [hF_split x₁, hF_split x₂]
  have hsmall_diff : |Fsmall x₁ - Fsmall x₂| < ε / 3 := by
    calc
      |Fsmall x₁ - Fsmall x₂| = |(Fsmall x₁ - Lsmall) - (Fsmall x₂ - Lsmall)| := by ring_nf
      _ ≤ |Fsmall x₁ - Lsmall| + |Fsmall x₂ - Lsmall| := abs_sub _ _
      _ < ε / 6 + ε / 6 := add_lt_add hc1 hc2
      _ = ε / 3 := by ring
  have hbig_diff : |Fbig x₁ - Fbig x₂| ≤ ε / 3 := by
    rw [abs_le]; constructor <;> linarith
  calc
    |(Fsmall x₁ + Fbig x₁) - (Fsmall x₂ + Fbig x₂)|
        = |(Fsmall x₁ - Fsmall x₂) + (Fbig x₁ - Fbig x₂)| := by ring_nf
    _ ≤ |Fsmall x₁ - Fsmall x₂| + |Fbig x₁ - Fbig x₂| := abs_add_le _ _
    _ < ε / 3 + ε / 3 := by linarith
    _ < ε := by linarith

end Main

end Erdos145Proof

