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
public import Erdos145Gaps.Proof

@[expose] public section

namespace Erdos145

open Filter
open scoped Topology

/--
Erdős (1951) proved that for all $0 \le \alpha \le 2$, the limit
$\lim_{x \to \infty} \frac{1}{x} \sum_{s_n \le x} (s_{n+1} - s_n)^\alpha$ exists.
-/
theorem erdos_145.variants.le_two {α : ℝ} (hα : α ∈ Set.Icc 0 2) :
    ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) :=
  Erdos145Proof.erdos_145_le_two hα

end Erdos145
