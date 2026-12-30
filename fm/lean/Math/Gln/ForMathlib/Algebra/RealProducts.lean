import Mathlib

namespace AnalyticNumberTheory

theorem prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  gcongr with i hi
  exacts [h0, h1 i hi]

end AnalyticNumberTheory
