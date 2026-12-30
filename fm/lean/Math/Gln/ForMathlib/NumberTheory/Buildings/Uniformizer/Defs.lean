import Mathlib.Analysis.Normed.Field.Basic

namespace Science.Buildings

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V] {ι : Type*}

structure Generates (ϖ : K) : Prop where
  ne_zero : ϖ ≠ 0
  lt_one : ‖ϖ‖ < 1
  exists_zpow : ∀ a : K, a ≠ 0 → ∃ m : ℤ, ‖a‖ = ‖ϖ‖ ^ m

end Science.Buildings
