import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

variable {F : Type} [Group F] [TopologicalSpace F]

def LevelSubgroup₆ {n : ℕ} (c : Fin n → F) (M : ℕ) : Subgroup F :=
  ⨅ (χ : F →* Multiplicative (ZMod M)) (_ : Continuous χ) (_ : ∀ i, χ (c i) = 1), χ.ker

instance LevelSubgroup_normal {n : ℕ} (c : Fin n → F) (M : ℕ) : (LevelSubgroup₆ c M).Normal where
  conj_mem g hg h := by
    simp only [LevelSubgroup₆, Subgroup.mem_iInf, MonoidHom.mem_ker] at hg ⊢
    intro χ hχ hc
    rw [map_mul, map_mul, hg χ hχ hc, mul_one, ← map_mul, mul_inv_cancel, map_one]

abbrev LevelQuotient₃ {n : ℕ} (c : Fin n → F) (M : ℕ) : Type := F ⧸ LevelSubgroup₆ c M

end GenusOneLevelSubgroup
end G
end PadicSections
