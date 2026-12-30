import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Statements

noncomputable section

namespace PadicSections
namespace G
namespace UniversalCocycleSubgroupAction

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.FiniteLevelTraceDefs Classical

variable {l : ℕ} [Fact l.Prime] {D : Type} [Group D] {U : Subgroup D} [U.Normal] {d : ℕ}

lemma quotientTranslationRep_apply_of_mem (u : D) (hu : u ∈ U) (p : (D ⧸ U) × Fin d → ℤ_[l]) :
    quotientTranslationRep ℤ_[l] U d u p = p := by
  have h1 : ((u : D ⧸ U)) = 1 := (QuotientGroup.eq_one_iff u).2 hu
  ext c; simp [quotientTranslationRep_apply, h1]

variable {Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])}
  (hc : ∀ g h, Dc (g * h) = Dc g + quotientTranslationRep ℤ_[l] U d g (Dc h))
include hc

lemma universalCocycle_one₂ : Dc 1 = 0 := by
  have := hc 1 1
  simpa using this

lemma universalCocycle_mul_of_mem (u g : D) (hu : u ∈ U) : Dc (u * g) = Dc u + Dc g := by
  rw [hc, quotientTranslationRep_apply_of_mem u hu]

omit hc in
lemma quotientTranslationRep_single (g : D) (i : Fin d) :
    quotientTranslationRep ℤ_[l] U d g (Pi.single ((1 : D ⧸ U), i) 1) = Pi.single ((g : D ⧸ U), i) 1 := by
  ext ⟨q, j⟩
  simp only [quotientTranslationRep_apply, Pi.single_apply, Prod.mk.injEq, inv_mul_eq_one]
  by_cases h1 : (g : D ⧸ U) = q <;> by_cases h2 : j = i <;> simp [h1, h2] <;> exact fun h => h1 h.symm

end UniversalCocycleSubgroupAction
end G
end PadicSections
