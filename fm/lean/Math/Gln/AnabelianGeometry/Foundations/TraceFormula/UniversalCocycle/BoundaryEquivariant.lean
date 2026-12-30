import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Statements

noncomputable section

namespace PadicSections
namespace G
namespace UniversalCocycleSubgroupAction

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.FiniteLevelTraceDefs Classical

variable {l : ℕ} [Fact l.Prime] {D : Type} [Group D] {U : Subgroup D} [U.Normal] {d : ℕ}

lemma generatorBoundaryMap_quotientTranslationRep (x : Fin d → D) (g : D) (p : (D ⧸ U) × Fin d → ℤ_[l]) :
    generatorBoundaryMap l U x (quotientTranslationRep ℤ_[l] U d g p) = lt1 ℤ_[l] (D ⧸ U) (g : D ⧸ U) (generatorBoundaryMap l U x p) := by
  ext r; simp [generatorBoundaryMap, epsP, quotientTranslationRep_apply, mul_assoc]

lemma eps_single (x : Fin d → D) (i : Fin d) :
    generatorBoundaryMap l U x (Pi.single ((1 : D ⧸ U), i) 1) =
      Pi.single ((x i : D ⧸ U)) 1 - Pi.single (1 : D ⧸ U) 1 := by
  ext r
  simp only [generatorBoundaryMap, epsP, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib, Pi.sub_apply]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp [Pi.single_apply, mul_inv_eq_one]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  · rw [Finset.sum_eq_single i]
    · simp [Pi.single_apply]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp

lemma leftTranslation_single₂ (g h : D ⧸ U) :
    lt1 ℤ_[l] (D ⧸ U) g (Pi.single h 1) = Pi.single (g * h) 1 := by
  ext r
  simp only [leftTranslation_apply₂, Pi.single_apply, inv_mul_eq_iff_eq_mul]

end UniversalCocycleSubgroupAction
end G
end PadicSections
