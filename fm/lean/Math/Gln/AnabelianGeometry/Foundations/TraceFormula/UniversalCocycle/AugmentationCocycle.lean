import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Statements

noncomputable section
namespace PadicSections
namespace G
namespace AugmentationCocycleBasics

open PadicSections.G.SemidirectIntRepresentation

variable {R Q : Type} [CommRing R] [Group Q] [Fintype Q]

omit [Fintype Q] in
lemma eps_lt {d : ℕ} (xb : Fin d → Q) (q : Q) :
    epsP xb ∘ₗ leftTranslationProdRep R Q (Fin d) q = lt1 R Q q ∘ₗ epsP xb := by
  refine LinearMap.ext fun p => funext fun r => ?_
  simp [epsP, mul_assoc]

omit [Fintype Q] in
lemma leftTranslation_single [DecidableEq Q] (q c : Q) :
    lt1 R Q q (Pi.single c 1) = Pi.single (q * c) 1 := by
  funext r
  simp only [leftTranslation_apply₂, Pi.single_apply, inv_mul_eq_iff_eq_mul]

omit [Fintype Q] in
lemma eps_single [DecidableEq Q] {d : ℕ} (xb : Fin d → Q) (i : Fin d) :
    epsP xb (Pi.single ((1 : Q), i) (1 : R)) = Pi.single (xb i) 1 - Pi.single 1 1 := by
  funext r
  simp only [epsP, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply, mul_inv_eq_one]
  · intro j _ hj
    simp [hj]
  · simp

lemma aug_eps {d : ℕ} (xb : Fin d → Q) (p : Q × Fin d → R) :
    aug R Q (epsP xb p) = 0 := by
  simp only [aug, epsP, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.mulRight (xb i)⁻¹) _ _ (fun r => rfl)

omit [Fintype Q] in
lemma augmentation_single_sub_cocycle [DecidableEq Q] (g h : Q) :
    (Pi.single (g * h) (1 : R) - Pi.single 1 1 : Q → R) =
      (Pi.single g 1 - Pi.single 1 1) + lt1 R Q g (Pi.single h 1 - Pi.single 1 1) := by
  rw [map_sub, leftTranslation_single, leftTranslation_single, mul_one]
  abel

end AugmentationCocycleBasics
end G
end PadicSections
