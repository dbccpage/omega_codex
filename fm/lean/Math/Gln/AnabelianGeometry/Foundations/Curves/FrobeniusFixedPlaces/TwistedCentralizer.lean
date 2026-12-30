import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.ConjugateAction

noncomputable section

namespace PadicSections
namespace G
namespace LayerPlacesOver

open B FiniteLevelTraceDefs LayerFrobenius TwistedConjugacySolutions CurveTraceFormula

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem mk_symm {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S} {U : Subgroup (towerGaloisGroup₂ k L A l S)} [U.Normal]
    (hS : Stable α U) (y : towerGaloisGroup₂ k L A l S) :
    ((α.symm y : towerGaloisGroup₂ k L A l S) : towerGaloisGroup₂ k L A l S ⧸ U) = (qa α U hS).symm (y : towerGaloisGroup₂ k L A l S ⧸ U) := by
  rw [MulEquiv.eq_symm_apply, qa_quotient_mk, MulEquiv.apply_symm_apply]

theorem cond_iff' {G : Type} [Group G] (β : G ≃* G) (h x g : G) :
    h = β.symm (g⁻¹ * h * x) ↔ h * x * (β h)⁻¹ = g := by
  rw [MulEquiv.eq_symm_apply]
  constructor
  · intro e; rw [e]; group
  · intro e; rw [← e]; group

theorem fix_iff [IsAlgClosed k] {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S} (hα : ∀ g, twIsConj ph g (α g))
    (hF : twFrob Q ph) (hQ : 0 < Q) (hA : Algebra.IsAlgebraic L A)
    (hG : IsGalois L (twT k L A l S)) {U : Subgroup (towerGaloisGroup₂ k L A l S)} [U.Normal]
    (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (hS : Stable α U) {gx g : towerGaloisGroup₂ k L A l S}
    {W0 : towerPlace k L A l S} (hk : keeps ph gx W0) (hW0 : twStab W0 = ⊥)
    (hst : ptStab U (psi ph g)) (h : towerGaloisGroup₂ k L A l S) :
    HPlace.push (sU hF hQ U g hst) (towerPlaceRestrictLayer hA U (ptCuspA_act h W0)) =
        towerPlaceRestrictLayer hA U (ptCuspA_act h W0) ↔
      (h : towerGaloisGroup₂ k L A l S ⧸ U) * (gx : towerGaloisGroup₂ k L A l S ⧸ U) * (qa α U hS (h : towerGaloisGroup₂ k L A l S ⧸ U))⁻¹ =
        (g : towerGaloisGroup₂ k L A l S ⧸ U) := by
  have key : (h : towerGaloisGroup₂ k L A l S ⧸ U) = ((α.symm (g⁻¹ * h * gx) : towerGaloisGroup₂ k L A l S) :
      towerGaloisGroup₂ k L A l S ⧸ U) ↔ (h : towerGaloisGroup₂ k L A l S ⧸ U) * (gx : towerGaloisGroup₂ k L A l S ⧸ U) *
      (qa α U hS (h : towerGaloisGroup₂ k L A l S ⧸ U))⁻¹ = (g : towerGaloisGroup₂ k L A l S ⧸ U) := by
    rw [mk_symm hS, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact cond_iff' _ _ _ _
  rw [push_fix_iff, ← key, ← res_act_iff hG hU hW0 h (α.symm (g⁻¹ * h * gx))]
  constructor
  · intro H
    ext x
    have := H x
    simp only [ptCuspA_res, ValuationSubring.mem_comap]
    exact this.trans (psi_mem_act hα hk h (x : twT k L A l S))
  · intro H x
    have := congrArg (fun V : ValuationSubring (towerLayerField U) => x ∈ V) H
    simp only [ptCuspA_res, ValuationSubring.mem_comap, eq_iff_iff] at this
    exact this.trans (psi_mem_act hα hk h (x : twT k L A l S)).symm

end LayerPlacesOver
end G
end PadicSections
