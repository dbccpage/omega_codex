import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.PlacesAsCosets

noncomputable section

namespace PadicSections
namespace G
namespace LayerPlacesOver

open B FiniteLevelTraceDefs LayerFrobenius TwistedConjugacySolutions CurveTraceFormula

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem conj_apply {ph : twT k L A l S ≃+* twT k L A l S} {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S}
    (hα : ∀ g, twIsConj ph g (α g)) (e : towerGaloisGroup₂ k L A l S) (a : twT k L A l S) :
    e (ph a) = ph ((α.symm e) a) := by
  have := hα (α.symm e) (ph a)
  rwa [MulEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] at this

theorem psi_mem_act {ph : twT k L A l S ≃+* twT k L A l S} {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S}
    (hα : ∀ g, twIsConj ph g (α g)) {gx g : towerGaloisGroup₂ k L A l S} {W0 : towerPlace k L A l S}
    (hk : keeps ph gx W0) (h : towerGaloisGroup₂ k L A l S) (a : twT k L A l S) :
    g (ph a) ∈ (ptCuspA_act h W0).1 ↔
      a ∈ (ptCuspA_act (α.symm (g⁻¹ * h * gx)) W0).1 := by
  rw [ptCuspA_mem_act, ptCuspA_mem_act]
  have e1 : h.symm (g (ph a)) = ph ((α.symm (h⁻¹ * g)) a) := by
    rw [← conj_apply hα, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  rw [e1]
  set b := (α.symm (h⁻¹ * g)) a
  have e2 : ph b = gx (ph ((α.symm gx)⁻¹ b)) := by
    rw [conj_apply hα, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  rw [e2, hk]
  have e3 : (α.symm (g⁻¹ * h * gx)).symm a = (α.symm gx)⁻¹ b := by
    rw [← AlgEquiv.aut_inv]
    show ((α.symm (g⁻¹ * h * gx))⁻¹) a = ((α.symm gx)⁻¹ * α.symm (h⁻¹ * g)) a
    congr 1
    have e4 : (g⁻¹ * h * gx)⁻¹ = gx⁻¹ * (h⁻¹ * g) := by group
    rw [← map_inv, e4, map_mul, map_inv]
  rw [e3]

theorem push_fix_iff {F : Type} [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (V : HPlace k F) :
    HPlace.push s V = V ↔ ∀ x : F, (x ∈ V.1 ↔ s.σ x ∈ V.1) := by
  constructor
  · intro h x
    have := congrArg (fun W : HPlace k F => s.σ x ∈ W.1) h
    simp only [HPlace.push, ValuationSubring.mem_comap] at this
    rw [← this]
    simp
  · intro h
    apply Subtype.ext
    ext y
    simp only [HPlace.push, ValuationSubring.mem_comap]
    have := h (s.σ.symm y)
    rw [RingEquiv.apply_symm_apply] at this
    exact this

theorem act_lies (h : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    (ptCuspA_act h W).1.comap (algebraMap L (twT k L A l S)) =
      W.1.comap (algebraMap L (twT k L A l S)) := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ptCuspA_mem_act]
  rw [AlgEquiv.commutes]

theorem res_comap (U : Subgroup (towerGaloisGroup₂ k L A l S)) (W : towerPlace k L A l S) :
    (ptCuspA_res U W).comap (algebraMap L (towerLayerField U)) = W.1.comap (algebraMap L (twT k L A l S)) := by
  ext x
  rfl

end LayerPlacesOver
end G
end PadicSections
