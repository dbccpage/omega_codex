import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LimitIsoSymmetry

open B FrattiniFrame UltralimitFunctionField FamilyLimitIsomorphism LimitIsomorphismProperties

def inv {F : Fam} {U : Ultrafilter ℕ} {s t : ℕ → MarkedFamilyMember F} (Θ : LimIso F U s t) : LimIso F U t s where
  n0 := Θ.n0
  hs := Θ.ht
  ht := Θ.hs
  D := Θ.D'
  D' := Θ.D
  thK := Θ.thK.symm
  th := Θ.th.symm
  ovK := by
    intro c
    have h := Θ.ovK (Θ.thK.symm c)
    rw [RingEquiv.apply_symm_apply] at h
    rw [← h, RingEquiv.symm_apply_apply]
  preservesFunctionField := by
    intro x
    have h := Θ.preservesFunctionField (Θ.th.symm x)
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm
  carriesPlaceGeneralLabelSequence := by
    intro c x' x hx
    have hx' : Θ.th (algebraMap _ _ x) = algebraMap _ _ x' := by
      rw [← hx, RingEquiv.apply_symm_apply]
    exact (Θ.carriesPlaceGeneralLabelSequence c x x' hx').symm
  carriesMarkedPoints := by
    intro a x' x hx
    have hx' : Θ.th (algebraMap _ _ x) = algebraMap _ _ x' := by
      rw [← hx, RingEquiv.apply_symm_apply]
    exact (Θ.carriesMarkedPoints a x x' hx').symm
  ze := by
    rw [← Θ.ze, RingEquiv.symm_apply_apply]
  nu := by
    obtain ⟨q, hq⟩ := Θ.nu
    refine ⟨q⁻¹, fun g' g hg => ?_⟩
    have h := hq g g' (fun y y' hy => by
      have := hg y' y (by rw [hy, RingEquiv.symm_apply_apply])
      rw [this, RingEquiv.apply_symm_apply])
    rw [h]
    group

end LimitIsoSymmetry

theorem LimitIsoSymmetry.limitIsoSymmetricOverConstants_holds : LimitIsomorphismProperties.LimitIsoSymmetricWithConstantMap := by
  intro F _ U _ s t Θ
  exact ⟨LimitIsoSymmetry.inv Θ, rfl⟩

theorem LimitIsoSymmetry.symm_holds : LimitIsomorphismProperties.LimitIsoSymmetric := by
  intro F hF U hU s t ⟨Θ⟩
  obtain ⟨Θ', _⟩ := LimitIsoSymmetry.limitIsoSymmetricOverConstants_holds F hF U hU s t Θ
  exact ⟨Θ'⟩

end G
end PadicSections
