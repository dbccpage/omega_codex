import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.CommutingStatements

noncomputable section

namespace PadicSections
namespace G

theorem descent_commutes_of_steps (hG : DescentCommutesGeometric) (hP : DescentFrobeniusLiftExists) (hC : TwistedFrobeniusTrivialOnConstants) (hN : GeometricPartConjInvariant)
    (hZ : GeometricCentralizerTrivial) (hL : DescentCommutesOfGenerators) : UnramifiedIsoCommutesWithGroupIso := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ g₁ g₂ al hh al' hov hki th' hth th hco
  have ctx : DescentCommutingHypotheses p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al th := ⟨hh, al', hov, hki, th', hth, hco⟩
  have geo := hG p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al th ctx
  obtain ⟨ph, hph⟩ := hP p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al th ctx
  have cst := hC p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al th ctx ph hph
  obtain ⟨hp, hl, hlp, _, hc2, _, _, hf2, _, hg2, _, hy2, _, _⟩ := hh
  let ψ : hcM ka₂ K₂ l S₂ ≃+* hcM ka₂ K₂ l S₂ :=
    ((ph.toRingEquiv.trans th).trans (al ph).symm.toRingEquiv).trans th.symm
  have hψ : ∀ x, ψ x = th.symm ((al ph).symm (th (ph x))) := fun x => rfl
  have geo' : ∀ h : hcGal ka₂ K₂ l S₂, hcActsAs ka₂ K₂ l S₂ h 0 →
      ∀ w, th.symm (al h w) = h (th.symm w) := by
    intro h hh0 w
    have := geo h hh0 (th.symm w)
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, RingEquiv.symm_apply_apply]
  have comm : ∀ h : hcGal ka₂ K₂ l S₂, hcActsAs ka₂ K₂ l S₂ h 0 → ∀ x, ψ (h x) = h (ψ x) := by
    intro h hh0 x
    have hc : hcActsAs ka₂ K₂ l S₂ (ph * h * ph⁻¹) 0 := hN ka₂ K₂ l S₂ h ph hh0
    have e1 : ph (h x) = (ph * h * ph⁻¹) (ph x) := by
      simp [AlgEquiv.mul_apply]
    have e2 : th ((ph * h * ph⁻¹) (ph x)) = al (ph * h * ph⁻¹) (th (ph x)) :=
      (geo _ hc (ph x)).symm
    have e3 : (al ph).symm (al (ph * h * ph⁻¹) (th (ph x))) = al h ((al ph).symm (th (ph x))) := by
      rw [map_mul, map_mul, map_inv]
      simp [AlgEquiv.mul_apply]
    rw [hψ, hψ, e1, e2, e3, geo' h hh0]
  have hid := hZ p l ka₂ K₂ S₂ g₂ hp hl hlp hc2 hf2 hg2 hy2 ψ (fun x hx => cst x hx) comm
  have hph' : ∀ x, al ph (th x) = th (ph x) := by
    intro x
    have := hid x
    rw [hψ] at this
    have e := congrArg th this
    rw [RingEquiv.apply_symm_apply] at e
    have e' := congrArg (al ph) e
    rw [AlgEquiv.apply_symm_apply] at e'
    exact e'.symm
  exact hL p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al th ctx geo ph hph hph'

end G
end PadicSections

end
