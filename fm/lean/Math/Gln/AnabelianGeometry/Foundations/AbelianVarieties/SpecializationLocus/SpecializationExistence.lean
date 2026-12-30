import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.VanishingForward

noncomputable section

open Classical

namespace PadicSections.G.SpecializationExists₂

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem spec_exists (hSp0 : RingHomExtendsToSpecialization) {p : ℕ} (hU : IsUniversalDomain p K k Ω) {N : ℕ} (rx ry : Fin N → Ω)
    (hker : ∀ P : MvPolynomial (Fin N) (k0 K k Ω), MvPolynomial.aeval rx P = 0 →
      MvPolynomial.aeval ry P = 0) :
    ∃ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ ∀ i, s.SpecializesTo₂ (rx i) (ry i) := by
  let φx := MvPolynomial.aeval (R := k0 K k Ω) rx
  let φy := MvPolynomial.aeval (R := k0 K k Ω) ry
  have hrr : ∀ P, ((φx.rangeRestrict P : φx.range) : Ω) = φx P := fun P => rfl
  have H : RingHom.ker φx.rangeRestrict.toRingHom ≤ RingHom.ker φy.toRingHom := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    have h1 := congrArg Subtype.val ha
    exact hker a (by simpa [hrr] using h1)
  let τ0 := AlgHom.liftOfSurjective φx.rangeRestrict φx.rangeRestrict_surjective φy H
  have hτ : ∀ P, τ0 (φx.rangeRestrict P) = φy P := fun P =>
    AlgHom.liftOfSurjective_apply _ _ _ _ P
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : IsAlgClosed (⊤ : Subfield Ω) := IsAlgClosed.of_ringEquiv Ω _ Subfield.topEquiv.symm
  obtain ⟨s, hs, -⟩ := hSp0 Ω φx.range.toSubring ⊤ (τ0.toRingHom : φx.range →+* Ω) this
    (fun _ => Subfield.mem_top _)
  have key : ∀ P, s.SpecializesTo₂ (φx P) (φy P) := by
    intro P
    have := hs (φx.rangeRestrict P)
    rw [← hτ P]
    exact this
  refine ⟨s, fun c hc => ?_, fun i => ?_⟩
  · have := key (MvPolynomial.C ⟨c, hc⟩)
    simpa [φx, φy] using this
  · have := key (MvPolynomial.X i)
    simpa [φx, φy] using this

end PadicSections.G.SpecializationExists₂
