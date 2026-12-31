import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def ComapValuationRingEquiv (σ : Ω ≃ₐ[K] Ω) (s : Sp Ω) :
    (s.w.comap (σ.symm : Ω →+* Ω)) ≃+* s.w where
  toFun x := ⟨σ.symm x.1, x.2⟩
  invFun y := ⟨σ y.1, by
    show σ.symm (σ y.1) ∈ s.w
    simp⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

def ConjugateSpecialisation (σ : Ω ≃ₐ[K] Ω) (s : Sp Ω) : Sp Ω where
  w := s.w.comap (σ.symm : Ω →+* Ω)
  ρ := (σ : Ω →+* Ω).comp (s.ρ.comp (ComapValuationRingEquiv σ s : _ →+* s.w))
  loc := by
    refine ⟨fun x hx => ?_⟩
    have h1 : IsUnit (s.ρ (ComapValuationRingEquiv σ s x)) := by
      have h0 := hx.ne_zero
      exact isUnit_iff_ne_zero.2 (fun h00 => h0 (by
        show σ (s.ρ (ComapValuationRingEquiv σ s x)) = 0
        rw [h00, map_zero]))
    have h2 : IsUnit (ComapValuationRingEquiv σ s x) := s.loc.map_nonunit _ h1
    simpa using h2.map (ComapValuationRingEquiv σ s).symm

theorem conjugateSpecialisation_residue (σ : Ω ≃ₐ[K] Ω) (s : Sp Ω) (x : (ConjugateSpecialisation σ s).w) :
    (ConjugateSpecialisation σ s).ρ x = σ (s.ρ ⟨σ.symm x.1, x.2⟩) := rfl

theorem conjugateSpecialisation_to_iff (σ : Ω ≃ₐ[K] Ω) (s : Sp Ω) (a b : Ω) :
    (ConjugateSpecialisation σ s).SpecializesTo₂ a b ↔ s.SpecializesTo₂ (σ.symm a) (σ.symm b) := by
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨ha, ?_⟩
    rw [← hb, conjugateSpecialisation_residue]
    simp
  · rintro ⟨ha, hb⟩
    refine ⟨ha, ?_⟩
    rw [conjugateSpecialisation_residue]
    have : s.ρ ⟨σ.symm a, ha⟩ = σ.symm b := hb
    rw [this]
    simp

theorem conjugateSpecialisation_to_apply_iff (σ : Ω ≃ₐ[K] Ω) (s : Sp Ω) (a b : Ω) :
    (ConjugateSpecialisation σ s).SpecializesTo₂ (σ a) (σ b) ↔ s.SpecializesTo₂ a b := by
  rw [conjugateSpecialisation_to_iff]; simp

theorem to_inv_iff_conjugateSpecialisation_to (σ : Ω ≃ₐ[K] Ω) (s : Sp Ω) (a b : Ω) :
    s.SpecializesTo₂ (σ⁻¹ a) (σ⁻¹ b) ↔ (ConjugateSpecialisation σ s).SpecializesTo₂ a b := by
  rw [conjugateSpecialisation_to_iff]; rfl

end PadicSections.G.Mv
