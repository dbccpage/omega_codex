import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TrivialPoint

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def TwistedSpecializationRingHom (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) :
    (s.w.comap (σ : Ω →+* Ω)) →+* s.w where
  toFun a := ⟨σ a, a.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def TwistedSpecialization (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) : Sp Ω where
  w := s.w.comap (σ : Ω →+* Ω)
  ρ := s.ρ.comp (TwistedSpecializationRingHom s σ)
  loc := ⟨fun a ha => by
    have := s.loc
    have h1 : IsUnit (TwistedSpecializationRingHom s σ a) := IsUnit.of_map s.ρ _ ha
    obtain ⟨u, hu⟩ := h1
    have hb : σ.symm u.inv ∈ s.w.comap (σ : Ω →+* Ω) := by
      show σ (σ.symm (u.inv : Ω)) ∈ s.w
      rw [AlgEquiv.apply_symm_apply]; exact u.inv.2
    have e : (u.val : Ω) = σ a := by rw [show u.val = (u : s.w) from rfl, hu]; rfl
    have hm : (a : Ω) * σ.symm (u.inv : Ω) = 1 := by
      apply σ.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, map_one, ← e]
      exact congrArg Subtype.val u.val_inv
    have hm' : σ.symm (u.inv : Ω) * (a : Ω) = 1 := by rw [mul_comm]; exact hm
    exact (Units.mk a ⟨_, hb⟩ (Subtype.ext hm) (Subtype.ext hm')).isUnit⟩

theorem twistedSpecialization_to_iff (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) (a b : Ω) :
    (TwistedSpecialization s σ).SpecializesTo₂ a b ↔ s.SpecializesTo₂ (σ a) b := by
  constructor
  · rintro ⟨h, hb⟩; exact ⟨h, hb⟩
  · rintro ⟨h, hb⟩; exact ⟨h, hb⟩

theorem twistedSpecialization_ov (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) (L : IntermediateField K Ω) (hs : s.IsSpecializationOver L)
    (hσ : ∀ c ∈ L, σ c = c) : (TwistedSpecialization s σ).IsSpecializationOver L := by
  intro c hc
  rw [twistedSpecialization_to_iff, hσ c hc]
  exact hs c hc

end PadicSections.G
