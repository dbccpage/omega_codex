import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.GaloisResiduePairing

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

noncomputable def ConjValuationRingEquiv (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) :
    s.w.comap (σ.symm : Ω →+* Ω) ≃+* s.w where
  toFun x := ⟨σ.symm x, x.2⟩
  invFun y := ⟨σ y, by
    show σ.symm (σ y) ∈ s.w
    rw [AlgEquiv.symm_apply_apply]; exact y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

noncomputable def ConjSpecialization (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) : Sp Ω where
  w := s.w.comap (σ.symm : Ω →+* Ω)
  ρ := s.ρ.comp (ConjValuationRingEquiv s σ).toRingHom
  loc := ⟨fun a ha => by
    have h1 : IsUnit (ConjValuationRingEquiv s σ a) := s.loc.map_nonunit _ ha
    have h2 := h1.map (ConjValuationRingEquiv s σ).symm.toRingHom
    simpa using h2⟩

theorem mem_conjSpecialization_iff (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) (x : Ω) :
    x ∈ (ConjSpecialization s σ).w ↔ σ.symm x ∈ s.w := Iff.rfl

theorem conjSpecialization_specializesTo_iff (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) (a b : Ω) :
    (ConjSpecialization s σ).SpecializesTo₂ (σ a) b ↔ s.SpecializesTo₂ a b := by
  constructor
  · rintro ⟨h, hb⟩
    have h' : a ∈ s.w := by simpa [mem_conjSpecialization_iff] using h
    refine ⟨h', ?_⟩
    rw [← hb]
    show s.ρ ⟨a, h'⟩ = s.ρ ⟨σ.symm (σ a), _⟩
    congr 1; ext; simp
  · rintro ⟨h, hb⟩
    have h' : σ a ∈ (ConjSpecialization s σ).w := by
      show σ.symm (σ a) ∈ s.w
      simpa using h
    refine ⟨h', ?_⟩
    rw [← hb]
    show s.ρ ⟨σ.symm (σ a), _⟩ = s.ρ ⟨a, h⟩
    congr 1; ext; simp

theorem conjSpecialization_ov (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    (hs : s.IsSpecializationOver (k0 K k Ω)) : (ConjSpecialization s σ).IsSpecializationOver (k0 K k Ω) := by
  intro c hc
  have := (conjSpecialization_specializesTo_iff s σ c c).2 (hs c hc)
  rwa [hσ c hc] at this

end PadicSections.G.Mv
