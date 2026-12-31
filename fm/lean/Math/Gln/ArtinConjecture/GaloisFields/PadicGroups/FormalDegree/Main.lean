import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SchurOrthogonality
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.d7Join_holds : ArtinGalois.EllipticWhittakerLocal.D7Join := by
  unfold ArtinGalois.EllipticWhittakerLocal.D7Join
  intro hO hS F k _ _ _ _ _ G Q m hD hDy
  obtain ⟨c, C, hc, hC, hb⟩ := hS F k G Q m hD hDy
  refine ⟨c, C, hc, hC, ?_⟩
  intro e ϖ ψ₀ β L σ₁ σ₂ he hϖ hψ hβ hL hI hG hdist W₁ hW₁ W₂ hW₂ h₁ h₂ hs₁ hs₂
  obtain ⟨lam, -, Wb₁, hb₁, Wb₂, hb₂, hone, hid⟩ :=
    hO F k G Q m hD hDy e ϖ ψ₀ β L σ₁ σ₂ he hϖ hψ hβ hL hI hG hdist W₁ hW₁ W₂ hW₂ h₁ h₂ hs₁ hs₂
  obtain ⟨hlo, hhi⟩ := hb e ϖ ψ₀ β L σ₁ σ₂ he hϖ hψ hβ hL hI hG hdist W₁ hW₁ W₂ hW₂ h₁ h₂ hs₁ hs₂
    lam Wb₁ hb₁ Wb₂ hb₂ hone hid
  exact ⟨lam, hlo, hhi, Wb₁, hb₁, Wb₂, hb₂, hone, hid⟩
