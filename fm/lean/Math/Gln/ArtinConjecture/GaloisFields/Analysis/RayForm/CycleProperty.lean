import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
noncomputable section

theorem ArtinGalois.Z.dualCycleIntegralOfFormLemmas_holds : ArtinGalois.Z.DualCycleIntegralOfFormLemmas := by
  unfold ArtinGalois.Z.DualCycleIntegralOfFormLemmas
  intro hyp308 hOm hBe
  unfold ArtinGalois.Z.DualCycleIntegralOfHasSum
  intro h1a h1b h2 hPS hQ hQL hStY
  unfold ArtinGalois.Z.DualCycleIntegral
  intro hS1 K _ _ N X₀ b₀'
  obtain ⟨ε₁, h₁⟩ := hOm hyp308 h1a h1b h2 hPS hQ hQL hStY hS1 K N X₀
  obtain ⟨ε₂, h₂⟩ := hBe hyp308 h1a h1b h2 hPS hQ hQL hStY hS1 K N X₀ b₀'
  refine ⟨ε₁ * ε₂, ?_⟩
  intro X b hfix hb D η' η z' z φ hD hη' hη hz' hz hφ
  obtain ⟨om, hIs, hom, hI⟩ := h₁ X hfix D η' η φ hD hη' hη hφ
  obtain ⟨β, hβ, hβ1, hβ2⟩ := h₂ X b hfix hb D η om φ hD hη hφ hIs hom z' hz'.1
  rw [hI, hz'.2 om hom, hβ1, hz.2 β hβ, hβ2 z hz.1]
  push_cast
  ring
