import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.SplitPlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open ArtinGalois.EllipticWhittakerLocal

section loc
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem schur_inverseFormalDegree_unique (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS) (G : Glob F k) (Q : QS G) (m : ℕ) (hD1 : IsCompactMeasureNormalized Q.D)
    (hD2 : IsCompactMeasureNormalized Q.Dy) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (hSC : σ₁.SC) (hdu : σ₁.IsDual σ₂)
    (hω : ∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1)
    (W₁ W₁' : Q.x.G (m + 1) → ℂ) (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ) (hW₁' : W₁' ∈ σ₁.Wh Q.D.ψ)
    (W₂ W₂' : Q.x.G (m + 1) → ℂ) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) (hW₂' : W₂' ∈ σ₂.Wh Q.D.ψ⁻¹)
    (h1 : W₁ 1 = 1) (h2 : W₂ 1 = 1) (h1' : W₁' 1 = 1) (h2' : W₂' 1 = 1) (b b' : ℝ)
    (hb : Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b) (hb' : Q.Bv (Q.SplitTestFunctionOfWhittaker W₁' W₂') σ₁ σ₂ b') : b = b' := by
  obtain ⟨-, bS, -, hS⟩ := hSch F k G Q m hD1 hD2 σ₁ σ₂ hSC hdu hω
  have e1 : (b : ℂ) = bS := (hS W₁ hW₁ W₂ hW₂ h1 h2).2 b hb
  have e2 : (b' : ℂ) = bS := (hS W₁' hW₁' W₂' hW₂' h1' h2').2 b' hb'
  exact_mod_cast e1.trans e2.symm

theorem inverseFormalDegree_pos (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS) (G : Glob F k) (Q : QS G) (m : ℕ) (hD1 : IsCompactMeasureNormalized Q.D)
    (hD2 : IsCompactMeasureNormalized Q.Dy) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (hSC : σ₁.SC) (hdu : σ₁.IsDual σ₂)
    (hω : ∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1)
    (W₁ : Q.x.G (m + 1) → ℂ) (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ) (W₂ : Q.x.G (m + 1) → ℂ) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹)
    (h1 : W₁ 1 = 1) (h2 : W₂ 1 = 1) (b : ℝ) (hb : Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b) : 0 < b := by
  obtain ⟨-, bS, hbS, hS⟩ := hSch F k G Q m hD1 hD2 σ₁ σ₂ hSC hdu hω
  have e1 : (b : ℂ) = bS := (hS W₁ hW₁ W₂ hW₂ h1 h2).2 b hb
  have : b = bS := by exact_mod_cast e1
  rw [this]; exact hbS

theorem exists_inverseFormalDegree (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS) (G : Glob F k) (Q : QS G) (m : ℕ) (hD1 : IsCompactMeasureNormalized Q.D)
    (hD2 : IsCompactMeasureNormalized Q.Dy) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (hSC : σ₁.SC) (hdu : σ₁.IsDual σ₂)
    (hω : ∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1)
    (W₁ : Q.x.G (m + 1) → ℂ) (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ) (W₂ : Q.x.G (m + 1) → ℂ) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹)
    (h1 : W₁ 1 = 1) (h2 : W₂ 1 = 1) : ∃ b : ℝ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b := by
  obtain ⟨-, bS, hbS, hS⟩ := hSch F k G Q m hD1 hD2 σ₁ σ₂ hSC hdu hω
  exact ⟨bS, (hS W₁ hW₁ W₂ hW₂ h1 h2).1⟩

theorem inverseFormalDegree_bound_deepPlace (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS) (hD : SplitDeepPlaceWhittakerBound (F := F) (k := k)) (G : Glob F k) (Q : QS G) (m : ℕ)
    (hodd : Odd (m + 1)) (hD1 : IsCompactMeasureNormalized Q.D) (hD2 : IsCompactMeasureNormalized Q.Dy) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω₂ : Q.x.Kˣ →* ℂˣ),
      ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.SC → σ₁.IsDual σ₂ → (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) →
      σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω₂ →
      ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 → ∀ b : ℝ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b →
        c * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ)) ≤ b ∧ b ≤ C * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ)) := by
  obtain ⟨c, C, hc, hC, hd⟩ := hD G Q m hodd hD1 hD2
  refine ⟨c, C, hc, hC, ?_⟩
  intro e σ₁ σ₂ ω₂ hE hSC hdu hω hg1 hg2 hcc W₁ hW₁ W₂ hW₂ h1 h2 b hb
  obtain ⟨hDist, -⟩ := hSch F k G Q m hD1 hD2 σ₁ σ₂ hSC hdu hω
  obtain ⟨W₁', hW₁', W₂', hW₂', h1', h2', -, -, ⟨b', hb', hlo, hhi⟩, -⟩ := hd e σ₁ σ₂ ω₂ hE hg1 hg2 hcc hDist
  have : b = b' := schur_inverseFormalDegree_unique hSch G Q m hD1 hD2 σ₁ σ₂ hSC hdu hω W₁ W₁' hW₁ hW₁' W₂ W₂' hW₂ hW₂' h1 h2 h1' h2' b b' hb hb'
  rw [this]; exact ⟨hlo, hhi⟩

end loc
end ArtinGaloisProofs.SplitPlacesMass
