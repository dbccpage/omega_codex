import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.LocalWeights
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights

def SphAt {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
    {m : ℕ} (σ : LocalCorrespondence.Irr Q.x (m + 1)) (t : Q.x.G (m + 1)) (W : Q.x.G (m + 1) → ℂ) : Prop :=
  W ∈ σ.Wh Q.Dx.ψ ∧ (∀ (a : Q.x.G (m + 1)) (u : Q.x.G (m + 1)), (∀ i j, ‖u.val i j‖ ≤ 1) →
    (∀ i j, ‖(u⁻¹ : Q.x.G (m + 1)).val i j‖ ≤ 1) → W (a * u) = W a) ∧ W t = 1

def I1 : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
    ∀ h : ¬ (places k).split v, ∃ c : ℂ, ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
      ∀ W, SphAt (g.Qi v h) σ (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) W → ∀ b : ℂ,
        ((g.Qi v h).IsInertWhittakerValue (nμ (g.Qi v h) (2 * n)) ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h) σ b ↔
          b * (g.Qi v h).kirillovProduct₂ W W = c * conj ((g.Qi v h).per W))

def I2 : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
    ∀ h : ¬ (places k).split v, ∃ c : ℂ, ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
      ∀ W, SphAt (g.Qi v h) σ (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) W → (g.Qi v h).per W = c * lAs (base T) v π

def I3 : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
    ∀ h : ¬ (places k).split v, ∃ c : ℝ, 0 < c ∧ ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
      ∀ W, SphAt (g.Qi v h) σ (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) W →
        (g.Qi v h).kirillovProduct₂ W W = ((c * ‖localRankinSelbergLAtOne (base T) v π‖ : ℝ) : ℂ)

def I4 : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
    ∀ h : ¬ (places k).split v, ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
      (∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ ∧ ArtinGalois.Aut.Loc (g.Qi v h).w φ σ) ∧
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
        ∃ W, SphAt (g.Qi v h) σ (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) W

def InertWeightOfPieces : Prop := I1 → I2 → I3 → I4 → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights.LBd → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights.WtIn
end ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor
