import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertWeight
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.PeriodInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor

def inertIntegralTranslateIndicator {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
    {N : ℕ} (t : Q.x.G N) (y : Matrix (Fin N) (Fin N) Q.x.K) : ℂ :=
  if Q.InLocalSymmetricSpace y ∧ ∀ i j, ‖(Q.act y t.val) i j‖ ≤ 1 then 1 else 0

def normalizedHaarMeasureGLIntegers {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
    (N : ℕ) :=
  (Q.Dx.dk N Set.univ)⁻¹ • Q.Dx.dk N

def InertTestFunctionIsIndicator : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
    ∀ h : ¬ (places k).split v, ∃ c : ℂ, ∀ i (y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K),
      (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h y = c * inertIntegralTranslateIndicator (g.Qi v h) (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) y

def SphLine : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
    ∀ h : ¬ (places k).split v, ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
      ∀ t W, SphAt (g.Qi v h) σ t W → ∀ X ∈ σ.Wh (g.Qi v h).Dx.ψ,
        (∫ u, (g.Qi v h).per ((g.Qi v h).tr u.1 X) ∂(normalizedHaarMeasureGLIntegers (g.Qi v h) (2 * n + 1))) * (g.Qi v h).kirillovProduct₂ W W =
          (g.Qi v h).kirillovProduct₂ X W * (g.Qi v h).per W

def KirillovFormInvariant : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
    ∀ h : ¬ (places k).split v, ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
        (∀ X ∈ σ.Wh (g.Qi v h).Dx.ψ, ∀ Y ∈ σ.Wh (g.Qi v h).Dx.ψ, ∀ a : (g.Qi v h).x.G (2 * n + 1),
          (g.Qi v h).kirillovProduct₂ ((g.Qi v h).tr a X) ((g.Qi v h).tr a Y) = (g.Qi v h).kirillovProduct₂ X Y) ∧
        (∀ X ∈ σ.Wh (g.Qi v h).Dx.ψ, ∀ Y ∈ σ.Wh (g.Qi v h).Dx.ψ, (g.Qi v h).kirillovProduct₂ Y X = conj ((g.Qi v h).kirillovProduct₂ X Y)) ∧
        (∀ X ∈ σ.Wh (g.Qi v h).Dx.ψ, ∀ Y ∈ σ.Wh (g.Qi v h).Dx.ψ,
          (∀ Z ∈ σ.Wh (g.Qi v h).Dx.ψ, (g.Qi v h).kirillovProduct₂ X Z = (g.Qi v h).kirillovProduct₂ Y Z) → X = Y) ∧
        ∀ X ∈ σ.Wh (g.Qi v h).Dx.ψ, X ≠ 0 → (g.Qi v h).kirillovProduct₂ X X ≠ 0

def PerInvV : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
    ∀ h : ¬ (places k).split v, ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
        (g.Qi v h).Dist σ

def InertLocalUnfolding : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (G : Glob (maximalRealSubfield k) k) (Q : QL G) (m : ℕ)
  (σ : LocalCorrespondence.Irr Q.x (m + 1)) (t : Q.x.G (m + 1)), Q.Dist σ → ∀ W ∈ σ.Wh Q.Dx.ψ,
    ∫ s, inertIntegralTranslateIndicator Q t s * conj (Q.InertTestFunctionOfWhittaker W s) ∂(nμ Q m) = conj (∫ u, Q.per (Q.tr (u.1 * t⁻¹) W) ∂(normalizedHaarMeasureGLIntegers Q (m + 1)))

def InSDense : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (v : (places k).V)
  (h : ¬ (places k).split v) (y : Matrix (Fin N) (Fin N) (g.Qi v h).x.K), (g.Qi v h).InLocalSymmetricSpace y →
    ∃ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s ∧ (cpt (g.Qi v h).w s).val = y ∧ (∀ w : RamanujanSelberg.Pl k, w ≠ (g.Qi v h).w → cpt w s = 1) ∧
      ∀ w, cI w s = 1

def I1b : Prop := InertTestFunctionIsIndicator → SphLine → KirillovFormInvariant → PerInvV → InertLocalUnfolding → InSDense → ArtinGalois.AutomorphicHeckeAnalysis.Mz.Norm2Y → ArtinGalois.AutomorphicHeckeAnalysis.Mz.TensorY →
  ArtinGalois.AutomorphicHeckeAnalysis.Mz.Per2Y → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.PeriodLeftTranslationInvariant → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.Lift → ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.I1
end ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs
