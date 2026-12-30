import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.FiniteCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp

def form {k : Fld} [NumberField k] (N : ℕ) (hN : 0 < N) (φ : RamanujanSelberg.G k N → ℂ) (h : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.Form k :=
  ⟨N, hN, φ, h⟩

def ThetaComponentConjugateSelfDual : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j (hj : RamanujanSelberg.IsCuspForm (φ j)),
        UnitaryTraceFormula.ConjSelfDual (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj)

def ComponentWeightMatches : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j (hj : RamanujanSelberg.IsCuspForm (φ j)),
        HasWeight Tw.l (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj)

def Cen : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j (hj : RamanujanSelberg.IsCuspForm (φ j)),
        ∀ t₀ ∈ Tw.Floor i.1, i.2.1 = {t' ∈ Tw.Floor i.1 | SameFam Tw i.1 t₀ t'} → ∀ f₀ : RamanujanSelberg.Form k, Tw.Member i.1 t₀ f₀ →
          ∃ ω, HasCentralCharacter₂ f₀ ω ∧ HasCentralCharacter₂ (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj) ω

def ThetaComponentsEllipticAtS : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j (hj : RamanujanSelberg.IsCuspForm (φ j)),
        (∀ w ∈ Tw.Sd, Elliptic i.1 w (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj)) ∧
        (∀ w ∈ Tw.Sf, CondLe Tw.e₀ w (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj) ∧ ArtinGalois.Aut.IsSupercuspidalAt w (φ j)) ∧
        ∀ t₀ ∈ Tw.Floor i.1, i.2.1 = {t' ∈ Tw.Floor i.1 | SameFam Tw i.1 t₀ t'} →
          ∀ (f₀ : RamanujanSelberg.Form k) (hf₀ : f₀.n = Tw.N) (hf : (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj).n = Tw.N),
            Tw.Member i.1 t₀ f₀ → ∀ w ∈ Tw.S, ∃ σ σ', ArtinGalois.Aut.Loc w f₀.φ σ ∧
              ArtinGalois.Aut.Loc w (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj).φ σ' ∧
              LocalCorrespondence.Irr.Iso (hf₀ ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N)


def ComponentsConjugateSelfDualOfInputs : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGalois.AutomorphicHeckeAnalysis.Sq.Bd → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaCuspidality → ThetaComponentConjugateSelfDual

def XWt : Prop := ComponentWeightMatches
def CentralCharacterOfSystem : Prop := ArtinGalois.SliceCentralCharacter.SysCen → Cen
def ThetaComponentsAtSOfInputs : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ThetaComponentsEllipticAtS
def J : Prop := ComponentWeightMatches → Cen → ThetaComponentsEllipticAtS → ThetaComponentConjugateSelfDual → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ComponentMemFamilyInput
end ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness
