import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.PeriodImpliesMember
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Cd
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

variable {k : Fld} [NumberField k] [IsCMField k]

def bar (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N : ℕ} (x : RamanujanSelberg.G k N) : RamanujanSelberg.G k N := Matrix.GeneralLinearGroup.map c.toRingHom x

def H1 (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (N : ℕ) : Set (RamanujanSelberg.G k N) := {x | bar c x = x ∧ ArtinGalois.SliceCentralCharacter.ab x = 1}

def Γr (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (N : ℕ) : Subgroup (RamanujanSelberg.G k N) :=
  (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))).range ⊓
    MonoidHom.eqLocus (Matrix.GeneralLinearGroup.map c.toRingHom) (MonoidHom.id (RamanujanSelberg.G k N))

def Per (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (N : ℕ) (ψ : RamanujanSelberg.G k N → ℂ) : Prop :=
  letI : MeasurableSpace (RamanujanSelberg.G k N) := borel _
  ∃ (μ : Measure (RamanujanSelberg.G k N)) (D : Set (RamanujanSelberg.G k N)), IsFiniteMeasureOnCompacts μ ∧ μ (H1 c N)ᶜ = 0 ∧
    (∀ h ∈ H1 c N, μ.map (h * ·) = μ) ∧ IsFundamentalDomain (Γr c N) D μ ∧ ∫ x in D, ψ x ∂μ ≠ 0

def ThetaComponentCentreInvariant : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j, ∀ u : (RamanujanSelberg.Ad k)ˣ, g.c u.val = u.val →
        ∀ x, φ j (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) u * x) = φ j x

def ThetaComponentTranslatePeriod : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j, ∃ y, Per g.c (2 * n + 1) fun x => φ j (x * y)

def FlickerConjugateSelfDualOfPeriod : Prop := Tree → SatakeG → ∀ (k : Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ∀ f : RamanujanSelberg.Form k, ArtinGalois.Aut.Sph f.φ → (∀ᶠ v in Filter.cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a) →
    (∀ u : (RamanujanSelberg.Ad k)ˣ, c u.val = u.val → ∀ x, f.φ (RamanujanSelberg.blockScalarDiagonal f.n u * x) = f.φ x) →
    (∃ y, Per c f.n fun x => f.φ (x * y)) → UnitaryTraceFormula.ConjSelfDual f


def ThetaComponentPeriodOfInputs : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGalois.AutomorphicHeckeAnalysis.Sq.Bd → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaCuspidality → ThetaComponentTranslatePeriod
def ConjugateSelfDualOfPeriodOfInputs : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → FlickerConjugateSelfDualOfPeriod
def J : Prop := ThetaComponentTranslatePeriod → FlickerConjugateSelfDualOfPeriod → ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness.J ∧ ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness.ComponentsConjugateSelfDualOfInputs
end ArtinGalois.AutomorphicHeckeAnalysis.Cd
