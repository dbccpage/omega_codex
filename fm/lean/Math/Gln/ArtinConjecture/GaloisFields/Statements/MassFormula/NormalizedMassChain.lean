import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section

namespace ArtinGalois.AutomorphicHeckeAnalysis.L12
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

def EOk {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (x : Finset (places k).V × RamanujanSelberg.G k (2 * n + 1)) : Prop :=
  (∀ v ∈ (W0 T Tw n gc).S, v ∈ x.1) ∧ g.bar x.2 = x.2 ∧ (∀ a b, (x.2.val a b).1 = if a = b then 1 else 0) ∧ x.2.val.IsDiag ∧
  (∀ v : (places k).V, v ∉ x.1 ∨ v ∈ (W0 T Tw n gc).S → cpt v.1 x.2 = 1 ∧ cpt (conjOf v.1) x.2 = 1) ∧
  (∀ r, (g.Z r).Unr (x.1.image (·.1) ∪ x.1.image fun v => conjOf v.1)) ∧ ∀ i μ, IsSupportedOffS T Tw n gc μ → ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S x.1 x.2 i μ D ∧
  ∀ v : (places k).V, v ∉ (W0 T Tw n gc).S → ∀ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ∀ a b : Fin (2 * n + 1),
    b.val = a.val + 1 →
    (∀ y : w.adicCompletion k, ‖y‖ ≤ 1 →
      (g.Z (2 * n + 1)).ψl w ((cpt w x.2).val a a * ((cpt w x.2).val b b)⁻¹ * y) = 1) ∧
    ∃ y : w.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q w ∧ (g.Z (2 * n + 1)).ψl w ((cpt w x.2).val a a * ((cpt w x.2).val b b)⁻¹ * y) ≠ 1
def IsMassFormulaSystem {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L9.HasStandardSupport S ∧ ∃ E₀, EOk S E₀
def E0 {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : Finset (places k).V := if h : ∃ x, EOk S x then h.choose.1 else ∅
def T0 {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : RamanujanSelberg.G k (2 * n + 1) := if h : ∃ x, EOk S x then h.choose.2 else 1
def DsW {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) : FiniteLocalData g n :=
  if h : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (E0 S) (T0 S) i μ D then h.choose else ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩
def MassN4 : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) (G : GeometricSideData Tw n), IsMassFormulaSystem S → S.HasSpectralMasses G → Mass T gc G
def SysEx5 : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∃ (O : ℝ) (κ₀ : ℕ), ∀ (κ : ℕ) (Tw : Tower2 k),
  Tw.N = 2 * n + 1 → κ₀ ≤ κ → κ ≤ Tw.Gap → ∃ S : Sys T Tw n gc g κ O, IsMassFormulaSystem S
def NormalizedGeometricSide : Prop := Coef → GlEx → SysEx5 → SpectralSideExpansion → ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumOrbitSum → LamN → ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardLocalDatumBound → ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemEstimate → MassN4 → L6 → L6H → FamilyFunctionalEquation₃ → Geo
def GeometricSideOfMomentBounds₂ : Prop := ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → SatakeBoundAndDual → NormalizedGeometricSide
end ArtinGalois.AutomorphicHeckeAnalysis.L12

namespace ArtinGalois.AutomorphicHeckeAnalysis.Mz
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9

section defsY
variable {k : Fld} [NumberField k] [IsCMField k]
def InWhittakerModelOffPlaces (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (E₀ : Finset (places k).V) (τ : ArtinGalois.PW.Mem Tw i)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : Prop :=
  ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E₀, w ≠ v.1 ∧ w ≠ conjOf v.1) → ∀ (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)),
    IsFormOfMember τ φ₀ → ArtinGalois.Aut.Loc w φ₀ σ → Wf w ∈ σ.Wh ((g.Z (2 * n + 1)).ψl w)
def InMod2 (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (E₀ : Finset (places k).V) (τ : ArtinGalois.PW.Mem Tw i)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : Prop :=
  InMod g E₀ τ Wf ∧ InWhittakerModelOffPlaces g E₀ τ Wf
end defsY

def Proj2Y : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i, ∃ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ,
    (∀ τ, IsVectorOfMember τ (ψ τ) ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ψ τ)) ∧ (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) ∧
    ∀ μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
      ∑ᶠ τ : ArtinGalois.PW.Mem Tw i, (g.Z _).WhittakerCoefficientAt (ψ τ) 1 * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2

def TensorY : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ V : Submodule ℂ (ArF k (2 * n + 1)), ∀ i (τ : ArtinGalois.PW.Mem Tw i),
    (∀ Wi ∈ V, ∀ Wf, InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf) ∧
    (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ → ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ) (Ws : Fin m → ArF k (2 * n + 1))
      (Wfs : Fin m → ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), φ = ∑ j, φs j ∧
      ∀ j, IsVectorOfMember τ (φs j) ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (φs j) ∧ Ws j ∈ V ∧ InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ (Wfs j) ∧ WhittakerFactorsOverFinitePlaces g (φs j) (Ws j) (Wfs j)) ∧
    (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → (∀ x, (g.Z _).WhittakerCoefficientAt φ x = 0) → φ = 0) ∧
    (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → peterssonProduct g φ φ = 0 → φ = 0) ∧
    (∀ (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (a : ℂ), IsVectorOfMember τ φ → IsVectorOfMember τ φ' → IsVectorOfMember τ (φ - a • φ'))

def Per2Y : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData → ∃ c : ArF k (2 * n + 1) → ℂ,
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → TrK τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
    InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → globalPeriod d φ = c Wi * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPer g v Wf

def Norm2Y : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ c : ArF k (2 * n + 1) → ArF k (2 * n + 1) → ℂ,
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ φ' Wi Wi' Wf Wf', Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
    TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' →
    peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v Wf Wf'

def Loc9Y : Prop := EventualUnfoldingIdentity → Per2Y → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ (C : ℂ) (I : ArF k (2 * n + 1) → ℂ),
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
    InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf →
    peterssonProduct g (g.θ (S.Φ i 0)) φ = C * conj (PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0) * I Wi *
      ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locInt g v (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi Wf

def ArchimedeanRatioNormalised : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ (V : Submodule ℂ (ArF k (2 * n + 1))) (c : ArF k (2 * n + 1) → ArF k (2 * n + 1) → ℂ)
    (C : ℂ) (I : ArF k (2 * n + 1) → ℂ),
    (∀ i (τ : ArtinGalois.PW.Mem Tw i),
      (∀ Wi ∈ V, ∀ Wf, InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf) ∧
      (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ → ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ)
        (Ws : Fin m → ArF k (2 * n + 1)) (Wfs : Fin m → ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ),
        φ = ∑ j, φs j ∧ ∀ j, IsVectorOfMember τ (φs j) ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (φs j) ∧ Ws j ∈ V ∧ InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ (Wfs j) ∧
          WhittakerFactorsOverFinitePlaces g (φs j) (Ws j) (Wfs j)) ∧
      (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → (∀ x, (g.Z _).WhittakerCoefficientAt φ x = 0) → φ = 0) ∧
      (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → peterssonProduct g φ φ = 0 → φ = 0) ∧
      (∀ (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (a : ℂ), IsVectorOfMember τ φ → IsVectorOfMember τ φ' → IsVectorOfMember τ (φ - a • φ'))) →
    (∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ φ' Wi Wi' Wf Wf', Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
      TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' →
      peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v Wf Wf') →
    (∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
      WhittakerFactorsOverFinitePlaces g φ Wi Wf → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf →
      peterssonProduct g (g.θ (S.Φ i 0)) φ = C * conj (PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0) * I Wi *
        ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locInt g v (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi Wf) →

    (∃ W₀ ∈ V, ∀ Wi ∈ V, c W₀ Wi = I Wi) ∨
      ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
        peterssonProduct g (g.θ (S.Φ i 0)) φ = 0

def KirillovWitnessesNormalised : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∃ Wf, CarriesBesselWhittakerWitnesses g (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi τ (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) Wf ∧
    InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf

def Unr2Y : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ (c : ℂ) (C : ℝ), 0 < C ∧ ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧ 0 < PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π ∧
      PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * (∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi τ v) *
        (((W0 T Tw n gc).Res π : ℝ) : ℂ) = c * ρ * AsC (W0 T Tw n gc) 1 π 0 * (PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ)

def AsReY : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    conj (PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0) = PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0

def RamifiedPlacesNormalised : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (B : ℝ), IsTiedLocalFactorProduct S i B → ∀ τ : ArtinGalois.PW.Mem Tw i,
    wtP (T := T) (gc := gc) g (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs τ = B

def MassFormulaOfPieces : Prop := ResId → ResPos → MassUniq → Proj2Y → RamifiedPlacesNormalised → TiedLocalFactorProductBound → Lift' → EventualUnfoldingIdentity → Per2Y → Norm2Y → TensorY → Loc9Y → ArchimedeanRatioNormalised →
  KirillovWitnessesNormalised → Unr2Y → AsReY → FinVol → HeckeOrth2 → LocalValueUnique →
  AsPos' → FiniteCentralCharacterProperty → CenInf → ConjStd → SatakeBoundAndDual → SysCen → SpanLoc → SchurS → ArtinGalois.PW.MemShape → ArtinGalois.SliceCentralCharacter.SpectralSideExpansion → ArtinGalois.BaseChangeIntermediate.NearPar →
  In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation → ArtinGalois.AutomorphicHeckeAnalysis.L12.MassN4

def XProjY : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThC → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThetaTranslateAdmissible → ArtinGalois.AutomorphicHeckeAnalysis.Sp.SpectralFinitenessCM → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThetaComponentMemFamily → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → Proj2Y
def RamifiedPlacesOfEllipticParameter : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → RamifiedPlacesNormalised
def XPerY : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → Per2Y
def XNormY : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → Norm2Y
def XTensorY : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → FinVol → TensorY
def XLocY : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → FinVol → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → Loc9Y
def ArchimedeanRatioOfHeckeOrthogonal : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → FinVol → HeckeOrth2 → Proj2Y → ArchimedeanRatioNormalised
def NormalisedWitnessesOfWeylFormula : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → KirillovWitnessesNormalised ∧ Unr2Y
def XAsReY : Prop := AsReY
end ArtinGalois.AutomorphicHeckeAnalysis.Mz

namespace ArtinGalois.AutomorphicHeckeAnalysis.Sx
def YSys5 : Prop := LocalOutsideSplitCentral → SphericalTranslateInertOutsideS → LocTestSdP2 → DeepS4 → LocalTestFunctionFinitePlaces → MemberLocalComponents → GFactP → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod →
  ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeLemmaOfInputs.EllPar →
  ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS → ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 →
  ArtinGalois.AsaiFamilyMasses.AsaiContinuation → ArtinGalois.AutomorphicHeckeAnalysis.L12.SysEx5
end ArtinGalois.AutomorphicHeckeAnalysis.Sx
