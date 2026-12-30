import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Fz
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places

def Hyp : Prop := ArtinGalois.AsaiFamilyMasses.Ana ∧ ∀ R r : ℕ, r ≤ R → ArtinGalois.AsaiFamilyMasses.P8 R r

def Dom {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (m : ∀ i, ArtinGalois.PW.Mem Tw i → ℝ) : ArtinGalois.PW.WeightMassData T Tw :=
  ⟨fun i π s => ArtinGalois.AsaiFamilyMasses.om T Tw n gc i π s, m⟩

def Unb {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) : Prop := ∀ e₀, ∃ i : ArtinGalois.PW.Fam Tw, e₀ ≤ i.1
def PartsDef37 {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) : Prop := ∀ T₁ : ℝ, ∃ i : ArtinGalois.PW.Fam Tw, T₁ ≤ Tw.T i.1

section fields
variable {B : Base} (W : TowerWithFamilies B) (c : Consts)
def OmF : Prop :=
  (∀ i π, B.rank π ≤ c.R → AnalyticOnNhd ℂ (W.ω i π) {s | 0 < s.re ∧ s.re ≤ 2 * c.y}) ∧
  (W.EventuallyUpToEpsilonPower fun i K => ∀ π, B.rank π ≤ c.R → B.cond π ≤ 3 * W.H c i → ∀ s : ℂ, 0 < s.re → s.re ≤ 2 * c.y →
    |s.im| ≤ 3 * W.H c i →
    ‖W.ω i π s‖ ≤ K * W.T i ^ (c.C * s.re) * W.X i ^ (-(B.rank π : ℝ) * s.re) / (W.Res π * s.re ^ 2)) ∧
  (∀ i π s, B.rank π ≤ c.R → 0 < s.re → s.re ≤ 2 * c.y → W.ω i (B.star π) (conj s) = conj (W.ω i π s))
def GamF : Prop :=
  (∃ K ≥ (1 : ℝ), ∀ i π s (m : ℕ+), B.rank π ≤ c.R → W.Γ i π s m ∈ W.Bern i (K * (m : ℕ))) ∧
  (∀ i π m o, B.rank π ≤ c.R → Differentiable ℂ fun s => W.Γ i π s m o) ∧
  (∃ K, ∀ i π s, B.rank π ≤ c.R → ∀ x : ℝ, -c.ϑ / 2 ≤ x - |s.re| → ∃ g : ℕ+ → ℝ,
    (∀ m o, ‖W.Γ i π s m o‖ * ((m : ℕ) : ℝ) ^ (-x) ≤ g m) ∧ Summable g ∧ ∑' m, g m ≤ K) ∧
  (∀ i π s m o, B.rank π ≤ c.R → W.Γ i (B.star π) (conj s) m o = conj (W.Γ i π s m o))
def PartsDef11 : Prop :=
  W.EventuallyWithUniformConstant fun i K => ∀ f ∈ W.Len i (W.X i ^ c.A), ∀ σ, W.ι i ≤ σ → σ ≤ c.y →
    ‖W.E i f - W.nu c i σ (fun cf => W.mean i (fun z => f z * W.Γs i 0 cf z.1) (W.J cf))‖ ≤
      K * W.X i ^ (-(c.A : ℝ)) * W.nrm i 2 f
end fields

def PGam : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
  (D : ArtinGalois.PW.WeightMassData T Tw) (c : Consts), GamF (ArtinGalois.PW.worldOfWeightMass T Tw n gc D) c

def PW : Prop := Hyp → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ A : ℕ, 1 ≤ A → ∀ C₁ : ℝ, 1 ≤ C₁ →
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n + 1 → ∀ (Tw : Tower2 k) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (m : ∀ i, ArtinGalois.PW.Mem Tw i → ℝ), Tw.N = 2 * n + 1 → OmF (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)) ⟨A, C₁, C⟩

def PMass : Prop := Hyp → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ (gc₀ : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (n : ℕ) (O M₀ : ℝ),
  1 ≤ n → 2 * |O| + 2 ≤ M₀ → ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ G : ArtinGalois.AsaiFamilyMasses.GeometricSideData Tw n,
  ArtinGalois.AsaiFamilyMasses.Split T gc₀ G O M₀ → ArtinGalois.AsaiFamilyMasses.Mass T gc₀ G →
  ∃ m : ∀ i, ArtinGalois.PW.Mem Tw i → ℝ, (∀ i τ, 0 ≤ m i τ) ∧
    (∀ ε > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ i (t : ArtinGalois.PW.Mem Tw i),
      c * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ) - ε) ≤ m i t) ∧
    (Unb Tw → ∀ gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants, ArtinGalois.AsaiFamilyMasses.Mass T gc (⟨fun i τ => (m i τ : ℂ), fun _ _ _ => 0⟩ : ArtinGalois.AsaiFamilyMasses.GeometricSideData Tw n)) ∧
    (PartsDef37 Tw → ∀ i τ, G.m i τ = (m i τ : ℂ))

def PartsDef23 : Prop := Hyp → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ gc₀ : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants, ∀ A : ℕ, 1 ≤ A →
  ∀ η > (0 : ℝ), ∀ Cg : ℝ, ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ O : ℝ, ∃ M₂ : ℝ, ∀ M₀ ≥ M₂, ∃ g₀ : ℕ,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → Unb Tw → PartsDef37 Tw → ∀ G : ArtinGalois.AsaiFamilyMasses.GeometricSideData Tw n,
  ArtinGalois.AsaiFamilyMasses.Split T gc₀ G O M₀ →
  (∀ M, M₀ < M → M < 2 * M₀ → ∃ Ω : ArtinGalois.AsaiFamilyMasses.ConfigurationMeasure k, ∀ r ∈ Finset.Icc 1 (2 * A + 1),
    ArtinGalois.AsaiFamilyMasses.EpsilonIntegralIdentity T gc₀ G (2 * A + 1) r η Cg O M Ω) →
  ∀ m : ∀ i, ArtinGalois.PW.Mem Tw i → ℝ, (∀ i τ, G.m i τ = (m i τ : ℂ)) →
  ∀ (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (C : ℝ), PartsDef11 (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)) ⟨A, C₁, C⟩


def PCut : Prop := Hyp → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ gc₀ : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants, ∀ A : ℕ, 1 ≤ A →
  ∀ η > (0 : ℝ), ∀ Cg : ℝ, ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ O : ℝ, ∃ M₂ : ℝ, ∀ M₀ ≥ M₂, ∃ g₀ : ℕ,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → Unb Tw → ∀ G : ArtinGalois.AsaiFamilyMasses.GeometricSideData Tw n,
  ArtinGalois.AsaiFamilyMasses.Split T gc₀ G O M₀ →
  (∀ M, M₀ < M → M < 2 * M₀ → ∃ Ω : ArtinGalois.AsaiFamilyMasses.ConfigurationMeasure k, ∀ r ∈ Finset.Icc 1 (2 * A + 1),
    ArtinGalois.AsaiFamilyMasses.EpsilonIntegralIdentity T gc₀ G (2 * A + 1) r η Cg O M Ω) →
  ∀ (m : ∀ i, ArtinGalois.PW.Mem Tw i → ℝ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (C : ℝ),
  (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).EventuallyWithUniformConstant fun i K₁ =>
    ∀ f ∈ (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).LenK i ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A),
    ‖(∫ g, f g ∂(ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).μK) + ∑ r ∈ Finset.Icc 1 (2 * A + 1), G.E i r f -
      (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i (⟨A, C₁, C⟩ : Consts).y
        (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).placewiseMean i f ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf))‖ ≤
      K₁ * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ)) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 f

def PShift : Prop := Hyp → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ A : ℕ, 1 ≤ A → ∀ C₁ : ℝ, 1 ≤ C₁ →
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (m : ∀ i, ArtinGalois.PW.Mem Tw i → ℝ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (C : ℝ),
  (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).EventuallyWithUniformConstant fun i K₁ =>
    ∀ f ∈ (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).LenK i ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A),
    ∀ σ, (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).ι i ≤ σ → σ ≤ (⟨A, C₁, C⟩ : Consts).y →
    ‖(ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i σ
        (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).placewiseMean i f ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf)) -
      (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i (⟨A, C₁, C⟩ : Consts).y
        (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).placewiseMean i f ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf))‖ ≤
      K₁ * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ)) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 f

def PBdd : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
  (D : ArtinGalois.PW.WeightMassData T Tw) (c : Consts), ¬ PartsDef37 Tw → PartsDef11 (ArtinGalois.PW.worldOfWeightMass T Tw n gc D) c

def PTU : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k), PartsDef37 Tw → Unb Tw

def PartsDef40 : Prop := PCut

def PartsDef41 : Prop := PShift
def J : Prop := PShift → PCut → ArtinGalois.BaseChangeLemmaOfInputs.NFin5Z
end ArtinGalois.AutomorphicHeckeAnalysis.Fz
