import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

theorem isDomain_mvPowerSeries₂ (σ K : Type) [Field K] : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _

attribute [local instance] isDomain_mvPowerSeries₂

abbrev MeromorphicPowerSeries (F : Type) [Field F] [NumberField F] : Type := MvPowerSeries (T F) (HolomorphicFractionField F)

abbrev SeriesFractionAlgClosure (F : Type) [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Type :=
  AlgebraicClosure (FractionRing (MeromorphicPowerSeries F))

def iS {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : MeromorphicPowerSeries F →+* SeriesFractionAlgClosure F :=
  (algebraMap (FractionRing (MeromorphicPowerSeries F)) (SeriesFractionAlgClosure F)).comp (algebraMap (MeromorphicPowerSeries F) (FractionRing (MeromorphicPowerSeries F)))

def iP {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : P F →+* SeriesFractionAlgClosure F := (iS (F := F)).comp MvPolynomial.coeToMvPowerSeries.ringHom

@[reducible] def seriesFractionAlgClosureAlgebra {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Algebra (P F) (SeriesFractionAlgClosure F) := (iP (F := F)).toAlgebra

attribute [local instance] seriesFractionAlgClosureAlgebra

def IsQuasimodularRatio {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (M : ℕ) (W : T F → ℤ) (v : SeriesFractionAlgClosure F) : Prop :=
  ∃ (W' : T F → ℤ) (h h' : (T F → ℂ) → ℂ) (Φ Φ' : MvPolynomial (T F) ((T F → ℂ) → ℂ)) (Ψ Ψ' : P F),
    IsQuasimodular₂ (Γ F M) (W' + W) h Φ ∧ IsQuasimodular₂ (Γ F M) W' h' Φ' ∧ Lift Φ Ψ ∧ Lift Φ' Ψ' ∧ Ψ' ≠ 0 ∧ v * iP Ψ' = iP Ψ

def K0 {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Subfield (SeriesFractionAlgClosure F) := Subfield.closure {v | ∃ M : ℕ, M ≠ 0 ∧ IsQuasimodularRatio M (fun _ => 0) v}

def IsAlgebraicQuotient {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (U x : SeriesFractionAlgClosure F) : Prop := IsAlgebraic (K0 (F := F)) (x / U)

def BB {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (U x : SeriesFractionAlgClosure F) : Set (Ideal (P F)) :=
  {I | ∃ (β : P F) (x' : SeriesFractionAlgClosure F), Prime β ∧ I = Ideal.span {β} ∧
    Polynomial.aeval x' (minpoly (K0 (F := F)) (x / U)) = 0 ∧ ¬ Gd β (U * x')}

def Up {F : Type} [Field F] (b : GL (Fin 2) F) : Prop := HasTotallyPositiveDet b ∧ (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0

def IsUpperTriangularSeriesAction {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (star : GL (Fin 2) F → P F ≃+* P F) (starS : GL (Fin 2) F → MeromorphicPowerSeries F ≃+* MeromorphicPowerSeries F) : Prop :=
  ∀ b : GL (Fin 2) F, Up b → ∀ (x : MeromorphicPowerSeries F) (n : T F →₀ ℕ) (f : HolomorphicFunctionRing F),
    (∀ z : H F, (f : H F → ℂ) z = ∏ τ : T F,
      (((τ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ) : ℂ) / ((τ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ) : ℂ)) ^ (n τ)) →
    MvPolynomial.C (MvPowerSeries.coeff n (starS b x)) =
      MvPolynomial.C (algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f) * star b (MvPolynomial.C (MvPowerSeries.coeff n x))

def SeriesActionExtensionExistsAt (F : Type) [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Prop :=
  ∀ star : GL (Fin 2) F → P F ≃+* P F, StarSpec star → ∃ starS : GL (Fin 2) F → MeromorphicPowerSeries F ≃+* MeromorphicPowerSeries F, IsUpperTriangularSeriesAction star starS

def SeriesActionExtensionExists : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
    ∀ [IsDomain (HolomorphicFunctionRing F)], SeriesActionExtensionExistsAt F

def WeightZeroRatioFieldAt (F : Type) [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Prop :=
  ∀ star : GL (Fin 2) F → P F ≃+* P F, StarSpec star → ∀ starS : GL (Fin 2) F → MeromorphicPowerSeries F ≃+* MeromorphicPowerSeries F, IsUpperTriangularSeriesAction star starS →
    (∀ v : SeriesFractionAlgClosure F, v ∈ K0 (F := F) ↔ ∃ M : ℕ, M ≠ 0 ∧ IsQuasimodularRatio M (fun _ => 0) v) ∧
      ∀ (M : ℕ) (U : SeriesFractionAlgClosure F) (x : MeromorphicPowerSeries F), M ≠ 0 → U ≠ 0 → IsQuasimodularRatio M (fun _ => 2) U → IsAlgebraicQuotient U (iS x) →
        (MvPowerSeries.constantCoeff x = 0 → x = 0) ∧ ∀ b : GL (Fin 2) F, Up b → IsAlgebraicQuotient U (iS (starS b x))

def Y0 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
    ∀ [IsDomain (HolomorphicFunctionRing F)], WeightZeroRatioFieldAt F

def IsAlgebraicSeriesRatioData {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (a : 𝓞 F → ℤ) (M : ℕ) (U : SeriesFractionAlgClosure F) (G : MeromorphicPowerSeries F) : Prop :=
  M ≠ 0 ∧ U ≠ 0 ∧ IsQuasimodularRatio M (fun _ => 2) U ∧
    (∃ f : HolomorphicFunctionRing F, (∀ z : H F, (f : H F → ℂ) z = ev (fun ν => ((a ν : ℤ) : ℂ)) z) ∧
      MvPowerSeries.constantCoeff G = algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f) ∧
    IsAlgebraicQuotient U (iS G) ∧ ∀ n : ℕ, IsQuasimodularRatio M (fun _ => 0) (((minpoly (K0 (F := F)) (iS G / U)).coeff n : K0 (F := F)) : SeriesFractionAlgClosure F)

def AlgebraicSeriesDataExistAt {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) : Prop :=
  ∀ (N N₁ : ℕ) (a : 𝓞 F → ℤ), 4 ∣ N → N ≠ 0 → N₁ ≠ 0 → HasHeckeRecurrence N a → HasAdicSeriesApproximation Ω abv N₁ a →
    ∃ (M : ℕ) (U : SeriesFractionAlgClosure F) (G : MeromorphicPowerSeries F), IsAlgebraicSeriesRatioData a M U G

def Y1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ [IsDomain (HolomorphicFunctionRing F)], AlgebraicSeriesDataExistAt Ω abv hΩ

def BranchSetFiniteStableAt (F : Type) [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Prop :=
  ∀ star : GL (Fin 2) F → P F ≃+* P F, StarSpec star → ∀ starS : GL (Fin 2) F → MeromorphicPowerSeries F ≃+* MeromorphicPowerSeries F, IsUpperTriangularSeriesAction star starS →
    ∀ (M : ℕ) (U : SeriesFractionAlgClosure F), M ≠ 0 → U ≠ 0 → IsQuasimodularRatio M (fun _ => 2) U →
      (∀ (x x' : SeriesFractionAlgClosure F) (c : ℂ) (fc : HolomorphicFunctionRing F), (∀ z : H F, (fc : H F → ℂ) z = c) → IsAlgebraicQuotient U x → IsAlgebraicQuotient U x' →
          (BB U x).Finite ∧
            BB U (x + iP (MvPolynomial.C (algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) fc)) * x') ⊆ BB U x ∪ BB U x') ∧
        (∀ (x : MeromorphicPowerSeries F) (b : GL (Fin 2) F) (I : Ideal (P F)), IsAlgebraicQuotient U (iS x) → Up b →
          (I.map (star b) ∈ BB U (iS (starS b x)) ↔ I ∈ BB U (iS x))) ∧
        ∀ (a : 𝓞 F → ℤ) (G : MeromorphicPowerSeries F), IsAlgebraicSeriesRatioData a M U G → ∀ γ ∈ Γ F M, ∀ I ∈ BB U (iS G),
          I.map (star (Matrix.SpecialLinearGroup.toGL γ)) ∈ BB U (iS G)

def Y2 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
    ∀ [IsDomain (HolomorphicFunctionRing F)], BranchSetFiniteStableAt F

def TreeDownwardFixedPointAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (X : Type) (act : GL (Fin 2) F → X → X) (B : Set X) (ϖ : 𝓞 F),
    (act 1 = id ∧ (∀ b b' : GL (Fin 2) F, HasTotallyPositiveDet b → HasTotallyPositiveDet b' → act (b * b') = act b' ∘ act b) ∧
      ∀ g : GL (Fin 2) F, (∃ x : F, (g : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) x) → act g = id) →
    Pos ϖ → B.Finite → B.Nonempty →
    (∀ (I : X) (b : GL (Fin 2) F), Up b → I ∈ act b '' B →
      ∃ (k : ℕ) (x : F) (g : GL (Fin 2) F), 1 ≤ k ∧ (g : Matrix (Fin 2) (Fin 2) F) = !![1, x; 0, (ϖ : F) ^ k] ∧
        I ∈ act (g * b) '' B) →
    ∃ I ∈ B, ∃ (k : ℕ) (x : F) (g : GL (Fin 2) F), 1 ≤ k ∧ (g : Matrix (Fin 2) (Fin 2) F) = !![1, x; 0, (ϖ : F) ^ k] ∧ act g I = I

def Y3 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → TreeDownwardFixedPointAt F

def BranchSetEmptyAt {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) : Prop :=
  ∀ (N N₁ : ℕ) (a : 𝓞 F → ℤ), 4 ∣ N → N ≠ 0 → N₁ ≠ 0 → HasHeckeRecurrence N a → HasAdicSeriesApproximation Ω abv N₁ a →
    ∀ (M : ℕ) (U : SeriesFractionAlgClosure F) (G : MeromorphicPowerSeries F), IsAlgebraicSeriesRatioData a M U G → BB U (iS G) = ∅

def Y4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ [IsDomain (HolomorphicFunctionRing F)], BranchSetEmptyAt Ω abv hΩ

def WeightZeroRatioFieldOfParts : Prop := TotallyRealFunctionFieldProperty → Y0

def AlgebraicSeriesDataOfParts : Prop := Q1 → QuasimodularSeriesLemma → ModularFunctionAlgebraicity → TotallyRealFunctionFieldProperty → SeriesActionExtensionExists → Y0 → Y1

def BranchSetFiniteStableOfParts : Prop := U0 → TotallyRealFunctionFieldProperty → Y0 → Y2

def BranchSetEmptyOfParts : Prop := F0 → Q1 → TranslateAssociateIsUnit → TotallyRealFunctionFieldProperty → SeriesActionExtensionExists → Y0 → Y2 → Y3 → Y4

def QuasimodularAlgebraicityOfParts : Prop := F0 → U1 → TotallyRealFunctionFieldProperty → SeriesActionExtensionExists → Y0 → Y1 → Y4 → ModularFunctionAuxiliaryProperty

end

end PadicSections.G.HilbertQuasimodularForms
