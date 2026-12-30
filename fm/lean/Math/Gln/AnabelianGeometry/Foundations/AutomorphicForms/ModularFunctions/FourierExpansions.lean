import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FiniteIndex

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

def eF {F : Type} [Field F] [NumberField F] (ν : F) (z : T F → ℂ) : ℂ :=
  cexp (2 * (Real.pi : ℂ) * I * ∑ τ : T F, ((τ ν : ℝ) : ℂ) * z τ)

def IsTotallyPositiveElement {F : Type} [Field F] (ν : F) : Prop := ∀ τ : T F, 0 < τ ν

def ExistsCoefficientFieldDatumAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ) (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv

def ExistsCoefficientFieldDatum : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ExistsCoefficientFieldDatumAt F

def SiegelSetCoveringAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ →
    ∃ (R : Finset (Matrix.SpecialLinearGroup (Fin 2) F)) (c₀ : ℝ), 0 < c₀ ∧ ∀ z ∈ UpperHalfPlaneProduct F, ∃ γ ∈ Δ, ∃ ρ ∈ R, ∀ τ τ' : T F,
      c₀ ≤ (moebiusActionAtEmbeddings (ρ * γ) z τ).im ∧ c₀ * (moebiusActionAtEmbeddings (ρ * γ) z τ).im ≤ (moebiusActionAtEmbeddings (ρ * γ) z τ').im

def ReductionTheoryTotallyReal : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → SiegelSetCoveringAt F

def FourierExpansionCauchyBoundAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ → ∃ N : ℕ, N ≠ 0 ∧
    ∀ (W : T F → ℤ) (h : (T F → ℂ) → ℂ), IsHilbertModular Δ W h → ∃ A : F → ℂ,
      (∀ ν : F, A ν ≠ 0 → (ν = 0 ∨ IsTotallyPositiveElement ν) ∧ ∀ x : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F ((N : F) * ν * (x : F)) = n) ∧
        ((∃ τ τ' : T F, W τ ≠ W τ') → A 0 = 0) ∧
        (∀ z ∈ UpperHalfPlaneProduct F, HasSum (fun ν : F => A ν * eF ν z) (h z)) ∧
        ∀ (ν : F) (y : T F → ℝ) (B : ℝ), (∀ τ, 0 < y τ) →
          (∀ x : T F → ℝ, ‖h (fun τ => ((x τ : ℝ) : ℂ) + I * ((y τ : ℝ) : ℂ))‖ ≤ B) →
          ‖A ν‖ ≤ B * Real.exp (2 * Real.pi * ∑ τ : T F, τ ν * y τ)

def FourierExpansionCauchyBound : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → FourierExpansionCauchyBoundAt F

def TransformationLawOverFieldAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ →
    ∀ (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)), IsQuasimodular₂ Δ W h Φ →
      (∀ γ ∈ Δ, ∀ z w : H F, (w : T F → ℂ) = moebiusActionAtEmbeddings γ z → ∀ y : T F → ℂ,
          ev2 Φ w (fun τ => j γ z τ ^ 2 * y τ) = AutomorphyFactorProduct γ z W * ev2 Φ z (y + yy γ z)) ∧
        ∀ m : T F →₀ ℕ, ((∃ z : H F, Φ.coeff m z ≠ 0) ∧
            ∀ m' : T F →₀ ℕ, m ≤ m' → (∃ z : H F, Φ.coeff m' z ≠ 0) → m' = m) →
          IsHilbertModular Δ (fun τ => W τ - 2 * ((m τ : ℕ) : ℤ)) (Φ.coeff m)

def Q2F : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → TransformationLawOverFieldAt F

def L {F : Type} [Field F] [NumberField F] (N : ℕ) : Set F :=
  {ν | (∀ τ : T F, 0 < τ ν) ∧ ∀ x : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F ((N : F) * ν * (x : F)) = n}

def sl {F : Type} [Field F] [NumberField F] (ρ : Matrix.SpecialLinearGroup (Fin 2) F) (W : T F → ℤ) (h : (T F → ℂ) → ℂ) :
    (T F → ℂ) → ℂ :=
  fun z => (AutomorphyFactorProduct ρ z W)⁻¹ * h (moebiusActionAtEmbeddings ρ z)

def ph {F : Type} [Field F] [NumberField F] (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (z : T F → ℂ) : ℝ :=
  ‖h z‖ * ∏ τ : T F, (z τ).im ^ ((W τ : ℝ) / 2)

def tr {F : Type} [Field F] [NumberField F] (ν : F) : ℝ := ∑ τ : T F, τ ν

def HasFourierExpansion {F : Type} [Field F] [NumberField F] (N : ℕ) (A : F → ℂ) (h : (T F → ℂ) → ℂ) : Prop :=
  N ≠ 0 ∧ (∀ ν, A ν ≠ 0 → ν = 0 ∨ ν ∈ L N) ∧ ∀ z ∈ UpperHalfPlaneProduct F, HasSum (fun ν : F => A ν * eF ν z) (h z)

def BoundedTraceCountAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ N : ℕ, N ≠ 0 →
    (∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → {ν ∈ L (F := F) N | tr ν ≤ t}.Finite ∧
        (({ν ∈ L (F := F) N | tr ν ≤ t}.ncard : ℕ) : ℝ) ≤ C * t ^ Module.finrank ℚ F) ∧
      ∀ c : ℝ, c > 0 → Summable fun ν : L (F := F) N => Real.exp (-c * tr (ν : F))

def DmL : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → BoundedTraceCountAt F

def CoefficientCauchyBoundAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (N : ℕ) (A : F → ℂ) (h : (T F → ℂ) → ℂ), HasFourierExpansion N A h →
    ∀ (ν : F) (y : T F → ℝ) (B : ℝ), (∀ τ, 0 < y τ) →
      (∀ x : T F → ℝ, ‖h (fun τ => ((x τ : ℝ) : ℂ) + I * ((y τ : ℝ) : ℂ))‖ ≤ B) →
      ‖A ν‖ ≤ B * Real.exp (2 * Real.pi * ∑ τ : T F, τ ν * y τ)

def DmU : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → CoefficientCauchyBoundAt F

def SlAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (ρ : Matrix.SpecialLinearGroup (Fin 2) F),
    (∀ z ∈ UpperHalfPlaneProduct F, moebiusActionAtEmbeddings ρ z ∈ UpperHalfPlaneProduct F ∧ ph W (sl ρ W h) z = ph W h (moebiusActionAtEmbeddings ρ z)) ∧
      ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsHilbertModular Δ W h → IsHilbertModular (Γ F 1 ⊓ Δ.map (MulAut.conj ρ⁻¹).toMonoidHom) W (sl ρ W h)

def FourierExpansionAuxiliaryProperty : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → SlAt F

def SiegelSetBoundDecayAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (N : ℕ) (A : F → ℂ) (h : (T F → ℂ) → ℂ) (W : T F → ℤ) (c₀ : ℝ), c₀ > 0 → ∀ ε : ℝ, ε > 0 →
    HasFourierExpansion N A h → A 0 = 0 → ∃ B Y : ℝ, ∀ z : T F → ℂ,
      (∀ τ τ' : T F, c₀ ≤ (z τ).im ∧ c₀ * (z τ).im ≤ (z τ').im) →
        ph W h z ≤ B ∧ ((∃ τ : T F, Y ≤ (z τ).im) → ph W h z ≤ ε)

def DmB : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → SiegelSetBoundDecayAt F

def ModularDimensionBoundAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ → ∃ C : ℝ, ∀ (w : ℕ) (W : T F → ℤ), 1 ≤ w →
    (∀ τ, 0 ≤ W τ ∧ W τ ≤ (w : ℤ)) → ∀ (n : ℕ) (h : Fin n → (T F → ℂ) → ℂ),
      (∀ i, IsHilbertModular Δ W (h i)) → LinearIndependent ℂ (fun i => fun z : H F => h i z) →
        (n : ℝ) ≤ C * (w : ℝ) ^ Module.finrank ℚ F

def DmM : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ModularDimensionBoundAt F

def SiegelSetBoundOfTraceCount : Prop := DmL → DmB

def ModularDimensionBoundOfParts : Prop := F0 → ReductionTheoryTotallyReal → FourierExpansionCauchyBound → DmL → DmU → FourierExpansionAuxiliaryProperty → DmB → DmM

def ReductionFromAuxiliaryLemmas : Prop := F0 → Q1 → Q2 → M0 → DmM → ModularFunctionDimensionBound

end

end PadicSections.G.HilbertQuasimodularForms
