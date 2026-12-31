import Mathlib

set_option linter.unusedVariables false

open NumberField Complex

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

abbrev T (F : Type) [Field F] : Type := F →+* ℝ

def UpperHalfPlaneProduct (F : Type) [Field F] : Set (T F → ℂ) := {z | ∀ τ, 0 < (z τ).im}

def j {F : Type} [Field F] (γ : Matrix.SpecialLinearGroup (Fin 2) F) (z : T F → ℂ) (τ : T F) : ℂ :=
  ((τ (γ 1 0) : ℝ) : ℂ) * z τ + ((τ (γ 1 1) : ℝ) : ℂ)

def moebiusActionAtEmbeddings {F : Type} [Field F] (γ : Matrix.SpecialLinearGroup (Fin 2) F) (z : T F → ℂ) : T F → ℂ :=
  fun τ => (((τ (γ 0 0) : ℝ) : ℂ) * z τ + ((τ (γ 0 1) : ℝ) : ℂ)) / j γ z τ

def yy {F : Type} [Field F] (γ : Matrix.SpecialLinearGroup (Fin 2) F) (z : T F → ℂ) : T F → ℂ :=
  fun τ => ((τ (γ 1 0) : ℝ) : ℂ) / j γ z τ

def AutomorphyFactorProduct {F : Type} [Field F] [NumberField F] (γ : Matrix.SpecialLinearGroup (Fin 2) F) (z : T F → ℂ)
    (W : T F → ℤ) : ℂ :=
  ∏ τ : T F, j γ z τ ^ W τ

def Γ (F : Type) [Field F] [NumberField F] (N : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F) :=
  ((Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 F)}))).ker).map
    (Matrix.SpecialLinearGroup.map (algebraMap (𝓞 F) F))

def IsFiniteIndexInModularGroup {F : Type} [Field F] [NumberField F] (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) : Prop :=
  Δ ≤ Γ F 1 ∧ Δ.relIndex (Γ F 1) ≠ 0

def Tr {F : Type} [Field F] [NumberField F] (ν : 𝓞 F) : ℤ := Algebra.trace ℤ (𝓞 F) ν

def IntegerNormOfAlgebraicInteger {F : Type} [Field F] [NumberField F] (ν : 𝓞 F) : ℤ := Algebra.norm ℤ ν

def Pos {F : Type} [Field F] (ν : 𝓞 F) : Prop := ∀ τ : T F, 0 < τ (ν : F)

def ev {F : Type} [Field F] [NumberField F] (A : 𝓞 F → ℂ) (z : T F → ℂ) : ℂ :=
  ∑' ν : 𝓞 F, A ν * cexp (2 * (Real.pi : ℂ) * I * ∑ τ : T F, ((τ (ν : F) : ℝ) : ℂ) * z τ)

def HasPolynomialTraceGrowth {F : Type} [Field F] [NumberField F] (A : 𝓞 F → ℂ) : Prop :=
  (∀ ν, A ν ≠ 0 → Pos ν) ∧ ∃ (C : ℝ) (c : ℕ), ∀ ν, ‖A ν‖ ≤ (C * |((Tr ν : ℤ) : ℝ)|) ^ c

def IsQuasimodular₂ {F : Type} [Field F] [NumberField F] (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)) : Prop :=
  (∀ m, DifferentiableOn ℂ (Φ.coeff m) (UpperHalfPlaneProduct F)) ∧
    ∀ γ ∈ Δ, ∀ z ∈ UpperHalfPlaneProduct F,
      h (moebiusActionAtEmbeddings γ z) = AutomorphyFactorProduct γ z W * MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : T F → ℂ => ℂ) z) (yy γ z) Φ

def BoundedQuasimodularSeries {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ) (N : ℕ)
    (W : T F → ℤ) (A : 𝓞 F → Ω) : Prop :=
  HasPolynomialTraceGrowth (fun ν => (A ν : ℂ)) ∧ (∃ B : ℝ, ∀ ν, abv (A ν) ≤ B) ∧
    ∃ Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ), IsQuasimodular₂ (Γ F N) W (ev (fun ν => (A ν : ℂ))) Φ

def Dat (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ) : Prop :=
  IsTotallyReal F ∧ 2 ≤ Module.finrank ℚ F ∧ NumberField Ω ∧ IsNonarchimedean abv ∧ abv 2 < 1

def emb {F : Type} [Field F] (Ω : Subfield ℂ) (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω)
    (τ : T F) (ν : 𝓞 F) : Ω :=
  ⟨((τ (ν : F) : ℝ) : ℂ), hΩ τ (ν : F)⟩

def cv {F : Type} [Field F] {R : Type} [CommRing R] (A B : 𝓞 F → R) (ν : 𝓞 F) : R :=
  ∑ᶠ (p : 𝓞 F × 𝓞 F) (_ : p.1 + p.2 = ν), A p.1 * B p.2

open scoped Classical in
def FourierExpansionInjectiveAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (N : ℕ) : Prop :=
  (∀ A : 𝓞 F → ℂ, HasPolynomialTraceGrowth A → DifferentiableOn ℂ (ev A) (UpperHalfPlaneProduct F) ∧ ((∀ z ∈ UpperHalfPlaneProduct F, ev A z = 0) → A = 0)) ∧
    ∀ (W W' : T F → ℤ) (A B : 𝓞 F → Ω), BoundedQuasimodularSeries Ω abv N W A → BoundedQuasimodularSeries Ω abv N W' B →
      BoundedQuasimodularSeries Ω abv N (W + W') (cv A B) ∧
        (∀ z ∈ UpperHalfPlaneProduct F, ev (fun ν => ((cv A B ν : Ω) : ℂ)) z = ev (fun ν => (A ν : ℂ)) z * ev (fun ν => (B ν : ℂ)) z) ∧
        ∀ τ : T F, BoundedQuasimodularSeries Ω abv N (W + Pi.single τ 2) (fun ν => emb Ω hΩ τ ν * A ν)

def Q1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ N : ℕ, N ≠ 0 → FourierExpansionInjectiveAt Ω abv hΩ N

def QuasimodularDimensionBoundAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (N : ℕ) : Prop :=
  ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (n : ℕ) (A : Fin n → 𝓞 F → Ω),
    (∀ i, BoundedQuasimodularSeries Ω abv N (fun _ => (w : ℤ)) (A i)) → LinearIndependent Ω A →
      (n : ℝ) ≤ C * (w : ℝ) ^ (2 * Module.finrank ℚ F)

def ModularFunctionDimensionBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ N : ℕ, N ≠ 0 → QuasimodularDimensionBoundAt Ω abv hΩ N

def IntegralSeriesOddCoeffAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (N : ℕ) : Prop :=
  ∃ (M w₀ d₀ c : ℕ), M ≠ 0 ∧ ∀ d j : ℕ, d₀ ≤ d →
    ∃ (n : ℕ) (A : Fin n → 𝓞 F → ℤ) (ν : Fin n ↪ 𝓞 F),
      (d : ℝ) ^ ((2 * Module.finrank ℚ F : ℕ) - 1 / 4 : ℝ) ≤ (n : ℝ) ∧
        ∀ i, BoundedQuasimodularSeries Ω abv M (fun _ => ((w₀ + 2 * d + 2 * j : ℕ) : ℤ)) (fun μ => ((A i μ : ℤ) : Ω)) ∧
          Tr (ν i) ≤ ((c * d ^ 2 : ℕ) : ℤ) ∧ Odd (A i (ν i)) ∧
          ∀ μ : 𝓞 F, (A i μ ≠ 0 → (8 : 𝓞 F) ∣ μ) ∧
            |A i μ| ≤ ((c : ℤ) * ((d : ℤ) + |Tr μ|)) ^ (c * (d + j)) ∧
            (μ ≠ ν i → Tr μ ≤ 2 * Tr (ν i) → Even (A i μ))

def QuasimodularSeriesLemma : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ N : ℕ, N ≠ 0 → IntegralSeriesOddCoeffAt Ω abv hΩ N

def MaximalCoeffSmallTraceAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (N : ℕ) : Prop :=
  ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ A : 𝓞 F → Ω, A ≠ 0 → BoundedQuasimodularSeries Ω abv N (fun _ => (w : ℤ)) A →
    ∃ ν : 𝓞 F, ((Tr ν : ℤ) : ℝ) ≤ C * (w : ℝ) ^ 4 ∧ ∀ μ, abv (A μ) ≤ abv (A ν)

def ST : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ N : ℕ, N ≠ 0 → MaximalCoeffSmallTraceAt Ω abv hΩ N

end

end PadicSections.G.HilbertQuasimodularForms
