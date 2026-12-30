import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.BasicDefinitions

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

abbrev H (F : Type) [Field F] : Type := ↥(UpperHalfPlaneProduct F)

def HolomorphicFunctionRing (F : Type) [Field F] [NumberField F] : Subring (H F → ℂ) where
  carrier := {f | ∃ g : (T F → ℂ) → ℂ, DifferentiableOn ℂ g (UpperHalfPlaneProduct F) ∧ ∀ z : H F, f z = g z}
  mul_mem' := by
    rintro f₁ f₂ ⟨g₁, h₁, e₁⟩ ⟨g₂, h₂, e₂⟩
    exact ⟨fun x => g₁ x * g₂ x, h₁.mul h₂, fun z => by simp [e₁, e₂]⟩
  one_mem' := ⟨fun _ => 1, differentiableOn_const 1, fun _ => rfl⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, h₁, e₁⟩ ⟨g₂, h₂, e₂⟩
    exact ⟨fun x => g₁ x + g₂ x, h₁.add h₂, fun z => by simp [e₁, e₂]⟩
  zero_mem' := ⟨fun _ => 0, differentiableOn_const 0, fun _ => rfl⟩
  neg_mem' := by
    rintro f ⟨g, h, e⟩
    exact ⟨fun x => -g x, h.neg, fun z => by simp [e]⟩

abbrev HolomorphicFractionField (F : Type) [Field F] [NumberField F] : Type := FractionRing (HolomorphicFunctionRing F)

abbrev P (F : Type) [Field F] [NumberField F] : Type := MvPolynomial (T F) (HolomorphicFractionField F)

def Lift {F : Type} [Field F] [NumberField F] (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)) (Ψ : P F) : Prop :=
  ∀ m, ∃ f : HolomorphicFunctionRing F, (∀ z : H F, (f : H F → ℂ) z = Φ.coeff m z) ∧ Ψ.coeff m = algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f

def jM {F : Type} [Field F] (g : Matrix (Fin 2) (Fin 2) F) (z : T F → ℂ) (τ : T F) : ℂ :=
  ((τ (g 1 0) : ℝ) : ℂ) * z τ + ((τ (g 1 1) : ℝ) : ℂ)

def mobiusMatrixAction {F : Type} [Field F] (g : Matrix (Fin 2) (Fin 2) F) (z : T F → ℂ) : T F → ℂ :=
  fun τ => (((τ (g 0 0) : ℝ) : ℂ) * z τ + ((τ (g 0 1) : ℝ) : ℂ)) / jM g z τ

def HasTotallyPositiveDet {F : Type} [Field F] (g : GL (Fin 2) F) : Prop :=
  ∀ τ : T F, 0 < τ (g : Matrix (Fin 2) (Fin 2) F).det

def StarSpec {F : Type} [Field F] [NumberField F] (star : GL (Fin 2) F → P F ≃+* P F) : Prop :=
  (∀ g : GL (Fin 2) F, HasTotallyPositiveDet g →
      (∀ f f' : HolomorphicFunctionRing F, (∀ z w : H F, (w : T F → ℂ) = mobiusMatrixAction (g : Matrix (Fin 2) (Fin 2) F) z →
          (f' : H F → ℂ) z = (f : H F → ℂ) w) →
        star g (MvPolynomial.C (algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f)) =
          MvPolynomial.C (algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f')) ∧
      ∀ (τ : T F) (f f' : HolomorphicFunctionRing F),
        (∀ z : H F, (f : H F → ℂ) z = jM (g : Matrix (Fin 2) (Fin 2) F) z τ ^ 2 /
          ((τ (g : Matrix (Fin 2) (Fin 2) F).det : ℝ) : ℂ)) →
        (∀ z : H F, (f' : H F → ℂ) z = ((τ ((g : Matrix (Fin 2) (Fin 2) F) 1 0) : ℝ) : ℂ) *
          jM (g : Matrix (Fin 2) (Fin 2) F) z τ / ((τ (g : Matrix (Fin 2) (Fin 2) F).det : ℝ) : ℂ)) →
        star g (MvPolynomial.X τ) =
          MvPolynomial.C (algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f) * MvPolynomial.X τ -
            MvPolynomial.C (algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f')) ∧
    (∀ g g' : GL (Fin 2) F, HasTotallyPositiveDet g → HasTotallyPositiveDet g' → star (g * g') = (star g).trans (star g')) ∧
    ∀ g : GL (Fin 2) F, (∃ x : F, (g : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) x) →
      star g = RingEquiv.refl (P F)

def ev2 {F : Type} [Field F] (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)) (z y : T F → ℂ) : ℂ :=
  MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : T F → ℂ => ℂ) z) y Φ

def IsHilbertModular {F : Type} [Field F] [NumberField F] (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (W : T F → ℤ)
    (h : (T F → ℂ) → ℂ) : Prop :=
  IsQuasimodular₂ Δ W h (MvPolynomial.C h)

def HasHeckeRecurrence {F : Type} [Field F] [NumberField F] (N : ℕ) (a : 𝓞 F → ℤ) : Prop :=
  HasPolynomialTraceGrowth (fun ν => ((a ν : ℤ) : ℂ)) ∧ (∀ ν, a ν ≠ 0 → (N : 𝓞 F) ∣ ν - 1) ∧
    ∃ (ϖ : 𝓞 F) (t n : ℤ), Pos ϖ ∧ ¬ IsUnit ϖ ∧ n ≠ 0 ∧
      ∀ ν : 𝓞 F, a (ν * ϖ ^ 2) + n * a ν = t * a (ν * ϖ)

def HasAdicSeriesApproximation {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ) (N : ℕ)
    (a : 𝓞 F → ℤ) : Prop :=
  ∃ (C : ℝ) (c : ℕ), ∀ k : ℕ, ∃ (d : ℕ) (A : 𝓞 F → Ω),
    (d : ℝ) ≤ C * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) ^ c ∧
      BoundedQuasimodularSeries Ω abv N (fun _ => ((2 + 2 * d : ℕ) : ℤ)) A ∧
      ∀ ν : 𝓞 F, (A ν ≠ 0 → (4 : 𝓞 F) ∣ ν - 1) ∧
        abv (((a ν * IntegerNormOfAlgebraicInteger ν ^ d : ℤ) : Ω) - A ν) ≤ abv 2 ^ k

def CongruenceSubgroupPropertyAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ → ∃ N : ℕ, N ≠ 0 ∧ Γ F N ≤ Δ

def N4 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → CongruenceSubgroupPropertyAt F

def FiniteIndexSubgroupBasicsAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ →
    (∃ N : ℕ, N ≠ 0 ∧
        (∀ (x : 𝓞 F) (γ : Matrix.SpecialLinearGroup (Fin 2) F),
          ((γ : Matrix (Fin 2) (Fin 2) F) = !![1, (N : F) * (x : F); 0, 1] → γ ∈ Δ) ∧
          ((γ : Matrix (Fin 2) (Fin 2) F) = !![1, 0; (N : F) * (x : F), 1] → γ ∈ Δ)) ∧
        ∀ (ε : (𝓞 F)ˣ) (γ : Matrix.SpecialLinearGroup (Fin 2) F),
          (γ : Matrix (Fin 2) (Fin 2) F) =
              !![(((ε ^ N : (𝓞 F)ˣ) : 𝓞 F) : F), 0; 0, (((ε⁻¹ ^ N : (𝓞 F)ˣ) : 𝓞 F) : F)] → γ ∈ Δ) ∧
      (∀ ρ : Matrix.SpecialLinearGroup (Fin 2) F, IsFiniteIndexInModularGroup (Γ F 1 ⊓ Δ.map (MulAut.conj ρ).toMonoidHom)) ∧
      ∀ N : ℕ, N ≠ 0 → IsFiniteIndexInModularGroup (Γ F N)

def F0 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → FiniteIndexSubgroupBasicsAt F

def PolynomialTransformationLawAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (N : ℕ) : Prop :=
  ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ →
    ∀ (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)), IsQuasimodular₂ Δ W h Φ →
      (∀ γ ∈ Δ, ∀ z w : H F, (w : T F → ℂ) = moebiusActionAtEmbeddings γ z → ∀ y : T F → ℂ,
          ev2 Φ w (fun τ => j γ z τ ^ 2 * y τ) = AutomorphyFactorProduct γ z W * ev2 Φ z (y + yy γ z)) ∧
        ∀ m : T F →₀ ℕ, ((∃ z : H F, Φ.coeff m z ≠ 0) ∧
            ∀ m' : T F →₀ ℕ, m ≤ m' → (∃ z : H F, Φ.coeff m' z ≠ 0) → m' = m) →
          IsHilbertModular Δ (fun τ => W τ - 2 * ((m τ : ℕ) : ℤ)) (Φ.coeff m)

def Q2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ N : ℕ, N ≠ 0 → PolynomialTransformationLawAt Ω abv hΩ N

def NonpositiveWeightConstantAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (N : ℕ) : Prop :=
  ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ →
    ∀ (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (τ : T F), W τ ≤ 0 → IsHilbertModular Δ W h →
      ∃ c : ℂ, (W ≠ 0 → c = 0) ∧ ∀ z ∈ UpperHalfPlaneProduct F, h z = c

def M0 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ N : ℕ, N ≠ 0 → NonpositiveWeightConstantAt Ω abv hΩ N

def AcAt (F : Type) [Field F] [NumberField F] : Prop :=
  IsDomain (HolomorphicFunctionRing F) ∧ ∃ star : GL (Fin 2) F → P F ≃+* P F, StarSpec star ∧
    ∀ (M : ℕ) (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)),
      M ≠ 0 → IsQuasimodular₂ (Γ F M) W h Φ →
        (∀ γ : Matrix.SpecialLinearGroup (Fin 2) F, γ ∈ Γ F M → ∀ JO : HolomorphicFunctionRing F, (∀ z : H F, (JO : H F → ℂ) z = AutomorphyFactorProduct γ z W) →
            ∀ Ψ : P F, Lift Φ Ψ →
              star (Matrix.SpecialLinearGroup.toGL γ) Ψ = MvPolynomial.C (algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) JO) * Ψ) ∧
          (∀ g : GL (Fin 2) F, HasTotallyPositiveDet g → (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
            ∃ M' : ℕ, M' ≠ 0 ∧ ∃ (h' : (T F → ℂ) → ℂ) (Φ' : MvPolynomial (T F) ((T F → ℂ) → ℂ)),
              (∀ z w : H F, (w : T F → ℂ) = mobiusMatrixAction (g : Matrix (Fin 2) (Fin 2) F) z → h' z = h w) ∧
                (∀ Ψ : P F, Lift Φ Ψ → Lift Φ' (star g Ψ)) ∧ IsQuasimodular₂ (Γ F M') W h' Φ') ∧
          (∀ z : H F, Φ.coeff 0 z = h z) ∧
          ((∀ z : H F, h z = 0) → ∀ (m : T F →₀ ℕ) (z : H F), Φ.coeff m z = 0)

def TotallyRealFunctionFieldProperty : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → AcAt F

def WeightTwoInvariantPolynomialAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) : Prop :=
  ∀ (N N₁ : ℕ) (a : 𝓞 F → ℤ), 4 ∣ N → N ≠ 0 → N₁ ≠ 0 → HasHeckeRecurrence N a → HasAdicSeriesApproximation Ω abv N₁ a →
    ∀ star : GL (Fin 2) F → P F ≃+* P F, StarSpec star →
      ∃ (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (G : P F), IsFiniteIndexInModularGroup Δ ∧
        (∃ f : HolomorphicFunctionRing F, (∀ z : H F, (f : H F → ℂ) z = ev (fun ν => ((a ν : ℤ) : ℂ)) z) ∧
          G.coeff 0 = algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f) ∧
        ∀ γ ∈ Δ, ∀ JO : HolomorphicFunctionRing F, (∀ z : H F, (JO : H F → ℂ) z = AutomorphyFactorProduct γ z (fun _ => 2)) →
          star (Matrix.SpecialLinearGroup.toGL γ) G = MvPolynomial.C (algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) JO) * G

def ModularFunctionAuxiliaryProperty : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → WeightTwoInvariantPolynomialAt Ω abv hΩ

def WeightTwoModularFiniteIndexAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) : Prop :=
  ∀ (N N₁ : ℕ) (a : 𝓞 F → ℤ), 4 ∣ N → N ≠ 0 → N₁ ≠ 0 → HasHeckeRecurrence N a → HasAdicSeriesApproximation Ω abv N₁ a →
    ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ ∧
      IsQuasimodular₂ Δ (fun _ => 2) (ev (fun ν => ((a ν : ℤ) : ℂ))) (MvPolynomial.C (ev (fun ν => ((a ν : ℤ) : ℂ))))

def FiniteIndexModularityCriterion : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → WeightTwoModularFiniteIndexAt Ω abv hΩ

def WeightTwoModularCongruenceAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) : Prop :=
  ∀ (N N₁ : ℕ) (a : 𝓞 F → ℤ), 4 ∣ N → N ≠ 0 → N₁ ≠ 0 → HasHeckeRecurrence N a → HasAdicSeriesApproximation Ω abv N₁ a →
    ∃ M : ℕ, M ≠ 0 ∧
      IsQuasimodular₂ (Γ F M) (fun _ => 2) (ev (fun ν => ((a ν : ℤ) : ℂ))) (MvPolynomial.C (ev (fun ν => ((a ν : ℤ) : ℂ))))

def ModularFunctionMainTheorem : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → WeightTwoModularCongruenceAt Ω abv hΩ

def ModularCongruenceOfFiniteIndex : Prop := N4 → FiniteIndexModularityCriterion → ModularFunctionMainTheorem

def ModularFiniteIndexOfParts : Prop := F0 → Q1 → Q2 → M0 → TotallyRealFunctionFieldProperty → ModularFunctionAuxiliaryProperty → FiniteIndexModularityCriterion

end

end PadicSections.G.HilbertQuasimodularForms
