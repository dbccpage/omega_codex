import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ)
def LoweredFirstRowIntegral {ι : Type} [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (L : List CharacterEntry) (A : ℕ) (f : GL (Fin (n + 1)) 𝕜 → ℂ) : ℂ :=
  FirstRowIntegral μ c (l L) (LoweringIterate w k p L A f)
def Gd (L : List CharacterEntry) (R a : ℝ) : Prop := ∃ (N : ℕ) (C : ℝ), ∀ M, IsNearExponentList n L R M → (M.getD n 0).2.re ≤ -a → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) M, ∀ B, PBk N f B →
  ∀ x, ‖l M (res f x)‖ ≤ C * B * nx x ^ (-DegreeMulRankAddOne 𝕜 n)
def IsJacquetFunctionalExtension {ι : Type} [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (l' : List CharacterEntry → (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  (∀ L, l' L = l' (auxiliaryItem₄ L (0 : Fin (n + 1) → ℂ))) ∧ ∀ L R a, Gd l L R a → ∀ M, IsNearExponentList n L R M → ∀ A : ℕ, (M.getD n 0).2.re + a ≤ (A : ℝ) / dd 𝕜 →
    ∀ f ∈ NormalisedPrincipalSeries M, l' M f = LoweredFirstRowIntegral μ c l w k p M A f
end

def St_ext : Prop := ∀ (E : Type) [AddCommGroup E] [Module ℂ E] (V : Set E) (φ : E → ℂ), (∀ f ∈ V, ∀ f' ∈ V, ∀ a : ℂ, a • f + f' ∈ V ∧ φ (a • f + f') = a * φ f + φ f') →
  ∃ J : E →ₗ[ℂ] ℂ, ∀ f ∈ V, J f = φ f
def LastRowNormIwasawa : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (y : GL (Fin (n + 1)) 𝕜) (t : Fin (n + 1) → 𝕜ˣ) (o : GL (Fin (n + 1)) 𝕜), Uni y → IsUnitaryGL o → nv (y * dg t * o) = ‖(t (Fin.last n)).val‖ ^ 2
def FirstRowIntegralExplicitBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (N : ℕ) (C : ℝ), IsSelfDualMeasure μ →
  (∀ f ∈ NormalisedPrincipalSeries (n := n + 1) M, ∀ B, PBk N f B → ∀ x, ‖l (res f x)‖ ≤ C * B * nx x ^ (-DegreeMulRankAddOne 𝕜 n)) →
  ∀ F ∈ NormalisedPrincipalSeries (n := n + 1) M, ∀ B, PBk N F B → ‖FirstRowIntegral μ c l F‖ ≤ C * B * ∫ x : Fin n → 𝕜, nx x ^ (-DegreeMulRankAddOne 𝕜 n) ∂Measure.pi fun _ => μ
def St_step : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → IsExponentLoweringOperator (c0 c) w k p 𝕜 → Ctk (NormalisedPrincipalSeries M) l → IsWhittakerFunctionalOn c (NormalisedPrincipalSeries M) l →
  HasRestrictionDecay l (NormalisedPrincipalSeries (n := n + 1) M) (DegreeMulRankAddOne 𝕜 n) → HasRestrictionDecay l (NormalisedPrincipalSeries (n := n + 1) (sh1 M n (-tau 𝕜))) (DegreeMulRankAddOne 𝕜 n) →
  ∀ F ∈ NormalisedPrincipalSeries (n := n + 1) M, FirstRowIntegral μ c l (PolynomialDifferentialOperatorSum w k p (kap 𝕜 n (sh1 M n (-tau 𝕜))) F) = FirstRowIntegral μ c l F
def St_stab : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → c ≠ 0 → IsExponentLoweringOperator (c0 c) w k p 𝕜 → IsLam μ c l → ∀ L R a, Gd l L R a → ∀ M, IsNearExponentList n L R M → ∀ A : ℕ,
  (M.getD n 0).2.re + a ≤ (A : ℝ) / dd 𝕜 → ∀ A' ≥ A, ∀ f ∈ NormalisedPrincipalSeries M, LoweredFirstRowIntegral μ c l w k p M A' f = LoweredFirstRowIntegral μ c l w k p M A f
def ExistsExtendedJacquetFamily : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → c ≠ 0 → IsExponentLoweringOperator (c0 c) w k p 𝕜 → IsLam μ c l → ∃ l', IsJacquetFunctionalExtension μ c l w k p l'
def ExtendedFunctionalBounded : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (l' : List CharacterEntry → (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → c ≠ 0 → IsExponentLoweringOperator (c0 c) w k p 𝕜 → IsLam μ c l → IsJacquetFunctionalExtension μ c l w k p l' →
  ∀ (L : List CharacterEntry) (R : ℝ), ∃ (N : ℕ) (C : ℝ), ∀ z : Fin (n + 1) → ℂ, ‖z‖ ≤ R → ∀ f ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L z), ∀ B, PBk N f B → ‖l' (auxiliaryItem₄ L z) f‖ ≤ C * B
def ExtendedFunctionalEntire : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (l' : List CharacterEntry → (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → c ≠ 0 → IsExponentLoweringOperator (c0 c) w k p 𝕜 → IsLam μ c l → IsJacquetFunctionalExtension μ c l w k p l' →
  ∀ L (v : Fin (n + 1) → ℂ) f, Hol f → (∀ s, f s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) → Differentiable ℂ fun s => l' (auxiliaryItem₄ L (s • v)) (f s)
def ExtendedFunctionalWhittakerType : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (l' : List CharacterEntry → (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → c ≠ 0 → IsExponentLoweringOperator (c0 c) w k p 𝕜 → IsLam μ c l → IsJacquetFunctionalExtension μ c l w k p l' → ∀ L, IsWhittakerFunctionalOn c (NormalisedPrincipalSeries L) (l' L)
def ExtendedFunctionalEqJacquetIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (l' : List CharacterEntry → (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → c ≠ 0 → IsExponentLoweringOperator (c0 c) w k p 𝕜 → IsLam μ c l → IsJacquetFunctionalExtension μ c l w k p l' → ∀ L, ∀ f ∈ NormalisedPrincipalSeries L,
  Integrable (fun x => f (wl (n + 1) * nN x) * ek (-(c * sup 0 (nN x)))) (Measure.pi fun _ => μ) → l' L f = UnipotentIntegral₂ μ fun y => f (wl (n + 1) * y) * ek (-(c * sup 0 y))
def ExistsJacquetFamilyRankZero : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜), IsSelfDualMeasure μ → ∃ l, IsLam (n := 0) μ c l

end GeneralLinearForms.JacquetFunctionals
