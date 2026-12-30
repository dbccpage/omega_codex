import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BorelEquivariantFunctionals

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanWhittakerIntegrals
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsSimpleRootFunctional [MeasurableSpace 𝕜] (μ : Measure 𝕜) (p q : Fin n) (ρ : ℝ → ℝ) (χ : CharacterEntry) (ℓ : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ f, Sm f → ℓ f = Ell μ p q ρ χ f
def parameterCoordinateLine (L : List CharacterEntry) (p : Fin n) (s : ℂ) : List CharacterEntry := auxiliaryItem₄ L (s • (Pi.single p 1 : Fin n → ℂ))

def St_ell : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ) (χ : CharacterEntry), IsSelfDualMeasure μ → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → ∃ ℓ, IsSimpleRootFunctional μ p q ρ χ ℓ
def SimpleRootFunctionalBounded : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ), IsSelfDualMeasure μ → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → ∀ (L : List CharacterEntry) (R : ℝ), ∃ (N : ℕ) (C : ℝ), ∀ M, IsNearExponentList n L R M → ∀ χ : CharacterEntry, |(χ.1 : ℝ)| ≤ R → ‖χ.2‖ ≤ R →
  ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B, PBk N f B → ‖Ell μ p q ρ χ f‖ ≤ C * B
def SimpleRootFunctionalEntire : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ), IsSelfDualMeasure μ → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → ∀ (L : List CharacterEntry) (v : Fin n → ℂ) (h : ℂ → GL (Fin n) 𝕜 → ℂ), HS h → (∀ s, h s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) →
  ∀ (i : ℤ) (z a : ℂ), Differentiable ℂ fun s => Ell μ p q ρ (i, z + s * a) (h s)
def SimpleRootIntertwiningIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ), IsSelfDualMeasure μ → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → ∀ L : List CharacterEntry, 0 < (L.getD p 0 - L.getD q 0).2.re → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L,
  Integrable (fun y => f (transpositionMatrix₂ p q * ex (single p q y))) μ ∧
    Ell μ p q ρ (L.getD p 0 - L.getD q 0) f = iL 𝕜 (L.getD p 0 - L.getD q 0) * ch (L.getD p 0) (-1 : 𝕜ˣ) * ∫ y, f (transpositionMatrix₂ p q * ex (single p q y)) ∂μ
def IntertwiningIntegralBorelLaw : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n), IsSelfDualMeasure μ → p.val + 1 = q.val → ∀ L : List CharacterEntry, 0 < (L.getD p 0 - L.getD q 0).2.re → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y →
  ∫ u, f (transpositionMatrix₂ p q * ex (single p q u) * (y * dg t)) ∂μ = (∏ i : Fin n, ch ((swL n p q L).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * ∫ u, f (transpositionMatrix₂ p q * ex (single p q u)) ∂μ
def SimpleRootFunctionalBorelLaw : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ), IsSelfDualMeasure μ → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → ∀ (L : List CharacterEntry) ℓ, IsSimpleRootFunctional μ p q ρ (L.getD p 0 - L.getD q 0) ℓ → IsBorelEquivariantFunctional (swL n p q L) (NormalisedPrincipalSeries L) ℓ
def IntertwiningMapHolomorphic : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ), IsSelfDualMeasure μ → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → ∀ (L : List CharacterEntry) (h : ℂ → GL (Fin n) 𝕜 → ℂ) (ℓ : ℂ → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), HS h → (∀ s, h s ∈ NormalisedPrincipalSeries (parameterCoordinateLine L p s)) →
  (∀ s, IsSimpleRootFunctional μ p q ρ ((parameterCoordinateLine L p s).getD p 0 - (parameterCoordinateLine L p s).getD q 0) (ℓ s)) → HS fun s => functionalRightTranslate (ℓ s) (h s)
def SimpleRootBruhatDecomposition : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (p q : Fin n) (y : 𝕜ˣ), p.val + 1 = q.val → ∃ (y₁ : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y₁ ∧ (∀ i, i ≠ p → i ≠ q → t i = 1) ∧ (t p = -y⁻¹ ∨ t p = y⁻¹) ∧ t p * t q = -1 ∧
  transpositionMatrix₂ p q * ex (single p q y.val) * wl n = y₁ * dg t * wl n * ex (single (Fin.rev q) (Fin.rev p) (y⁻¹).val)
def St_cst : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ), IsSelfDualMeasure μ → c ≠ 0 → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → IsLam (n := n) μ c (lam μ c) → ∀ L₀ : List CharacterEntry, ∃ (e : 𝕜ˣ) (ε : ℂ), ε ≠ 0 ∧ ∀ (L : List CharacterEntry) ℓ (a : ℂ), (∀ j, (L.getD j 0).1 = (L₀.getD j 0).1) → 0 < (L.getD p 0 - L.getD q 0).2.re →
  (L.getD p 0 - L.getD q 0).2.re < 1 / dd 𝕜 → IsSimpleRootFunctional μ p q ρ (L.getD p 0 - L.getD q 0) ℓ → (∀ f ∈ NormalisedPrincipalSeries L, lam μ c (swL n p q L) (functionalRightTranslate ℓ f) = a * lam μ c L f) →
    a = ε * ch (-(L.getD p 0 - L.getD q 0).1, 1 - (L.getD p 0 - L.getD q 0).2) e * iR 𝕜 (L.getD p 0 - L.getD q 0)
def SimpleRootIntertwiningConstant : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ), IsSelfDualMeasure μ → c ≠ 0 → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → ∀ (L : List CharacterEntry) ℓ (a : ℂ), IsSimpleRootFunctional μ p q ρ (L.getD p 0 - L.getD q 0) ℓ → (∀ f ∈ NormalisedPrincipalSeries L, lam μ c (swL n p q L) (functionalRightTranslate ℓ f) = a * lam μ c L f) →
  iR 𝕜 (L.getD p 0 - L.getD q 0) ≠ 0 → a ≠ 0
def ExistsSimpleRootTestFunction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∃ ρ, IsNormalizedRadialCutoff μ ρ

end GeneralLinearForms.JacquetFunctionals
