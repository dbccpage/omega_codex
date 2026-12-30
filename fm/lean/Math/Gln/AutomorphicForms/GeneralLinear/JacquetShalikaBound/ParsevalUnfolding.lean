import Gln.AutomorphicForms.GeneralLinear.Group01.Part01
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies
import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.JacquetShalikaBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals
section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}
def wt (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (x : Fin n → Ad k) : ℝ≥0∞ := if cut M x then ENNReal.ofReal (F (pinf ∘ x)) else 0
def UnfoldedWhittakerSquareIntegral (φ : G k n → ℂ) (τ : G k n) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (E : Set (G k n)) (σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ g in E, ‖co 1 0 φ (τ * g)‖ₑ ^ 2 * wt M F (lastRow₄ g) * ENNReal.ofReal (Real.exp (σ * lnd g)) ∂qm k n 0
structure IsBumpVanishingAtZero (F : (Fin n → EE k) → ℝ) : Prop where
  sm : ContDiff ℝ ∞ F
  cpt : HasCompactSupport F
  zero : F 0 = 0
  nn : ∀ x, 0 ≤ F x
end

def AdelicParsevalIdentity : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] (F : (ι → Ad k) → ℂ), Continuous F → Per F →
  HasSum (fun ξ : ι → k => ‖cf F ξ‖ ^ 2) (∫ x in Set.univ.pi fun _ => D0 k, ‖F x‖ ^ 2 ∂muP k ι)
def ColumnAveragingUnderIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n p : ℕ) (f : G k n → ℝ≥0∞), p < n → Measurable f → IsInvariantRationalUnipotentFromRow p f → IsInvariantUnipotentTrivialColumns (p + 1) f →
  ∫⁻ g, f g ∂qm k n p = ∫⁻ g, ∫⁻ x in Set.univ.pi fun _ => D0 k, f (col p x * g) ∂muP k (Fin p) ∂qm k n p
def CuspidalWhittakerSquareUnfolding : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (φ : AdelicBoundedContinuous k n) (w : (Fin n → Ad k) → ℝ≥0∞) (ρ : ℝ → ℝ≥0∞), 0 < n → IsCuspidalFunction₂ φ → Measurable w → Measurable ρ →
  ∫⁻ g, ‖co 1 0 φ g‖ₑ ^ 2 * w (lastRow₄ g) * ρ (lnd g) ∂qm k n 0 =
    ∫⁻ g, ‖φ g‖ₑ ^ 2 * (∑' ξ : NonzeroVector k n, w (ra ξ.1 ᵥ* g.val)) * ρ (lnd g) ∂qm k n n
def ThetaSumIntegralSmallDeterminant : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (v : (Fin m → EE k) → V), 0 < m → ContDiff ℝ ∞ v → HasCompactSupport v → v 0 = 0 → ∃ C c : ℝ, 0 < c ∧ ∀ M (L : V →L[ℂ] AdelicBoundedContinuous k m) (u : ℝ),
  IsModulus₂ Set.univ M → (∀ x, IsInvariantRationalUnipotentFromRow m (L (v x)) ∧ ∀ y g, L (v x) (blockScalarDiagonal m (zr k y) * g) = exp (-(m * u * y) * I) * L (v x) g) →
  ∃ J : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → ‖J s‖ ≤ C * ‖L‖ * Real.exp (-C * ln M) * (1 + 1 / s.re)) ∧ ∀ s : ℂ, 1 < s.re →
    IntegrableOn (fun g => (∑' ξ : NonzeroVector k m, if cut M (ra ξ.1 ᵥ* g.val) then L (v (pinf ∘ (ra ξ.1 ᵥ* g.val))) g else 0) * exp (s * lnd g))
      {g | lnd g < 0} (qm k m m) ∧
    ∫ g in {g | lnd g < 0}, (∑' ξ : NonzeroVector k m, if cut M (ra ξ.1 ᵥ* g.val) then L (v (pinf ∘ (ra ξ.1 ᵥ* g.val))) g else 0) * exp (s * lnd g)
      ∂qm k m m = J s + c * Real.exp (m * ln M) * per u (L (∫ x, v x)) / (s - (1 + u * I))
def St_smoothV : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) η (S : Set (Pl k)) (a : Sys k) (φ : AdelicBoundedContinuous k n) g, In η S a φ → co c 0 φ g ≠ 0 →
  ∃ (M : (Ad k)ˣ) (φ' : AdelicBoundedContinuous k n), IsModulus₂ S M ∧ In η S a φ' ∧ Lev Set.univ M φ' ∧ IsSmoothVector₃ φ' ∧ co c 0 φ' g ≠ 0
def UnramifiedSmoothVectorExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (v : Pl k) (a : Multiset ℂ) (D : (Ad k)ˣ), Sat v f.φ a → IsDif D →
  ∃ (η : (Ad k)ˣ →* ℂ) (t : Fin f.n → (Ad k)ˣ) (M₁ : (Ad k)ˣ) (φ : AdelicBoundedContinuous k f.n), IsChar η ∧ In η {v}ᶜ (fun _ => a) φ ∧ IsSmoothVector₃ φ ∧ IsModulus₂ {v}ᶜ M₁ ∧
    Lev Set.univ M₁ φ ∧ Base 1 D {v}ᶜ t ∧ (∀ i, i.val + 1 = f.n → t i = 1) ∧ co 1 0 φ (dg t) ≠ 0 ∧ a.prod ≠ 0

end GeneralLinearForms.JacquetShalikaBound
