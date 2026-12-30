import Gln.AutomorphicForms.GeneralLinear.Background.StandardEntire
import Gln.AutomorphicForms.GeneralLinear.PairGroupings.Statement
import Gln.AutomorphicForms.GeneralLinear.WeightedTestVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.UniformDecay.Statement
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EntireFunctionLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.StandardEntire
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.PairGroupings

def FourierCoefficientDecay : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m < n) (X : Dat k k) η (w₀ : AdelicBoundedContinuous k n) M₁ (t' : Fin n → (Ad k)ˣ) (e N : ℕ) (S : Finset (Pl k)) M T,
  0 < m → X.ι = RingHom.id _ → IsChar η → IsCuspidalFunction₂ w₀ → (∀ z g, w₀ (blockScalarDiagonal n z * g) = η z * w₀ g) → IsSmoothVector₃ w₀ → Lev Set.univ M₁ w₀ → IsModulus₂ S M → Mean X.toExt S (M ^ e) T →
  (∀ i, pinf (t' i).val = 1) → ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G k m, ‖co X.c m (RightTranslationOperator₂ (tau m t') (T w₀)) (up h.le g)‖ ≤ C * Real.exp (N * lnd g)
def StandardTestFamilyExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m < n) (X : Dat k k) η (S : Finset (Pl k)) A M₁
  (φ : AdelicBoundedContinuous k n) (t' : Fin n → (Ad k)ˣ) D (ε : ℝ) r M, 0 < m → 0 < ε → X.ι = RingHom.id _ → IsDif D → IsPreparedCuspForm X η S A M₁ φ →
  Fit X D M₁ r S M → Base X.c D S t' → ∃ (ε' : ℝ) (M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (e : ℕ) (a : ℕ → G k m → ℂ) (w : AdelicBoundedContinuous k n), 0 < ε' ∧
    Fam S (t' ∘ Fin.castLE h.le) ε ε' M (M ^ e) M₀ K (co X.c 0 φ (dg t')) a ∧ Whi X h.le η S A (t' ∘ Fin.castLE h.le) t' (a 0) ∧ IsCuspidalFunction₂ w ∧
    (∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G k m, ‖co X.c m w (up h.le g)‖ ≤ C * Real.exp (N * lnd g)) ∧ ∀ p < m, ∀ g : G k m, co X.c p w (up h.le g) = a p g
def HasGLOneIntegralRepresentation {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (S : Finset (Pl k)) (a : Sys k) (κ ε : ℝ) : Prop :=
  ∃ (t : Fin 1 → (Ad k)ˣ) (ε' : ℝ) (M M' M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (W₀ s₀ : ℂ) (A : ℕ → G k 1 → ℂ), 0 < ε' ∧ W₀ ≠ 0 ∧ s₀.re = 1 ∧
    IsModulus₂ S M' ∧ Fam S t ε ε' M M' M₀ K W₀ A ∧ Measurable (A 0) ∧ Loc S t κ (A 0) (fun v => eulerFactorPolynomial (a v)) ∧
    ∀ N : ℕ, ∃ (J : ℂ → ℂ) (P : ℂ), DifferentiableOn ℂ J {s | -(N : ℝ) < s.re} ∧
      ∀ s : ℂ, κ + 1 < s.re → ∫ g in {g | lnd g < 0}, A 0 g * exp ((s - κ) * lnd g) ∂qm k 1 0 = J s + P / (s - s₀)
def St_c1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) S a (ε : ℝ), f.n = 1 → Par f S a → 0 < ε → HasGLOneIntegralRepresentation S a 0 ε
def St_c3 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) S a (ε : ℝ), 1 < f.n → Par f S a → 0 < ε → HasGLOneIntegralRepresentation S a (((f.n : ℝ) - 1) / 2) ε
def StandardContinuationEstimate : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (S : Finset (Pl k)) (a : Sys k) (κ R : ℝ), 0 ≤ κ → 1 < R → (∀ ε, 0 < ε → HasGLOneIntegralRepresentation S a κ ε) →
  ∃ s₀ : ℂ, s₀.re = 1 ∧ UniformDecay.EulerProductContinuesToDisc S (fun v => eulerFactorPolynomial (a v)) s₀ (κ + 1) R
def EntireOfLocalContinuations : Prop := ∀ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} → (∀ R : ℝ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | ‖s‖ < R ∧ s.re < 1} ∧
  ∀ s : ℂ, ‖s‖ < R → 0 < s.re → s.re < 1 → G s = H s) → ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, 0 < s.re → E s = H s
def StandardLFunctionsContinueEntire (Θ : CuspFormTheory) (k : Type) [Field k] [NumberField k] : Prop := ∀ (S : Finset (Pl k)) (a : Sys k), Θ.Cusp S a → ∃ H u m, Differentiable ℂ H ∧ IsZeroFreePairContinuation S a one H u m
def St_ent : Prop := (∀ (k : Type) [Field k] [NumberField k], StandardLFunctionsContinueEntire satakeSystemTheory k) ∧ DirichletMeans.EntStd

end GeneralLinearForms.StandardEntire
