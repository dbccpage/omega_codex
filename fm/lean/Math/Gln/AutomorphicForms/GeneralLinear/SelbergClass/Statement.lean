import Gln.AutomorphicForms.GeneralLinear.Background.SelbergClass
import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.LiftsWithoutProducts.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SelbergMembership
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def ig (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun x => (Gammaℝ (s + x))⁻¹).prod
def ClearedFunctionalEquation (d m : ℕ) (G : ℂ → ℂ) : Prop := ∃ (N : ℝ) (μ : Multiset ℂ) (ε : ℂ), 0 < N ∧ μ.card = d ∧ (∀ x ∈ μ, 0 ≤ x.re) ∧ ε ≠ 0 ∧
  ∀ s : ℂ, (N : ℂ) ^ (s / 2) * G s * (-s) ^ m * conj (ig μ (1 - conj s)) = ε * (N : ℂ) ^ ((1 - s) / 2) * conj (G (1 - conj s)) * (s - 1) ^ m * ig μ s
def IsSelbergEulerProduct {k : Type} [Field k] [NumberField k] (d : ℕ) (β : Sys k) (F : ℂ → ℂ) : Prop := (∃ n, ∀ v, (β v).card ≤ n) ∧ (∀ v, ∀ z ∈ β v, ‖z‖ ≤ 1) ∧ IsEuler ∅ (fun v => eulerFactorPolynomial (β v)) F ∧
  (∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → F s ≠ 0) ∧ ∃ (m : ℕ) (G : ℂ → ℂ), ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips G ∧ (∀ s ≠ 1, G s = (s - 1) ^ m * F s) ∧ ClearedFunctionalEquation d m G
def St_loc : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k), Eigen f → ∃ (c : ℤ → ℂ) (P Q : ℂ[X]) (β : Multiset ℂ) (C : ℂ) (j : ℤ),
  LocalZetaFunction.HasScalarZetaCoefficients v μ f c ∧ LocalZetaFunction.Rep v f.n c P Q ∧ P ≠ 0 ∧ β.card ≤ f.n ∧ (∀ z ∈ β, Ray v f z) ∧ C ≠ 0 ∧ ∀ X : ℂ, X ≠ 0 → P.eval X * eulerFactorPolynomial β X = C * X ^ j * Q.eval X * conj (eulerFactorPolynomial β (conj (1 / (q v * X))))
def St_gam : Prop := ∀ (L : Multiset ArchimedeanWhittaker.CharacterEntry) (κ b : ℝ), 0 < κ → (∀ x ∈ L, HasHalfIntegerRealPart x.2) → (∀ s : ℂ, s.re = 1 / 2 → ‖ArchimedeanWhittaker.GaussianGammaProductRight ℝ L s‖ = κ * Real.exp (b * s.im) * ‖ArchimedeanWhittaker.GaussianGammaProductLeft ℝ L s‖) →
  (∀ s : ℂ, 1 ≤ s.re → analyticOrderAt (ArchimedeanWhittaker.GaussianGammaProductLeft ℝ L) s ≤ analyticOrderAt (ArchimedeanWhittaker.GaussianGammaProductRight ℝ L) s) →
  ∃ (μ : Multiset ℂ) (c : ℂ), μ.card = L.card ∧ (∀ x ∈ μ, 0 ≤ x.re) ∧ c ≠ 0 ∧ ∀ s, ArchimedeanWhittaker.GaussianGammaProductRight ℝ L s * ig μ s = c * ArchimedeanWhittaker.GaussianGammaProductLeft ℝ L s * conj (ig μ (1 - conj s))
def St_one : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (a : Sys k), Par f S a → (∀ v z, Ray v f z → ht v z ≤ 0) →
  (∀ τ, ∃ (g : Form k) (l : Multiset ℂ), Same f g ∧ RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l ∧ ∀ z ∈ l, HasHalfIntegerRealPart z) →
  (∃ u : ℝ, u ≠ 0 ∧ f.n = 1 ∧ ∀ v ∉ S, a v = {qs v (u * I)}) ∨ ∃ β F, (∀ v ∉ S, β v = a v) ∧ IsSelbergEulerProduct (Module.finrank ℚ k * f.n) β F
def St_mul : Prop := ∀ (k : Type) [Field k] [NumberField k] (ι : Type) (s : Finset ι) (d : ι → ℕ) (β : ι → Sys k) (F : ι → ℂ → ℂ), (∀ i ∈ s, IsSelbergEulerProduct (d i) (β i) (F i)) →
  IsSelbergEulerProduct (∑ i ∈ s, d i) (fun v => ∑ i ∈ s, β i v) fun z => ∏ i ∈ s, F i z
def FiniteOrderOfFiniteOrderInStrips : Prop := ∀ (d m : ℕ) (F G : ℂ → ℂ) (C : ℝ), ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips G → (∀ s ≠ 1, G s = (s - 1) ^ m * F s) → ClearedFunctionalEquation d m G → (∀ s : ℂ, 5 / 2 ≤ s.re → Real.exp (-C) ≤ ‖F s‖ ∧ ‖F s‖ ≤ Real.exp C) → ∃ ρ, EntireOrd G ρ
def St_cls : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ) (β : Sys k) (F : ℂ → ℂ), IsSelbergEulerProduct d β F → ∃ a, Selberg d a F
def St_prod : Prop := ∀ (k : Type) [Field k] [NumberField k], WPr k → TemperedOfAlmostEverywhereTempered k → ∀ (r : ℕ) (f : Fin r → Form k), (∀ i, (f i).IsTemperedAtAlmostAllPlaces) → ∃ Y : RealIsobaricSum k, Y.rank = ∏ i, (f i).n ∧ Y.Unitary ∧ (∀ j, (Y.f j).IsTemperedAtAlmostAllPlaces) ∧
  ∀ v (a : Fin r → Multiset ℂ), (∀ i, Sat v (f i).φ (a i)) → Y.HasIsobaricSatakeParameters v ((List.ofFn a).foldr ten {1})
def St_all : Prop := ∀ (k K : Type) [Field k] [NumberField k] [IsTotallyReal k] [Field K] [NumberField K] [Algebra k K], WhittakerExponentBound.T1F k → HalfIntegralAtInfinity k → WPr K → TemperedOfAlmostEverywhereTempered K → WeakInduction k K → ProductLFunctionInSelbergClass k K
def St_Sel : Prop := SelbergClassOfLiftsAndProducts

end GeneralLinearForms.SelbergMembership
