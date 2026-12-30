import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.EisensteinFactorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.Linearity
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.ColumnMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.BlockCuspidality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionStepUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localAction_eq_sum (v : Pl k) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (F : G k n → ℂ) (h : G k n) : aJ v m F h = ∑ x ∈ m.support, m x * F (h * finitePlaceEmbedding v x) := by
  unfold aJ WhittakerRays.act
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  rfl

variable [AdeleTopologyProperties k]

theorem step_sum (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) {ι : Type} (X : Finset ι) (a : ι → ℂ) (φ : ι → G k n → ℂ) (hφ : ∀ x, Continuous (φ x)) :
    step c p (fun h => ∑ x ∈ X, a x * φ x h) = fun h => ∑ x ∈ X, a x * step c p (φ x) h := by
  funext g
  unfold step avg
  exact GeneralLinearForms.Proofs₂.FourierAdelicProduct.int_sum _ X a (fun x y => φ x (RankinSelbergDefinitions.col p y * g)) _ fun x _ => GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.int_x hp ha c p (φ x) (hφ x) g

theorem continuous_fourierCoefficient (hp : St_psi) (ha : St_avg) (c : k) {F : G k n → ℂ} (hF : Continuous F) (j : ℕ) : Continuous (coF c F j) := by
  induction j with
  | zero => exact hF
  | succ j ih => exact GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.step_cont' hp ha c _ ih

theorem co_sum (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) {ι : Type} (X : Finset ι) (a : ι → ℂ) (φ : ι → G k n → ℂ) (hφ : ∀ x, Continuous (φ x)) :
    co c p (fun h => ∑ x ∈ X, a x * φ x h) = fun h => ∑ x ∈ X, a x * co c p (φ x) h := by
  have key : ∀ j, coF c (fun h => ∑ x ∈ X, a x * φ x h) j = fun h => ∑ x ∈ X, a x * coF c (φ x) j h := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show step c _ (coF c _ j) = _
      rw [ih, step_sum hp ha c _ X a _ fun x => continuous_fourierCoefficient hp ha c (hφ x) j]
      rfl
  exact key _

theorem coY (hm : ReductionTheory.St_mat) (h1 : MirabolicExpansion.St_co1) (c : k) (H H' : G k n → ℂ) (y : G k n) (e : ∀ a, Uni a → H (a * y) = H' (a * y)) : co c 0 H y = co c 0 H' y := by
  have e1 := (h1 k n c).rt 0 H y 1
  have e2 := (h1 k n c).rt 0 H' y 1
  rw [one_mul] at e1 e2
  rw [← e1, ← e2]
  exact GeneralLinearForms.Proofs₂.BlockUnfolding.coU hm c _ _ e

theorem cd1 (h1 : MirabolicExpansion.St_co1) (c : k) {i : ℕ} (F : G k (i + 1) → ℂ) : cd c F = F := by
  funext h
  unfold cd
  rw [(h1 k 1 c).top 0 _ le_rfl, GeneralLinearForms.Proofs₂.SectionParabolicEquivariance.blockDiag_one₃, one_mul]

theorem coefficient_sum_translates (hp : St_psi) (ha : St_avg) (c : k) {i l : ℕ} {ι : Type} (X : Finset ι) (a : ι → ℂ) (t : ι → G k (i + l)) (s : G k (i + l) → ℂ) (hs : Continuous s) (h : G k (i + l)) :
    ca c (fun h => ∑ x ∈ X, a x * s (h * t x)) h = ∑ x ∈ X, a x * ca c s (h * t x) := by
  unfold ca
  have := congrFun (co_sum hp ha c 0 X a (fun x (a' : G k i) => s (bl a' 1 * (h * t x))) (fun x => hs.comp ((GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan.continuous_bl_left 1).mul continuous_const))) 1
  simp only [mul_assoc]
  exact this

theorem eis_sum {i l : ℕ} {ι : Type} (X : Finset ι) (a : ι → ℂ) (t : ι → G k (i + l)) (s : G k (i + l) → ℂ) (hs : ∀ h, Summable fun γ : RationalParabolicCosets k i l => s (rat γ.out * h)) (h : G k (i + l)) :
    eis (fun h => ∑ x ∈ X, a x * s (h * t x)) h = ∑ x ∈ X, a x * eis s (h * t x) := by
  unfold eis
  simp only [mul_assoc]
  rw [Summable.tsum_finsetSum (fun x _ => (hs _).mul_left _)]
  exact Finset.sum_congr rfl fun x _ => tsum_mul_left

end GeneralLinearForms.Proofs₂.InductionStepUnfolding
