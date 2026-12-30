import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Invariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.WhittakerCoefficientLinearity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem continuous_last (p : ℕ) : Continuous fun x : Fin p → Ad k => lastEntry x := by
  unfold lastEntry
  refine continuous_finset_sum _ fun a _ => ?_
  split_ifs
  · exact continuous_apply a
  · exact continuous_const

theorem continuous_uncurry_column_mul_conj_char (hψ : AdditiveCharacterProperties₂ k) (c : k) (p : ℕ) {F : G k n → ℂ} (hF : Continuous F) :
    Continuous (Function.uncurry fun (g : G k n) (x : Fin p → Ad k) => F (col p x * g) * conj (psi (algebraMap k _ c * lastEntry x))) :=
  (hF.comp (((col_cont p).comp continuous_snd).mul continuous_fst)).mul
    (Complex.continuous_conj.comp (hψ.cont.comp (continuous_const.mul ((continuous_last p).comp continuous_snd))))

theorem step_cont (hψ : AdditiveCharacterProperties₂ k) (ha : AdelicAnalysis.St_avg) (c : k) (p : ℕ) {F : G k n → ℂ} (hF : Continuous F) : Continuous (step c p F) :=
  (ha k (Fin p)).cont (G k n) _ (continuous_uncurry_column_mul_conj_char hψ c p hF)

theorem continuous_fourierCoefficient₂ (hψ : AdditiveCharacterProperties₂ k) (ha : AdelicAnalysis.St_avg) (c : k) {Φ : G k n → ℂ} (hΦ : Continuous Φ) (j : ℕ) : Continuous (coF c Φ j) := by
  induction j with
  | zero => exact hΦ
  | succ j ih => exact step_cont hψ ha c _ ih

theorem step_act (hψ : AdditiveCharacterProperties₂ k) (ha : AdelicAnalysis.St_avg) (c : k) (p : ℕ) (μ : G k n →₀ ℂ) {F : G k n → ℂ} (hF : Continuous F) : step c p (act μ F) = act μ (step c p F) := by
  funext g
  have A := ha k (Fin p)
  have ic : ∀ y, IntegrableOn (fun x : Fin p → Ad k => μ y * (F (col p x * (g * y)) * conj (psi (algebraMap k _ c * lastEntry x)))) (Set.univ.pi fun _ => D0 k) (muP k (Fin p)) := fun y =>
    A.int _ (continuous_const.mul ((hF.comp ((col_cont p).mul continuous_const)).mul (Complex.continuous_conj.comp (hψ.cont.comp (continuous_const.mul (continuous_last p))))))
  have e2 : act μ (step c p F) g = ∑ y ∈ μ.support, ∫ x in Set.univ.pi fun _ => D0 k, μ y * (F (col p x * (g * y)) * conj (psi (algebraMap k _ c * lastEntry x))) ∂muP k (Fin p) :=
    Finset.sum_congr rfl fun y _ => (integral_const_mul (μ y) _).symm
  rw [e2, ← integral_finset_sum _ fun y _ => ic y]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show (∑ y ∈ μ.support, μ y * F (col p x * g * y)) * conj (psi (algebraMap k _ c * lastEntry x)) = ∑ y ∈ μ.support, μ y * (F (col p x * (g * y)) * conj (psi (algebraMap k _ c * lastEntry x)))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc (col p x), mul_assoc]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → EisensteinSums.MirabolicCoefficientProperties → CoefficientTranslationLinearity := by
  intro _ _ ha hψ' _ _ _ _ _ _ _ k _ _ _ n c p μ Φ hΦ
  have hψ := ps_of hψ' k
  have key : ∀ j, coF c (act μ Φ) j = act μ (coF c Φ j) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      show step c _ (coF c (act μ Φ) j) = act μ (step c _ (coF c Φ j))
      rw [ih, step_act hψ ha c _ μ (continuous_fourierCoefficient₂ hψ ha c hΦ j)]
  exact key _

end GeneralLinearForms.Proofs₂.WhittakerCoefficientLinearity
