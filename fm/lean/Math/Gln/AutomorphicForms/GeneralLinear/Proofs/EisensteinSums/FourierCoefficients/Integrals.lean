import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.Unfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.Shear

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.FourierCoefficientOneStep (cont_col continuous_lastEntry)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem unipotent_mul_adelic (hm : ReductionTheory.St_mat) {g h : G k m} (a : Uni g) (b : Uni h) : Uni (g * h) :=
  ((hm _ m).z0 _).1.2 (((hm _ m).qs 0).2.1 g h (((hm _ m).z0 g).1.1 a) (((hm _ m).z0 h).1.1 b))

variable {Ω : Type} [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [SigmaFinite μ]

theorem step1 (hψ : AdditiveCharacterProperties₂ k) (ha : St_avg) (hm : St_mat) (c : k) (p : ℕ) (L : G k m → Ω → ℂ) (cL : Continuous fun q : G k m × Ω => L q.1 q.2) (B : ℝ≥0∞) (hB : B < ⊤)
    (bL : ∀ a, Uni a → ∫⁻ X, ‖L a X‖ₑ ∂μ ≤ B) :
    Continuous (fun q : G k m × Ω => step c p (fun a => L a q.2) q.1) ∧ (∀ a, Uni a → ∫⁻ X, ‖step c p (fun a => L a X) a‖ₑ ∂μ ≤ B) ∧
      ∀ a, Uni a → step c p (fun a => ∫ X, L a X ∂μ) a = ∫ X, step c p (fun a => L a X) a ∂μ := by
  haveI := (ha k (Fin p)).prob
  set P : Measure (Fin p → Ad k) := (muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k) with hP
  have cψ : Continuous fun x : Fin p → Ad k => conj (psi (algebraMap k _ c * lastEntry x)) := continuous_conj.comp (hψ.cont.comp (continuous_const.mul (continuous_lastEntry p)))
  have nψ : ∀ x : Fin p → Ad k, ‖conj (psi (algebraMap k _ c * lastEntry x))‖ₑ = 1 := fun x => by
    rw [← ofReal_norm_eq_enorm, RCLike.norm_conj, hψ.nrm]; simp
  have cf : ∀ a : G k m, Continuous fun q : (Fin p → Ad k) × Ω => L (RankinSelbergDefinitions.col p q.1 * a) q.2 * conj (psi (algebraMap k _ c * lastEntry q.1)) := fun a =>
    (cL.comp ((((cont_col p).comp continuous_fst).mul continuous_const).prodMk continuous_snd)).mul (cψ.comp continuous_fst)
  have bd : ∀ a, Uni a → ∫⁻ x, ∫⁻ X, ‖L (RankinSelbergDefinitions.col p x * a) X * conj (psi (algebraMap k _ c * lastEntry x))‖ₑ ∂μ ∂P ≤ B := by
    intro a hu
    calc ∫⁻ x, ∫⁻ X, ‖L (RankinSelbergDefinitions.col p x * a) X * conj (psi (algebraMap k _ c * lastEntry x))‖ₑ ∂μ ∂P ≤ ∫⁻ _, B ∂P := by
          refine lintegral_mono fun x => ?_
          simp only [enorm_mul, nψ, mul_one]
          exact bL _ (unipotent_mul_adelic hm ((hm _ m).col p x x).1.1 hu)
      _ = B := by simp
  refine ⟨?_, fun a hu => ?_, fun a hu => ?_⟩
  · refine (ha k (Fin p)).cont (G k m × Ω) (fun q x => L (RankinSelbergDefinitions.col p x * q.1) q.2 * conj (psi (algebraMap k _ c * lastEntry x))) ?_
    exact (cL.comp ((((cont_col p).comp continuous_snd).mul (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst))).mul (cψ.comp continuous_snd)
  · calc ∫⁻ X, ‖step c p (fun a => L a X) a‖ₑ ∂μ ≤ ∫⁻ X, ∫⁻ x, ‖L (RankinSelbergDefinitions.col p x * a) X * conj (psi (algebraMap k _ c * lastEntry x))‖ₑ ∂P ∂μ :=
          lintegral_mono fun X => enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ x, ∫⁻ X, ‖L (RankinSelbergDefinitions.col p x * a) X * conj (psi (algebraMap k _ c * lastEntry x))‖ₑ ∂μ ∂P :=
          (lintegral_lintegral_swap (f := fun x X => ‖L (RankinSelbergDefinitions.col p x * a) X * conj (psi (algebraMap k _ c * lastEntry x))‖ₑ) (cf a).measurable.enorm.aemeasurable).symm
      _ ≤ B := bd a hu
  · have hi : Integrable (Function.uncurry fun (x : Fin p → Ad k) (X : Ω) => L (RankinSelbergDefinitions.col p x * a) X * conj (psi (algebraMap k _ c * lastEntry x))) (P.prod μ) := by
      refine ⟨(cf a).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have := lintegral_prod (μ := P) (ν := μ) _ (cf a).measurable.enorm.aemeasurable
      exact (this.le.trans (bd a hu)).trans_lt hB
    calc step c p (fun a => ∫ X, L a X ∂μ) a = ∫ x, ∫ X, L (RankinSelbergDefinitions.col p x * a) X * conj (psi (algebraMap k _ c * lastEntry x)) ∂μ ∂P := by
          unfold step avg
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact (integral_mul_const _ _).symm
      _ = ∫ X, ∫ x, L (RankinSelbergDefinitions.col p x * a) X * conj (psi (algebraMap k _ c * lastEntry x)) ∂P ∂μ := integral_integral_swap hi
      _ = ∫ X, step c p (fun a => L a X) a ∂μ := rfl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → WhittakerCoefficientFubini := by
  intro _ _ hp ha hm _ k _ _ _ m c Ω _ _ _ _ μ _ K B cK hB bK
  have hψ := ps_of hp k
  have key : ∀ j, Continuous (fun q : G k m × Ω => coF c (fun a => K a q.2) j q.1) ∧ (∀ a, Uni a → ∫⁻ X, ‖coF c (fun a => K a X) j a‖ₑ ∂μ ≤ B) ∧
      ∀ a, Uni a → coF c (fun a => ∫ X, K a X ∂μ) j a = ∫ X, coF c (fun a => K a X) j a ∂μ := by
    intro j
    induction j with
    | zero => exact ⟨cK, bK, fun a _ => rfl⟩
    | succ j ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      obtain ⟨s0, s1, s2⟩ := step1 μ hψ ha hm c (m - 1 - j) (fun a X => coF c (fun a => K a X) j a) i0 B hB i1
      refine ⟨s0, s1, fun a hu => ?_⟩
      refine Eq.trans ?_ (s2 a hu)
      show step c (m - 1 - j) (coF c (fun a => ∫ X, K a X ∂μ) j) a = _
      unfold step
      congr 1; funext x
      rw [i2 _ (unipotent_mul_adelic hm ((hm _ m).col _ x x).1.1 hu)]
  have u1 : Uni (1 : G k m) := ((hm _ m).z0 1).1.2 ((hm _ m).qs 0).1
  obtain ⟨i0, i1, i2⟩ := key (m - 1 - 0)
  exact ⟨i2 1 u1, i0.comp (continuous_const.prodMk continuous_id), i1 1 u1⟩

end GeneralLinearForms.Proofs₂.FourierCoefficientIntegrals
