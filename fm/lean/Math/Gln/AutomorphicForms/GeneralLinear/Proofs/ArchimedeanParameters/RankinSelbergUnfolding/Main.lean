import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.EulerProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergUnfolding.InfinitePartInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterRankinSelbergUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

theorem zeta_integral_value [AdeleTopologyProperties k] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hnk : UnipotentCompactSetClopen) (hb : AdelicAnalysis.St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hm : St_mat)
    (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (ν : Measure (GL (Fin m) 𝕜)) (S : Finset (Pl k)) (Ω : Set (G k m)) (c₀ : ℝ)
    (hΩ : ∀ z ∈ Ω, glInfiniteComponent z = 1 ∧ ∀ v, NK v z)
    (hInf : ∀ (Ψ : ι → GL (Fin m) 𝕜 → ℂ) (F : G k m → ℂ), Measurable F → IsInvariantUnipotentTrivialColumns 0 F →
      (∀ g, F g ≠ 0 → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (z : G k m), Uni y ∧ z ∈ Ω ∧ g = y * jE x * z) →
      (∀ x, ∀ z ∈ Ω, F (jE x * z) = ∏ i, Ψ i (A.gI i x)) → (∀ i, Measurable (Ψ i) ∧ INi μ ν (Ψ i)) →
      Integrable F (qm k m 0) ∧ ∫ g, F g ∂qm k m 0 = c₀ * ∏ i, UnipotentQuotientIntegral₄ μ ν (Ψ i))
    (H : G k m → ℂ) (C₀ w : ℂ) (Ψ : ι → GL (Fin m) 𝕜 → ℂ)
    (hmeas : Measurable H) (hZ0 : IsInvariantUnipotentTrivialColumns 0 H)
    (hsupp : ∀ g, H g ≠ 0 → (∀ v ∉ S, NK v g) → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (z : G k m), Uni y ∧ z ∈ Ω ∧ g = y * jE x * z)
    (hC₀ : C₀ ≠ 0) (hjE : ∀ x, ∀ z ∈ Ω, H (jE x * z) = C₀ * ∏ i, Ψ i (A.gI i x)) (hΨ : ∀ i, Measurable (Ψ i))
    (hi : ∀ i, INi μ ν fun x => Ψ i x * mp x.val.det w) :
    ∫ g in {g | ∀ v ∉ S, NK v g}, H g * exp (w * lnd g) ∂qm k m 0 = C₀ * (c₀ * ∏ i, UnipotentQuotientIntegral₄ μ ν fun x => Ψ i x * mp x.val.det w) := by
  have hlm : Measurable (lnd : G k m → ℝ) := (GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.continuous_logDet₃ hl).measurable
  have hset : MeasurableSet {g : G k m | ∀ v ∉ S, NK v g} := (hnk k m S).2.measurableSet
  have hFm : Measurable fun g : G k m => H g * exp (w * lnd g) / C₀ :=
    (hmeas.mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hlm).const_mul w))).div_const _
  have h2 := fun q1 q2 q3 => (hInf (fun i x => Ψ i x * mp x.val.det w)
    ({g : G k m | ∀ v ∉ S, NK v g}.indicator fun g => H g * exp (w * lnd g) / C₀) (hFm.indicator hset) q1 q2 q3
    (fun i => ⟨(hΨ i).mul (mp_meas w), hi i⟩)).2
  rw [integral_indicator hset, integral_div] at h2
  rw [← h2 ?_ ?_ ?_, mul_div_cancel₀ _ hC₀]
  · intro y g hy
    have hy' : Uni y := ((hm _ m).z0 y).2.1.2 hy
    have e : (y * g ∈ {g : G k m | ∀ v ∉ S, NK v g}) ↔ g ∈ {g : G k m | ∀ v ∉ S, NK v g} :=
      forall₂_congr fun v _ => NK_unipotent_mul_iff hm v y g hy'
    by_cases hg : g ∈ {g : G k m | ∀ v ∉ S, NK v g}
    · rw [Set.indicator_of_mem (e.2 hg), Set.indicator_of_mem hg, hZ0 y g hy, log_norm_det_unipotent_mul hm hl y g hy']
    · rw [Set.indicator_of_notMem (fun h => hg (e.1 h)), Set.indicator_of_notMem hg]
  · intro g hg
    have hg1 : g ∈ {g : G k m | ∀ v ∉ S, NK v g} := Set.mem_of_indicator_ne_zero hg
    rw [Set.indicator_of_mem hg1] at hg
    have hH : H g ≠ 0 := fun h => hg (by rw [h]; simp)
    exact hsupp g hH hg1
  · intro x z hz
    rw [Set.indicator_of_mem (show jE x * z ∈ {g : G k m | ∀ v ∉ S, NK v g} from fun v _ => NK_jE_mul (hc k m) v x z ((hΩ z hz).2 v)), hjE x z hz,
      GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_mul₄ hl, lnd_eq_zero_of_NK (hb k) (hl k) hm z (hΩ z hz).1 (hΩ z hz).2, add_zero, exp_mul_log_norm_det_arch_embedding (hc k m) A, Finset.prod_mul_distrib]
    field_simp

theorem main : FinitePartSetMeasureFormula → RankinSelbergIntegrals.GaugeBoundedProductIntegral → RankinSelbergIntegrals.EulerProductFromLocalFactors → RankinSelbergIntegrals.UnipotentCompactSetClopen → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → FinitePartSetEulerContinuation := by
  intro hInf hI hE hnk hb hc hl hm k _ _ _ 𝕜 _ _ _ ι _ A μ hμ m ν κ₀ S M M₀ Ω K a b E s₀ P C₀ K' Kb Ψ hm0 hκ hs₀ hν hM hΩ1 hΩ2 hΩ3 hΩ4 hGa hbb hmeas hZ0 hZa
    hsupp hLoc hCont hC₀ hjE hΨ
  obtain ⟨c₀, hc₀, hInf'⟩ := hInf k 𝕜 ι A μ hμ m ν M Ω hν hM hΩ1 hΩ2 hΩ3 hΩ4
  obtain ⟨J, hJd, -, -, hJeq⟩ := hCont
  have hlm : Measurable (lnd : G k m → ℝ) := (GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.continuous_logDet₃ hl).measurable
  set Ip : ℂ → ℂ := fun s => ∫ g in {g | 0 ≤ lnd g}, a g * b g * exp ((s - κ₀) * lnd g) ∂qm k m 0 with hIp
  have hIpd : Differentiable ℂ Ip := fun s => by
    obtain ⟨C, hC⟩ := hI k m κ₀ (‖s‖ + 1) M₀ K Kb hm0 hκ
    exact (hC a b hGa hbb hmeas hZa).2.1.differentiableAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖s‖ < ‖s‖ + 1 by linarith))
  refine ⟨fun s => ((s - s₀) * (J s + Ip s) + P) / (C₀ * c₀), ?_, fun s hs hi hne => ?_⟩
  · exact (((differentiable_id.sub_const s₀).differentiableOn.mul (hJd.add hIpd.differentiableOn)).add_const P).div_const _
  have hss : s - s₀ ≠ 0 := fun h => by
    have : s.re = s₀.re := by rw [sub_eq_zero.1 h]
    linarith
  have hint : Integrable (fun g => a g * b g * exp ((s - κ₀) * lnd g)) (qm k m 0) := by
    obtain ⟨C, hC⟩ := hI k m κ₀ 1 M₀ K Kb hm0 hκ
    exact (hC a b hGa hbb hmeas hZa).1 s hs
  have hZ := zeta_integral_value hnk hb hc hl hm A μ ν S Ω c₀ hΩ1 hInf' (fun g => a g * b g) C₀ (s - κ₀) Ψ hmeas hZ0 hsupp hC₀ hjE hΨ hi
  have hc₀' : (c₀ : ℂ) ≠ 0 := by exact_mod_cast hc₀.ne'
  have hfull : ∫ g, a g * b g * exp ((s - κ₀) * lnd g) ∂qm k m 0 = J s + P / (s - s₀) + Ip s := by
    have hs1 : MeasurableSet {g : G k m | lnd g < 0} := hlm measurableSet_Iio
    have hcp : {g : G k m | lnd g < 0}ᶜ = {g | 0 ≤ lnd g} := by
      ext g; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [← integral_add_compl hs1 hint, hJeq s hs, hcp]
  have := hE k m S 1 κ₀ (fun g => a g * b g) E s hmeas hZ0 hLoc (by simpa only [dg1, one_mul] using hint)
    (by simp only [dg1, one_mul]; rw [hZ]; exact mul_ne_zero hC₀ (mul_ne_zero hc₀' hne))
  simp only [dg1, one_mul] at this
  rw [hZ, hfull] at this
  convert this using 1
  field_simp
  ring

end GeneralLinearForms.Proofs₂.ParameterRankinSelbergUnfolding
