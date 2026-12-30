import Gln.AutomorphicForms.GeneralLinear.Proofs.TraceMeans.HigherPrimePowers

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TraceMeansOrthogonality
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.TraceMeans

theorem tendsto_sub_one_mul_nl (H : ℂ → ℂ) (u : ℝ) (m : ℕ) (hm : m ≤ 1) (hd : DifferentiableOn ℂ H {s | 0 < s.re}) (h1 : H 1 ≠ 0) :
    Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * nl H u m σ) (𝓝[>] 1) (𝓝 (if m = 1 ∧ u = 0 then 1 else 0)) := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have han : AnalyticAt ℂ H 1 := hd.analyticAt (hopen.mem_nhds (by simp))
  have hc : ContinuousAt (fun s => deriv H s / H s) 1 := han.deriv.continuousAt.div han.continuousAt h1
  have hof : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 0) :=
    ((by fun_prop : Continuous fun σ : ℝ => ((σ - 1 : ℝ) : ℂ)).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * logDeriv H σ) (𝓝[>] 1) (𝓝 0) := by
    have := hz.mul (hc.tendsto.comp hof)
    rw [zero_mul] at this
    exact this
  have hP : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * ((m : ℂ) / (σ - 1 - u * I))) (𝓝[>] 1)
      (𝓝 (if m = 1 ∧ u = 0 then 1 else 0)) := by
    interval_cases m
    · simp
    · by_cases hu : u = 0
      · subst hu
        simp only [and_self, if_true]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        have hne : (σ : ℂ) - 1 ≠ 0 := by
          have h : (σ - 1 : ℝ) ≠ 0 := by have : (1 : ℝ) < σ := hσ; linarith
          exact_mod_cast h
        push_cast
        simp [div_self hne, mul_inv_cancel₀ hne]
      · simp only [hu, and_false, if_false]
        have hne : (1 : ℂ) - 1 - u * I ≠ 0 := by simp [hu]
        have := hz.mul (Tendsto.div (tendsto_const_nhds (x := ((1 : ℕ) : ℂ))) ((hof.sub_const 1).sub_const (u * I)) hne)
        rw [zero_mul] at this
        exact this
  have := hP.sub hL
  rw [sub_zero] at this
  refine this.congr fun σ => ?_
  simp only [nl]; ring

theorem ps_le (s : Multiset ℂ) (e : ℕ) (h : ∀ z ∈ s, ‖z‖ = 1) : ‖(s.map (· ^ e)).sum‖ ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 : ‖z ^ e‖ = 1 := by rw [norm_pow, h z (Multiset.mem_cons_self z s), one_pow]
    have h2 := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have h3 := norm_add_le (z ^ e) (s.map (· ^ e)).sum
    push_cast
    linarith

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q2 → RankinSelbergIntegrals.St_ok0 → PairGroupings.MultisetTensorRulesAllFields → PairGroupings.CuspidalPairFactorData → PairGroupings.St_ser → St_mean := by
  intro hq1 hq2 hok _ hpf hser k _ _ S
  refine ⟨fun σ hσ => log_sum q (hq1 k).1 (hq2 k) σ hσ, fun a b ha hb hn => ?_⟩
  have api := hok.api k
  have hcb := api.cj S b hb
  obtain ⟨H, u, m, hPF⟩ := hpf satakeSystemTheory hok k S a (cj b) ha hcb
  obtain ⟨hS, -⟩ := hser satakeSystemTheory hok k S a (cj b) H u m ha hcb hPF
  obtain ⟨n, -, hn1⟩ := api.card S a ha
  obtain ⟨n', -, hn2⟩ := api.card S b hb
  obtain ⟨M, hM, hM0, hMb⟩ := tail q (hq1 k).1 (hq2 k) ((n : ℝ) * n') (by positivity)
  have hq0 : ∀ v : Pl k, 0 < q v := fun v => by have := (hq1 k).1 v; linarith
  have key := split M hM hM0 (fun σ p => cf S a (cj b) p * (Qp p : ℂ) ^ (-(σ : ℂ))) (fun σ => nl H u m σ) _
    (fun σ hσ => hS σ (by simpa using hσ)) (fun σ hσ v j hj => ?_) (tendsto_sub_one_mul_nl H u m hPF.1.1 hPF.1.2.1 (hPF.2.2 1 (by simp)))
  · have hiff : (m = 1 ∧ u = 0) ↔ EqOff S a b := by
      constructor
      · rintro ⟨hm, hu⟩ v hv
        have := hPF.2.1.1 hm v hv
        subst hu
        simp only [qs, cj] at this
        simp only [ofReal_zero, zero_mul, neg_zero, cpow_zero, mul_one, Multiset.map_id'] at this
        exact (Multiset.map_injective (RingHom.injective conj) this).symm
      · intro h
        exact hPF.2.1.2 fun v hv => by show (b v).map conj = _; rw [h v hv]
    simp only [hiff] at key
    refine key.congr fun σ => ?_
    unfold mean
    congr 1
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ S
    · simp [cf, lw, hv]
    · have e1 : ((q v ^ (-σ) : ℝ) : ℂ) = (q v : ℂ) ^ (-(σ : ℂ)) := by
        rw [Complex.ofReal_cpow (hq0 v).le]; simp
      have e2 : ((b v).map conj).sum = conj (b v).sum := (map_multiset_sum conj (b v)).symm
      simp only [cf, lw, hv, if_false, ps, Qp, cj, PNat.one_coe, mul_one, pow_one, Multiset.map_id', e2]
      push_cast
      rw [e1]; ring
  · by_cases hv : v ∈ S
    · simp [cf, lw, hv, hM0]
    · refine le_trans ?_ (hMb v j σ hσ hj)
      have hQ : 0 < Qp (v, j) := pow_pos (hq0 v) _
      have b1 : ‖ps 1 a (v, j)‖ ≤ n := by
        rw [← hn1 v hv]
        exact ps_le _ _ fun z hz => hn v hv z (Multiset.mem_add.mpr (Or.inl hz))
      have b2 : ‖ps 1 (cj b) (v, j)‖ ≤ n' := by
        rw [← hn2 v hv, ← Multiset.card_map conj (b v)]
        refine ps_le _ _ fun z hz => ?_
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
        rw [RCLike.norm_conj]
        exact hn v hv w (Multiset.mem_add.mpr (Or.inr hw))
      have hl0 : 0 ≤ Real.log (q v) := Real.log_nonneg (by have := (hq1 k).1 v; linarith)
      simp only [cf, lw, hv, if_false]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hl0]
      simp only [neg_re, ofReal_re]
      have : ‖ps 1 a (v, j)‖ * ‖ps 1 (cj b) (v, j)‖ ≤ (n : ℝ) * n' :=
        mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hl0) (Real.rpow_nonneg hQ.le _)

end GeneralLinearForms.Proofs₂.TraceMeansOrthogonality
