import Gln.AutomorphicForms.GeneralLinear.Proofs.PairGroupings.LogarithmicDerivative

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingDirichletSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings

variable {k : Type} [Field k] [NumberField k]

lemma powerSum_conj_system (a : Sys k) (p : PlaceExponentPair k) : ps 1 (cj a) p = conj (ps 1 a p) := by
  unfold ps cj
  rw [Multiset.map_map, map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp [map_pow]

lemma norm_pairCoeff_le_half_add_self_conj (S : Finset (Pl k)) (a b : Sys k) (p : PlaceExponentPair k) :
    ‖cf S a b p‖ ≤ (‖cf S a (cj a) p‖ + ‖cf S b (cj b) p‖) / 2 := by
  unfold cf lw
  split_ifs
  · simp
  · beta_reduce
    rw [powerSum_conj_system, powerSum_conj_system]
    simp only [norm_mul, RCLike.norm_conj]
    have hL := norm_nonneg ((Real.log (q p.1) : ℝ) : ℂ)
    nlinarith [mul_nonneg hL (sq_nonneg (‖ps 1 a p‖ - ‖ps 1 b p‖))]

theorem main : NumberFieldPlaces.St_q1 → EulerProductPoles.St_eul → EulerProductPoles.St_ps → CuspidalCoefficientSeries → St_ser := by
  intro hq heul hps hs0 Θ hok k _ _ S a b H u m ha hb hPF
  obtain ⟨⟨-, hH, hE⟩, -, h0⟩ := hPF
  obtain ⟨Ca, hCa⟩ := hs0 Θ hok k S a ha
  obtain ⟨Cb, hCb⟩ := hs0 Θ hok k S b hb
  have hQ : ∀ p : PlaceExponentPair k, 1 ≤ Qp p := fun p => one_le_pow₀ (by linarith [(hq k).1 p.1])
  have hg : ∀ x : ℝ, 1 < x → Summable (fun p => (‖cf S a (cj a) p‖ + ‖cf S b (cj b) p‖) / 2 * Qp p ^ (-x)) ∧
      ∑' p, (‖cf S a (cj a) p‖ + ‖cf S b (cj b) p‖) / 2 * Qp p ^ (-x) ≤ 1 / (x - 1) + (Ca + Cb) / 2 := by
    intro x hx
    obtain ⟨sa, la⟩ := hCa x hx
    obtain ⟨sb, lb⟩ := hCb x hx
    have e : (fun p => (‖cf S a (cj a) p‖ + ‖cf S b (cj b) p‖) / 2 * Qp p ^ (-x)) =
        fun p => (‖cf S a (cj a) p‖ * Qp p ^ (-x) + ‖cf S b (cj b) p‖ * Qp p ^ (-x)) / 2 := by
      funext p; ring
    rw [e]
    refine ⟨(sa.add sb).div_const 2, ?_⟩
    rw [tsum_div_const, sa.tsum_add sb]
    linarith
  have h2 : ∀ s : ℂ, 2 < s.re → HasSum (fun p => cf S a b p * (Qp p : ℂ) ^ (-s)) (nl H u m s) := by
    intro s hs
    obtain ⟨na, -, hna⟩ := (hok.api k).card S a ha
    obtain ⟨nb, -, hnb⟩ := (hok.api k).card S b hb
    obtain ⟨C, hC⟩ := heul k (na * nb)
    have hsm : Small S (na * nb) (fun v => ten (a v) (b v)) := by
      intro v hv
      refine ⟨by rw [hps.tensor_card, hna v hv, hnb v hv], fun z hz => ?_⟩
      unfold ten at hz
      obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      have hx2 := ((hok.api k).uni S a ha v hv).2 x hx
      have hy2 := ((hok.api k).uni S b hb v hv).2 y hy
      rw [norm_mul]
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have h := ((hC S _ _ hsm hE).1 s hs).2.2
    rw [neg_logDeriv_div_pole_pow_eq H u m hH h0 s (by linarith)] at h
    have e : lw S (ps 1 fun v => ten (a v) (b v)) = cf S a b := by
      funext p
      unfold cf lw ps
      rw [hps.powerSumTensor]
    rw [e] at h
    exact h
  obtain ⟨h3, h4⟩ := dir Qp hQ (cf S a b) _ (norm_pairCoeff_le_half_add_self_conj S a b) _ hg (nl H u m) (differentiableOn_nl_one_lt_re H u m hH h0) h2
  exact ⟨h3, _, h4⟩

end GeneralLinearForms.Proofs₂.PairGroupingDirichletSeries
