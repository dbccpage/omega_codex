import Gln.AutomorphicForms.GeneralLinear.Proofs.PairGroupings.TensorMembership

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings

theorem norm_ofReal_rpow_eq (Q y : ℝ) (hQ : 0 < Q) : ‖((Q ^ y : ℝ) : ℂ)‖ = Q ^ y := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hQ.le y)]

theorem main : NumberFieldPlaces.St_q1 → EulerProductPoles.St_ps → St_sh := by
  intro hq _ Θ k _ _ api S a b m ha hb ⟨hm, ht⟩
  obtain ⟨hq2, hinf, -⟩ := hq k
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  have hQ : 1 < q v := by linarith [hq2 v]
  have hQ0 : 0 < q v := by linarith
  have ht := ht v hv
  obtain ⟨na, hna, ca⟩ := api.card S a ha
  obtain ⟨nb, hnb, cb⟩ := api.card S b hb
  have nz : ∀ x ∈ m, x.2 v ≠ 0 := fun x hx h0 => by
    obtain ⟨n, hn, c⟩ := api.card S x.2 (hm x hx)
    have := c v hv
    rw [h0] at this
    simp at this
    omega
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨z, hz, hz1⟩ := big (x.2 v) (nz x hx) (api.nrm S x.2 (hm x hx) v hv).1
    have hmem : z * ((q v ^ x.1 : ℝ) : ℂ) ∈ ten (a v) (b v) := by
      rw [ht, Multiset.mem_bind]
      exact ⟨x, hx, Multiset.mem_map_of_mem _ hz⟩
    obtain ⟨z1, h1, z2, h2, e⟩ := mem_multisetTensor_iff.1 hmem
    have u1 := (api.uni S a ha v hv).2 z1 h1
    have u2 := (api.uni S b hb v hv).2 z2 h2
    have e' := congrArg norm e
    rw [norm_mul, norm_mul, norm_ofReal_rpow_eq _ _ hQ0] at e'
    have hp : 0 < q v ^ x.1 := Real.rpow_pos_of_pos hQ0 _
    have l1 : q v ^ x.1 ≤ ‖z1‖ * ‖z2‖ := by rw [e']; nlinarith
    have l2 : ‖z1‖ * ‖z2‖ < q v := by
      have : (‖z1‖ * ‖z2‖) ^ 2 < q v ^ 2 := by
        rw [mul_pow, sq (q v)]
        exact mul_lt_mul'' u1 u2 (by positivity) (by positivity)
      exact lt_of_pow_lt_pow_left₀ 2 hQ0.le this
    have l3 : q v ^ x.1 < q v ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    exact (Real.rpow_lt_rpow_left_iff hQ).1 l3
  · have hm0 : m ≠ 0 := fun h0 => by
      have := congrArg Multiset.card ht
      rw [card_multisetTensor, ca v hv, cb v hv, h0] at this
      simp at this
      omega
    obtain ⟨x, hx, top⟩ := Multiset.exists_max_image (fun x : ℝ × Sys k => x.1) hm0
    refine ⟨x, hx, ?_, top⟩
    by_contra hneg
    push Not at hneg
    have hp : (1 : ℝ) = (m.map fun y => (q v ^ y.1) ^ (y.2 v).card).prod := by
      have e1 : ‖(ten (a v) (b v)).prod‖ = 1 := by
        simp only [prod_multisetTensor, norm_mul, norm_pow, (api.nrm S a ha v hv).1, (api.nrm S b hb v hv).1, one_pow, mul_one]
      rw [← e1, ht, Multiset.prod_bind, norm_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun y hy => ?_
      simp only [Function.comp, prod_scale, norm_mul, norm_pow, (api.nrm S y.2 (hm y hy) v hv).1, one_mul, norm_ofReal_rpow_eq _ _ hQ0]
    have := (prod_bd (m.map fun y => (q v ^ y.1) ^ (y.2 v).card) (fun r hr => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hr
      have h1 : q v ^ y.1 < 1 := Real.rpow_lt_one_of_one_lt_of_neg hQ ((top y hy).trans_lt hneg)
      have h0 : 0 ≤ q v ^ y.1 := Real.rpow_nonneg hQ0.le _
      exact ⟨pow_nonneg h0 _, pow_lt_one₀ h0 h1 (fun h => nz y hy (Multiset.card_eq_zero.1 h))⟩)).2.2
      (by simpa using hm0)
    rw [← hp] at this
    exact lt_irrefl _ this

end GeneralLinearForms.Proofs₂.PairGroupingShift
