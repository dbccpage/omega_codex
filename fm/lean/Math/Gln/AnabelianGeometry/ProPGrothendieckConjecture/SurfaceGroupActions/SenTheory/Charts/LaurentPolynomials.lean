import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.Units

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X}
theorem denom_eval_ne_zero_of_bounded (E : ∀ z, (X.PP (c.τ 0) {z}).Nonempty) {P Q : (Qb p)[X]} {M : ℝ} (q0 : Q ≠ 0) (co : IsCoprime P Q) (h : c.Bd (aeval (c.τ 0) P / aeval (c.τ 0) Q) M) :
    ∀ z ∈ c.Z, Q.eval z ≠ 0 := fun z hz => by
  obtain ⟨W, v, w, rfl⟩ := E z
  exact denom_eval_ne_zero_of_mem_place c.tr v w q0 co (h W ⟨v, w, hz⟩).1
theorem exists_norm_eval_eq_monomial_in_subfield (k : IntermediateField ℚ_[p] (Qb p)) {Q : (Qb p)[X]} (m : ∀ i, Q.coeff i ∈ k) (nz : ∀ z ∈ c.Z, Q.eval z ≠ 0) :
    ∃ (n : ℕ) (d : Qb p), d ∈ k ∧ d ≠ 0 ∧ ∀ z ∈ c.Z, ‖Q.eval z‖ = ‖d‖ * ‖z‖ ^ n := by
  obtain ⟨n, i, e⟩ := exists_norm_eval_eq_norm_coeff_mul_pow₂ _ nz
  by_cases o : Q.coeff i = 0
  · exact ⟨n, 1, one_mem _, one_ne_zero, fun z hz => (nz z hz (norm_eq_zero.1 (by rw [e z hz, o, norm_zero, zero_mul]))).elim⟩
  · exact ⟨n, _, m i, o, e⟩
theorem isCoprime_polynomial_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) {P Q : K[X]} (h : IsCoprime P Q) : IsCoprime (P.map φ) (Q.map φ) := h.map (mapRingHom φ)
theorem exists_laurent_quotient_bounded (E : ∀ z, (X.PP (c.τ 0) {z}).Nonempty) (k : IntermediateField ℚ_[p] (Qb p)) {f : X.Ω} {M : ℝ} (hf : f ∈ adjoin ℚ_[p] (insert (c.τ 0) (X.c '' k))) (h : c.Bd f M) :
    ∃ a b : ℤ →₀ Qb p, (∀ i, a i ∈ k ∧ b i ∈ k) ∧
    ∀ q, q = (b.sum fun i x => X.c x * c.τ 0 ^ i) → f * q = (a.sum fun i x => X.c x * c.τ 0 ^ i) ∧ q ≠ 0 ∧ c.Bd q 1 ∧ c.Bd q⁻¹ 1 := by
  obtain ⟨P, Q, Q0, co, rfl⟩ := exists_coprime_aeval_map_div k c.tr hf
  have q0 : Q.map (algebraMap k (Qb p)) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k (Qb p)).injective).2 Q0
  have nz := denom_eval_ne_zero_of_bounded E q0 (isCoprime_polynomial_map _ co) h
  obtain ⟨n, d, m, d0, e⟩ := exists_norm_eval_eq_monomial_in_subfield k (fun i => by rw [coeff_map]; exact (Q.coeff i).2) nz
  have t0 : c.τ 0 ≠ 0 := by simpa using aeval_ne_zero_of_transcendental c.tr X_ne_zero
  obtain ⟨a, ha, ea⟩ := exists_laurent_eq_monomial_mul_aeval k t0 (-n) ⟨d⁻¹, inv_mem m⟩ P
  obtain ⟨b, hb, eb⟩ := exists_laurent_eq_monomial_mul_aeval k t0 (-n) ⟨d⁻¹, inv_mem m⟩ Q
  generalize Q.map (algebraMap k (Qb p)) = Q' at *
  generalize P.map (algebraMap k (Qb p)) = P' at *
  refine ⟨a, b, fun i => ⟨ha i, hb i⟩, fun q hq => ?_⟩
  have hq : q = X.c d⁻¹ * c.τ 0 ^ (-n : ℤ) * aeval (c.τ 0) Q' := hq.trans eb
  have s0 := aeval_ne_zero_of_transcendental c.tr q0
  refine ⟨by rw [ea, hq, mul_left_comm, div_mul_cancel₀ _ s0], ?_, bounded_and_inv_bounded_normalized_polynomial nz d0 e hq⟩
  rw [hq]
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff _ X.c.injective).2 (inv_ne_zero d0)) (zpow_ne_zero _ t0)) s0
theorem lp_of_ev : PlaceValuesAndConjugacy → LaurentPolynomialChartBound := fun E p _ X h2 c =>
  have E := fun z => (((E p X h2).2 _ c.tr).2.1 z).1
  ⟨fun a _ M0 => ⟨bounded_laurent_term E a, fun h => chart_Bd_sum _ _ M0 fun i _ => h i⟩, fun k _ _ => exists_laurent_quotient_bounded E k⟩
end ProPGrothendieck.SenTheoryCharts
