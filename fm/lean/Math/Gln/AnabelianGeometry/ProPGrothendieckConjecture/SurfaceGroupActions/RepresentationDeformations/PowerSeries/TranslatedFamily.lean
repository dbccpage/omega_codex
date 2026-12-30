import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.EvaluationContinuity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Finite σ]

omit [Finite σ] in
theorem gw_of_norm_coeff_le_one {f : PS p σ} (hf : ∀ I, ‖f I‖ ≤ 1) : ConvergesOnOpenPolydisc₄ f := fun r a b =>
  ⟨1, fun I => (hf I).trans (by rw [one_mul]; exact one_le_pow₀ ((one_le_inv₀ b).2 a.le))⟩

theorem norm_polydiscEval_le_one_of_integral {f : PS p σ} (hf : ∀ I, ‖f I‖ ≤ 1) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) :
    ‖polydiscEval₂ f t‖ ≤ 1 ∧ ‖polydiscEval₂ f t - f 0‖ < 1 := by
  classical
  obtain ⟨r, r0, r1, hr⟩ := exists_radius_lt_one_of_finite (fun i => ‖t i‖) ht
  have b : ∀ I, ‖f I * monomialValue₂ t I‖ ≤ r ^ I.degree := fun I => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf I)).trans (norm_monomialValue_le r0.le (fun i => (hr i).le) I)
  refine ⟨IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun I => (b I).trans (pow_le_one₀ r0.le r1.le), ?_⟩
  have := (hasSum_ite_sub_hasSum (hasSum_polydiscEval (gw_of_norm_coeff_le_one hf) ht) 0).tsum_eq
  rw [monomialValue_zero, mul_one] at this
  rw [← this]
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg r0.le fun I => ?_).trans_lt r1
  split_ifs with h
  · simpa using r0.le
  · exact (b I).trans (pow_le_of_le_one r0.le r1.le fun e => h ((Finsupp.degree_eq_zero_iff I).1 e))

theorem continuous_polydiscEval_family {Q : Type} [TopologicalSpace Q] {g : Q → PS p σ} (hg : ∀ q I, ‖g q I‖ ≤ 1) (hc : ∀ I, Continuous fun q => g q I)
    {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) : Continuous fun q => polydiscEval₂ (g q) t := by
  obtain ⟨r, r0, r1, hr⟩ := exists_radius_lt_one_of_finite (fun i => ‖t i‖) ht
  refine continuous_iff_continuousAt.2 fun y => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η hη => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη r1
  have := (eventually_all_finite (Finsupp.finite_of_degree_lt (σ := σ) N)).2
    fun I _ => Metric.nhds_basis_closedBall.tendsto_right_iff.1 ((hc I).tendsto y) η hη
  filter_upwards [this] with q hq
  rw [mem_closedBall_iff_norm, ← ((hasSum_polydiscEval (gw_of_norm_coeff_le_one (hg q)) ht).sub (hasSum_polydiscEval (gw_of_norm_coeff_le_one (hg y)) ht)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hη.le fun I => ?_
  have m := norm_monomialValue_le r0.le (fun i => (hr i).le) I
  rw [← sub_mul, norm_mul]
  rcases lt_or_ge I.degree N with h | h
  · exact (mul_le_of_le_one_right (norm_nonneg _) (m.trans (pow_le_one₀ r0.le r1.le))).trans (mem_closedBall_iff_norm.1 (hq I h))
  · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (m.trans ((pow_le_pow_of_le_one r0.le r1.le h).trans hN.le))
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg _ _) (by rw [norm_neg]; exact hg _ _))

theorem exists_integral_evalRingHom {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) : ∃ φ : MvPowerSeries σ 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p], ∀ f,
    HasSum (fun I : σ →₀ ℕ => (f I : ℂ_[p]) * I.prod fun i m => t i ^ m) (φ f) ∧ ‖(φ f : ℂ_[p]) - f 0‖ < 1 := by
  let m : MvPowerSeries σ 𝓞_ℂ_[p] →+* PS p σ := MvPowerSeries.map (𝓞_ℂ_[p]).subtype
  have hm : ∀ f I, ‖m f I‖ ≤ 1 := fun f I => (padicComplexInt_mem_iff _).1 (f I).2
  exact ⟨((polydiscEvalAlgHom t ht).toRingHom.comp (m.codRestrict (openPolydiscSubalgebra p σ) fun f => gw_of_norm_coeff_le_one (hm f))).codRestrict _
    fun f => (padicComplexInt_mem_iff _).2 (norm_polydiscEval_le_one_of_integral (hm f) ht).1, fun f => ⟨hasSum_polydiscEval (gw_of_norm_coeff_le_one (hm f)) ht, (norm_polydiscEval_le_one_of_integral (hm f) ht).2⟩⟩

theorem exists_integral_specializationAt {X : Fr p} {n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)} (h : IsIntegralResiduallyTrivial ρ)
    {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) : ∃ ρ', IsSpecializationAt ρ t ρ' ∧ IsIntegralResiduallyTrivial ρ' := by
  have b : ∀ q k l I, ‖ρ q k l I‖ ≤ 1 := fun q k l I => ((h k l I).2 q).1
  let a : X.Q →* Matrix n n (openPolydiscSubalgebra p σ) :=
    { toFun q := .of fun k l => ⟨ρ q k l, gw_of_norm_coeff_le_one (b q k l)⟩
      map_one' := by
        ext k l : 2
        simp only [map_one, Matrix.of_apply, Matrix.one_apply]
        split_ifs <;> rfl
      map_mul' x y := by
        ext k l : 2
        simp [Matrix.mul_apply] }
  let ρ' : X.Q →* Matrix n n (PS p Empty) :=
    (((MvPowerSeries.C (σ := Empty)).comp (polydiscEvalAlgHom t ht).toRingHom).mapMatrix.toMonoidHom).comp a
  have e : ∀ q k l, ρ' q k l 0 = polydiscEval₂ (ρ q k l) t := fun q k l => by
    have : ρ' q k l = MvPowerSeries.C (polydiscEvalAlgHom t ht (a q k l)) := by simp [ρ']
    rw [this, mvPowerSeries_C_apply_ite, if_pos rfl]; rfl
  refine ⟨ρ', ⟨ht, fun q k l => e q k l ▸ hasSum_polydiscEval (gw_of_norm_coeff_le_one (b q k l)) ht⟩, fun k l I => ?_⟩
  obtain rfl : I = 0 := Subsingleton.elim _ _
  simp only [e]
  refine ⟨continuous_polydiscEval_family (fun q => b q k l) (fun I => (h k l I).1) ht, fun q => ⟨(norm_polydiscEval_le_one_of_integral (b q k l) ht).1, ?_⟩⟩
  have o : (1 : Matrix n n (PS p Empty)) k l 0 = (1 : Matrix n n (PS p σ)) k l 0 := by
    simp only [Matrix.one_apply]
    split_ifs
    · classical
      rw [← map_one (MvPowerSeries.C (σ := σ) (R := ℂ_[p])), ← map_one (MvPowerSeries.C (σ := Empty) (R := ℂ_[p])),
        mvPowerSeries_C_apply_ite, mvPowerSeries_C_apply_ite, if_pos rfl, if_pos rfl]
    · rfl
  have : (ρ' q - 1) k l 0 = (polydiscEval₂ (ρ q k l) t - ρ q k l 0) + (ρ q - 1) k l 0 := by
    show ρ' q k l 0 - (1 : Matrix n n (PS p Empty)) k l 0 = _ + (ρ q k l 0 - (1 : Matrix n n (PS p σ)) k l 0)
    rw [e, o]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (norm_polydiscEval_le_one_of_integral (b q k l) ht).2 ((h k l 0).2 q).2)

end ProPGrothendieck.SurfaceGroupOuterActions.B
