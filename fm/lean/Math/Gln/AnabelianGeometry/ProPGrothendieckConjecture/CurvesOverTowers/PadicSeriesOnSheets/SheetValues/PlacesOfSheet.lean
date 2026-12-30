import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SheetValues.Part02

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves NormedSpace PowerSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {t : X.Ω} {B : Set (Qb p)} {φ : ℕ → ℂ_[p]} {z ρ T : ℂ_[p]}
theorem derivCoeff_zero_eq_zero_of_simpleZero {R : ℝ} (R0 : 0 < R) (h : Bd φ R) (n : ‖z‖ ≤ R) (s : IsSimpleZeroOfDlogForm 0 φ z) : dv φ z 0 = 0 := by
  have := (seriesHasValueAt_mk_dv R0 h n (y := 0) (by simpa using R0.le) (by simpa using s.1)).unique (hasSum_single 0 fun n o => by simp [o])
  simpa [show ser (th φ) z = 0 by simpa using s.2.1] using this.symm
theorem ser_add_eq_quadratic_add_cubic_error {R : ℝ} (R0 : 0 < R) (h : Bd φ R) (n : ‖z‖ ≤ R) (s : dv φ z 0 = 0) {κ : ℂ_[p]} (k : dv φ z 1 * ρ ^ 2 = 2 * κ) (r : ‖ρ‖ ≤ R) (l : ‖T‖ ≤ 1) : ∃ D, ser φ z + κ * T ^ 2 + D = ser φ (z + ρ * T) ∧ ‖D‖ ≤ (‖ρ‖ / R) ^ 3 := by
  have u : ‖ρ * T‖ ≤ ‖ρ‖ := mul_comm T ρ ▸ norm_mul_le_of_norm_le_one l
  have a := seriesHasValueAt_expansionCoeffAt R0 (by simpa using tendsto_norm_mul_shift_coeff_mul_pow R0 h 0 1) n (u.trans r)
  have d : ∀ j, dv φ z j = (j + 1 : ℕ) * expansionCoeffAt φ z (j + 1) := fun j => by simp only [dv, expansionCoeffAt, ser, ← tsum_mul_left, Nat.cast_mul, mul_assoc, add_assoc]
  have b : ∀ j, ‖expansionCoeffAt φ z j * (ρ * T) ^ j‖ ≤ (‖ρ‖ / R) ^ j := fun j => by
    rw [norm_mul, norm_pow, div_pow, div_eq_inv_mul]
    refine mul_le_mul (IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_) (by gcongr) (by positivity) (by positivity)
    rw [mul_assoc, ← one_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (norm_mul_le_of_norm_le_one (IsUltrametricDist.norm_natCast_le_one _ _)) (by positivity)).trans (le_trans ?_ (h.2 (i + j)))
    rw [norm_mul, norm_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((show _ ≤ R ^ (i + j) by rw [pow_add]; gcongr).trans (pow_le_pow_left₀ R0.le (le_mul_of_one_le_left R0.le one_lt_prime_real₃.le) _)) (norm_nonneg _)
  have c := a.summable.sum_add_tsum_nat_add 3
  have k2 : expansionCoeffAt φ z 2 * ρ ^ 2 = κ := mul_left_cancel₀ two_ne_zero (by rw [← k, d]; push_cast; ring)
  rw [a.tsum_eq, show ∑ i ∈ Finset.range 3, coeff i (mk (expansionCoeffAt φ z)) * (ρ * T) ^ i = ser φ z + κ * T ^ 2 by
    simp [Finset.sum_range_succ, show expansionCoeffAt φ z 1 = 0 by simpa [s] using (d 0).symm, ← k2, mul_pow, mul_assoc]; simp [expansionCoeffAt]] at c
  exact ⟨_, c, IsUltrametricDist.norm_tsum_le_of_forall_le fun i => by
    rw [coeff_mk]; exact (b _).trans (pow_le_pow_of_le_one (by positivity) ((div_le_one R0).2 r) (by omega))⟩
theorem norm_inv_exp_mul_mul_exp_neg_sq_sub_one_le (p2 : p ≠ 2) {R ε δ : ℝ} (R0 : 0 < R) (h : Bd φ R) (n : ‖z‖ ≤ R) (s : dv φ z 0 = 0) {κ F : ℂ_[p]} (k : dv φ z 1 * ρ ^ 2 = 2 * κ) (r : ‖ρ‖ ≤ R) (e : (‖ρ‖ / R) ^ 3 ≤ ε) (e1 : ε ≤ δ) (e2 : ‖κ‖ ≤ δ) (e3 : δ ≤ (p : ℝ)⁻¹)
    (l : ‖T‖ ≤ 1) (f : ‖F - exp (ser φ (z + ρ * T))‖ ≤ ε) : ‖(exp (ser φ z))⁻¹ * F * exp (-κ * T ^ 2) - 1‖ ≤ ε ∧ ‖(exp (ser φ z))⁻¹ * F - 1‖ ≤ δ := by
  obtain ⟨D, c, x⟩ := ser_add_eq_quadratic_add_cubic_error R0 h n s k r l
  replace x := x.trans e
  have kT : ‖κ * T ^ 2‖ ≤ δ := by rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l)).trans e2
  have kT' : ‖-κ * T ^ 2‖ ≤ (p : ℝ)⁻¹ := by rw [neg_mul, norm_neg]; exact kT.trans e3
  have sn := norm_ser_le_of_Bd h n
  have x' := x.trans (e1.trans e3)
  have n0 := norm_exp_eq_one_of_norm_le_inv_p p2 sn
  have n1 := norm_exp_eq_one_of_norm_le_inv_p p2 kT'
  have o : exp (κ * T ^ 2) * exp (-κ * T ^ 2) = 1 := by rw [← exp_add_of_norm_le_inv_p p2 (kT.trans e3) kT', neg_mul, add_neg_cancel, exp_zero]
  rw [← c, exp_add_of_norm_le_inv_p p2 (norm_add_le_of_norm_le_ultrametric₂ sn (kT.trans e3)) x', exp_add_of_norm_le_inv_p p2 sn (kT.trans e3)] at f
  have y := (exp_norm ex_holds₂ p2 norm_one.le (kT.trans e3)).trans_le kT
  have y' := (exp_norm ex_holds₂ p2 norm_one.le x').trans_le x
  generalize exp (ser φ z) = u, exp (κ * T ^ 2) = v, exp (-κ * T ^ 2) = w, exp D = d at *
  have u0 := inv_mul_cancel₀ (norm_ne_zero_iff.1 (n0.trans_ne one_ne_zero))
  have q : ‖u⁻¹ * F * w - 1‖ ≤ ε := by
    rw [show u⁻¹ * F * w - 1 = u⁻¹ * w * (F - u * v * d) + (d - 1) by linear_combination d * v * w * u0 + d * o]
    exact norm_add_le_of_norm_le_ultrametric₂ ((norm_mul_le_of_norm_le_one (by simp [n0, n1])).trans f) y'
  refine ⟨q, ?_⟩
  rw [show u⁻¹ * F = u⁻¹ * F * w * v by linear_combination -u⁻¹ * F * o]
  exact (norm_mul_sub_one_le_max (y.trans_lt (e3.trans_lt inv_prime_lt_one_real))).trans (max_le (q.trans e1) y)
theorem dense_algebraic_points_on_line_off_finite (r : ρ ≠ 0) (z : ℂ_[p]) (f : B.Finite) : Dense {T | T ≠ 0 ∧ ∃ u ∉ B, algebraMap (Qb p) ℂ_[p] u = z + ρ * T} := by
  have : DenseRange fun u : Qb p => (algebraMap (Qb p) ℂ_[p] u - z) / ρ := (Function.Surjective.denseRange fun T => ⟨z + ρ * T, by simp [r]⟩ : DenseRange fun x : ℂ_[p] => (x - z) / ρ).comp denseRange_algebraMap_padicComplex (by fun_prop)
  refine (this.sdiff_finite ((f.image fun u => (algebraMap (Qb p) ℂ_[p] u - z) / ρ).insert 0)).mono ?_
  rintro _ ⟨⟨u, rfl⟩, n⟩
  exact ⟨fun o => n (.inl o), u, fun o => n (.inr ⟨u, o, rfl⟩), by simp [mul_div_cancel₀ _ r]⟩
theorem sum_range_succ_eq_sum_range_of_apply_eq {M : Type} [AddCommGroup M] (f : ℕ → M) {n : ℕ} (h : f n = f 0) : ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.range n, f j :=
  add_right_cancel ((Finset.sum_range_succ' f n).symm.trans (by rw [Finset.sum_range_succ, h]))
theorem exists_eigenvector_decomposition_p_mul {s : X.Au} (c : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (n : ∀ j : ℕ, U.NormalisesGroupAndCusps (s ^ j)) (sp : s ^ p ∈ U.J) {G : X.Ω} (g : ∀ u ∈ U.J, u G = G) {ζ : Qb p} (h : IsPrimitiveRoot ζ p) : ∃ Γ : ℕ → X.Ω, Γ 0 = ∑ j ∈ Finset.range p, (s ^ j) G ∧
    ∑ i ∈ Finset.range p, Γ i = p * G ∧ ∀ i, (∀ u ∈ U.J, u (Γ i) = Γ i) ∧ s (Γ i) = X.c ζ ^ i * Γ i ∧ ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → (∀ j : ℕ, (s ^ j) G ∈ W) → Γ i ∈ W := by
  refine ⟨fun i => ∑ j ∈ Finset.range p, X.c ((ζ⁻¹ ^ j) ^ i) * (s ^ j) G, by simp, ?_, fun i => ⟨fun u m => ?_, ?_, fun W v m => sum_mem fun j _ => mul_mem (c_mem_valuationSubring v _) (m j)⟩⟩
  · rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun j m o => ?_) (by simp [hp.out.ne_zero])]
    · simp
    have := geom_sum_mul (ζ⁻¹ ^ j) p
    rw [pow_right_comm, h.inv.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero, or_iff_left (h.inv.pow_ne_one_of_pos_of_lt o (Finset.mem_range.1 m))] at this
    rw [← Finset.sum_mul, ← map_sum, this, map_zero, zero_mul]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mem_Fx_Cs_iff.1 ((l1_cs U).1 m), ← AlgEquiv.mul_apply, show u * s ^ j = s ^ j * ((s ^ j)⁻¹ * u * (s ^ j)⁻¹⁻¹) by group, AlgEquiv.mul_apply, g _ (((normalizes_inv (n j)).1 u).2 m)]
  beta_reduce
  rw [map_sum, ← sum_range_succ_eq_sum_range_of_apply_eq (fun j => X.c ((ζ⁻¹ ^ j) ^ i) * (s ^ j) G) (n := p) (by rw [h.inv.pow_eq_one, g _ sp]; simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, mem_Fx_Cs_iff.1 c, pow_succ' s, AlgEquiv.mul_apply]
  rw [← mul_assoc, ← map_pow, ← map_mul, pow_succ, mul_pow, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (h.ne_zero hp.out.ne_zero), one_pow, mul_one]
variable {a r : Qb p} {V W : X.ValuationRings} {b : X.Ω}
variable (t a V r b B z ρ T) in
def sheetPlacesAt : Set X.ValuationRings := {W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V r b | X.ev W t ∉ B ∧ algebraMap (Qb p) ℂ_[p] (X.ev W t - a) = z + ρ * T}
theorem eventually_norm_mul_le_norm (r0 : r ≠ 0) (ρ : ℂ_[p]) : ∀ᶠ T in 𝓝[≠] 0, ‖ρ * T‖ ≤ ‖r‖ := mem_nhdsWithin_of_mem_nhds (((Continuous.tendsto' (by fun_prop) _ _ (by simp)) : Tendsto (fun T => ‖ρ * T‖) (𝓝 0) (𝓝 0)).eventually_le_const (norm_pos_iff.2 r0))
theorem frequently_sheetPlacesAt_nonempty (h : U.IsDiscSheet₂ (t - X.c a) V r b) (n : ‖z‖ ≤ ‖r‖) (r0 : ρ ≠ 0) (f : B.Finite) : ∃ᶠ T in 𝓝[≠] 0, (sheetPlacesAt t B z ρ T a r V b).Nonempty :=
  ((frequently_nhdsWithin_iff.2 ((mem_closure_iff_frequently.1 (dense_algebraic_points_on_line_off_finite r0 z (f.image (· - a)) 0)).mono fun _ o => ⟨o.2, o.1⟩)).and_eventually (eventually_norm_mul_le_norm h.2.2.2.1.1 ρ)).mono fun T ⟨⟨u, o, e⟩, l⟩ => by
    obtain ⟨W, w, k⟩ := (h.2.2.2.1.2.2.2.1 u (by rw [h.2.2.1, mem_closedBall_zero_iff, norm_eq_of_algebraMap_eq e]; exact norm_add_le_of_norm_le_ultrametric₂ n l)).2.1
    rw [(sub_const_mem_iff_and_ev_sub_const w.1.1).2 ((sub_const_mem_iff_and_ev_sub_const w.1.1).1.1 w.1.2.1)] at k
    exact ⟨W, w, fun c => o ⟨_, c, k⟩, k ▸ e⟩
theorem mem_PP_compl_of_mem_sheetPlacesAt (w : W ∈ sheetPlacesAt t B z ρ T a r V b) : W ∈ X.PP t Bᶜ := ⟨w.1.1.1, (sub_const_mem_iff_and_ev_sub_const w.1.1.1).1.1 w.1.1.2.1, w.2.1⟩
variable (p2 : p ≠ 2) {e : X.Au → ℤ_[p]}
include p2
theorem eventually_seriesHasValueAt_rescale_derivCoeff (lo : U.Lo (t - X.c a) V r b e 0 φ) (rc : IsUnramifiedContinuousRep X t B U.J fun s => !![1, zC p (e s); 0, 1]) (n : ‖z‖ ≤ ‖r‖) (z0 : z ≠ 0) :
    ∀ᶠ T in 𝓝[≠] 0, ∀ W ∈ sheetPlacesAt t B z ρ T a r V b, seriesHasValueAt (rescale ρ (mk (dv φ z))) T (cr X t 1 (fun s => zC p (e s)) W) := by
  have r0 := lo.2.1.2.2.2.1.1
  filter_upwards [eventually_norm_mul_le_norm r0 ρ, mem_nhdsWithin_of_mem_nhds (((Continuous.tendsto' (by fun_prop) _ _ (by simp)) : Tendsto (fun T => z + ρ * T) (𝓝 0) (𝓝 z)).eventually_ne z0)] with T l o W w
  have := (kummerCorner_main l1_holds p X p2 U t a V r b e 0 φ B lo rc W w.1 w.2.1).1
  rw [map_zero, zero_add, coe_Qb_eq_algebraMap, w.2.2] at this
  rw [eq_div_of_mul_eq o ((mul_comm _ _).trans this)]
  exact seriesHasValueAt_rescale (seriesHasValueAt_mk_dv (norm_pos_iff.2 r0) lo.1 n l o)
theorem cr_zC_cj_eq_cr_inv_smul (rc : IsUnramifiedContinuousRep X t B U.J fun s => !![1, zC p (e s); 0, 1]) {g} (m : g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (w : W ∈ X.PP t Bᶜ) : cr X t 1 (fun s => zC p (cj ℤ_[p] g e s)) W = cr X t 1 (fun s => zC p (e s)) (g⁻¹ • W) := by
  have := th_conj_smul fieldNaturality_holds p2 (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem m) w) rc (mem_Fx_insert_iff.1 m).2 (mem_Fx_insert_iff.1 m).1
  rw [smul_inv_smul] at this
  exact congrFun (congrFun this 0) 1
theorem integralClass_sum_and_value_sum_eq (rc : ∀ e, U.IsPadicClass p e → IsUnramifiedContinuousRep X t B U.J fun s => !![1, zC p (e s); 0, 1]) (w : W ∈ X.PP t Bᶜ) {I : Type} (F : Finset I) {e : I → X.Au → ℤ_[p]} (h : ∀ i, U.IsPadicClass p (e i)) :
    U.IsPadicClass p (∑ i ∈ F, e i) ∧ cr X t 1 (fun s => zC p ((∑ i ∈ F, e i) s)) W = ∑ i ∈ F, cr X t 1 (fun s => zC p (e i s)) W := by
  classical
  have z : U.IsPadicClass p 0 := l2_h0 (pure_le_nhds 0)
  induction F using Finset.induction_on with
  | empty => exact ⟨z, by simpa using cr_linear_combination fieldNaturality_holds p2 w (ψ := 1) (rc _ z) (rc _ z) 0 0⟩
  | insert i F n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, ← ih.2]
    exact ⟨by simpa using class_add_smul (h i) ih.1 1, by simpa using cr_linear_combination fieldNaturality_holds p2 w (ψ := 1) (rc _ (h i)) (rc _ ih.1) 1 1⟩
end ProPGrothendieck.CurvesOverTowers
