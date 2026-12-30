import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SheetValues.ExponentialExpansion

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves NormedSpace PowerSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Metric
open scoped Pointwise
theorem faithfulClassesNearZero_holds : FaithfulClassesNearZero := by
  intro p hp X p2 A e d hy ⟨ok, c0, _, nc, _⟩
  obtain ⟨η, zs⟩ := (kummerExponentsExist_holds p p2 2).1
  obtain ⟨-, -, lo, -, n0, sz⟩ := ok η zs
  rw [c0] at lo sz
  have s0 := lo.2.1
  have R0 := norm_pos_iff.2 s0.2.2.2.1.1
  have p1 := one_lt_prime_real₃ (p := p)
  have q := inv_prime_lt_one_real (p := p)
  have q0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have pz : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have π0 : ∀ {π : ℂ_[p]}, π ^ (p - 1) = -p → π ≠ 0 ∧ ‖π‖ ≤ 1 := fun {π} h => have n := Nat.sub_ne_zero_of_lt hp.out.one_lt
    ⟨ne_zero_pow n (h ▸ neg_ne_zero.2 pz), (pow_le_one_iff_of_nonneg (norm_nonneg _) n).1 (by rw [← norm_pow, h, norm_neg, padicComplex_norm_prime₄]; exact q.le)⟩
  by_cases c1 : dv d.φ d.z 1 = 0
  · exact .of_forall fun m U e₁ d₁ ρ π s _ _ _ _ _ _ h k => absurd k.symm (by simp [c1, pz, (π0 h).1])
  have c2 := norm_pos_iff.2 c1
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q).eventually_le_const (show 0 < (p : ℝ)⁻¹ * (‖dv d.φ d.z 1‖ * ‖d.ρ‖ ^ 2) ^ 3 by positivity)] with m hm U e₁ d₁ ρ π s sJ le ke ⟨ok₁, _, _, nc₁, al⟩ ⟨s', j', a, e1, sub, zz⟩ es hπ k
  obtain ⟨-, -, -, -, n1, z1, -⟩ := ok₁ η zs
  have ρ0 : ρ ≠ 0 := fun o => by simp [o, pz, (π0 hπ).1] at k
  have l2 : (‖ρ‖ / ‖d.ρ‖) ^ 3 ≤ (p : ℝ)⁻¹ ^ (m + 1 + 1) := by
    have : ‖dv d.φ d.z 1‖ * ‖ρ‖ ^ 2 ≤ (p : ℝ)⁻¹ ^ (m + 1) := by
      rw [← norm_pow, ← norm_mul, k, norm_mul, norm_mul, norm_two_eq_one_of_ne_two p2, one_mul, norm_pow, padicComplex_norm_prime₄]; exact mul_le_of_le_one_right (by positivity) (π0 hπ).2
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (le_of_mul_le_mul_right ?_ (show 0 < (‖dv d.φ d.z 1‖ * ‖d.ρ‖ ^ 2) ^ 3 by positivity))
    calc _ = (‖dv d.φ d.z 1‖ * ‖ρ‖ ^ 2) ^ 3 := by field_simp
      _ ≤ ((p : ℝ)⁻¹ ^ (m + 1)) ^ 3 := by gcongr
      _ = (p : ℝ)⁻¹ ^ (2 * m + 3) * (p : ℝ)⁻¹ ^ m := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
  have l1 : ‖ρ‖ ≤ ‖d.ρ‖ := (div_le_one R0).1 ((pow_le_one_iff_of_nonneg (by positivity) three_ne_zero).1 (l2.trans (pow_le_one₀ q0.le q.le)))
  have ad := lo.2.2.1.1
  have iv : ∀ u ∈ A.J, e u⁻¹ = -e u := fun u j => eq_neg_of_add_eq_zero_left (by rw [← ad _ (inv_mem j) _ j, inv_mul_cancel]; simpa using ad 1 (one_mem _) 1 (one_mem _))
  have pw : ∀ j : ℕ, e (s ^ j) = j * p ^ m := fun j => j.rec (by simpa using ad 1 (one_mem _) 1 (one_mem _)) fun j i => by rw [pow_succ, ad _ (pow_mem sJ j) _ sJ, i, es, Nat.cast_succ, add_one_mul]
  have nm : ∀ g ∈ A.J, U.NormalisesGroupAndCusps g := fun g j => ⟨fun u => by
    rw [ke, ke, (normalizes_of_mem_group j).1]
    exact and_congr_right fun o => by rw [ad _ (mul_mem j o) _ (inv_mem j), ad _ j _ o, iv g j, add_neg_cancel_comm], le.2 ▸ (normalizes_of_mem_group j).2⟩
  have nd : ∀ j : ℕ, s ^ j ∈ U.J ↔ p ∣ j := fun j => by
    rw [ke, pw, pow_succ', mul_dvd_mul_iff_right (pow_ne_zero m (Nat.cast_ne_zero.2 hp.out.ne_zero)), and_iff_right (pow_mem sJ j), ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff]
  have mv : ∀ u ∈ A.J, ∀ W ∈ d.P, u • W ∈ d.P := fun u j W w => mul_one u ▸ (mul_smul_mem_Sp_iff p2 s0 j (g := 1) rfl (one_smul _ _) (by simp)).2 w
  replace sub : d₁.P ⊆ d.P := fun W w => by simpa using mv _ (inv_mem j') _ (sub (Set.smul_mem_smul_set w))
  simp only [IsFormSeriesOnSheet, SheetWithZero.P] at *
  rw [e1] at al sub ⊢
  refine ⟨fun b φ lb nb => ?_, exists_localExpansion_trace_zero_derivCoeff_ne_zero p2 hy le s0.1 s0.2.1 nm sJ (fun o => hp.out.one_lt.ne' (Nat.dvd_one.1 ((nd 1).1 (by rwa [pow_one])))) (fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((nd 2).1 (by rwa [sq]))))
    ((nd p).2 dvd_rfl) al nc₁ n1 z1⟩
  obtain ⟨B, n, G, rc, -, gg, R, -⟩ := exists_Rc_of_J_le_Fx p2 U s0.1 (le.1.1.trans s0.2.1)
  obtain ⟨rb, α, hα⟩ := R b lb.2.2.1
  obtain ⟨y, hy, y0, ta, κ, k1, k2⟩ := exists_tateAlgebra_frequently_ev_eq_mul_exp_sq p2 lo n0 (derivCoeff_zero_eq_zero_of_simpleZero R0 lo.1 n0 sz) (k.trans (mul_assoc _ _ _)) ρ0 l1 l2 (π0 hπ).2 le.1.1 (fun u j => ((ke u).1 j).2) al.1 sub zz n1 rc.2.1
  have gs := fun j : ℕ => l1_le s0.2.1 (pow_mem sJ j)
  have gW := fun i W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) d.V d.ρ d.b) =>
    have c : W ∉ A.C := fun c => by
      obtain ⟨u, j, o⟩ := exists_smul_eq_of_ev_eq s0.1 s0.2.2.2.1 w s0.2.2.2.1.2.1 ((s0.2.2.2.2 W w c).trans s0.2.2.1.symm)
      exact nc (o ▸ (A.st W c).2 u j)
    (gg i).2 W w.1.1 w.1.2.1 (le.2 ▸ c) fun u j o => le.1.2.2 W w.1.1 c u (s0.2.2.2.1.2.2.2.2 u j W w (o.symm ▸ w)) o
  have gj : ∀ i, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) d.V d.ρ d.b, ∀ j : ℕ, (s ^ j) (G i) ∈ W := fun i W w j => by simpa using (apply_mem_smul_valuationSubring_iff (s := s ^ j)).2 (gW i _ (mv _ (inv_mem (pow_mem sJ j)) W w))
  choose Γ g0 g1 g2 using fun i => exists_eigenvector_decomposition_p_mul ((l1_cs A).1 sJ) (fun j => nm _ (pow_mem sJ j)) ((nd p).2 dvd_rfl) (gg i).1 (isPrimitiveRoot_zeta_one X).1
  have gm := fun i j W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) d.V d.ρ d.b) => (g2 i j).2.2 W w.1.1 (gj i W w)
  have yn : y ≠ 0 := fun o => (y0 _ s0.2.2.2.1.2.1).2 (o ▸ place_ev_zero s0.2.2.2.1.2.1.1.1)
  have zm : ∀ j, j ≤ m → X.ζ (j + 1) ^ p ^ j = X.ζ 1 := fun j _ => j.rec (by simp) fun j i => by rw [pow_succ', pow_mul, (X.ep _).2, i]
  have sy : s y = X.c (X.ζ 1) * y := by rw [hy s sJ, ← zm m le_rfl, (compatibleRoot_pow_eq_pow_iff_natCast_eq X.ep _ (c := p ^ m)).2 (by rw [natCast_appr_eq_toZModPow₂, es, map_pow, map_natCast, Nat.cast_pow])]
  have uy : ∀ u ∈ U.J, u y = y := fun u j => by rw [hy u (le.1.1 j), l1_ap, pow_dvd_iff_toZModPow_eq_zero₂.1 ((ke u).1 j).2]; simp
  have dv' := fun i j W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) d.V d.ρ d.b) => div_mem_and_ev_div w.1.1 (gm i j W w) (pow_mem (y0 W w).1 j) (by rw [place_ev_pow w.1.1 (y0 W w).1]; exact pow_ne_zero j (y0 W w).2)
  choose f f1 f2 using fun i j => ta (Γ i j / y ^ j) (fun u o h => by
    have fs : ∀ l : ℕ, (s ^ l) (Γ i j / y ^ j) = Γ i j / y ^ j := fun l => l.rec rfl fun l h => by
      rw [pow_succ', AlgEquiv.mul_apply, h, map_div₀, map_pow, sy, (g2 i j).2.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ((map_ne_zero _).2 ((isPrimitiveRoot_zeta_one X).1.ne_zero hp.out.ne_zero)))]
    rw [map_pow, hy u o, mul_pow, mul_eq_right₀ (pow_ne_zero _ yn), ← map_pow, map_eq_one_iff _ X.c.injective, pow_right_comm, (X.ep m).2, pow_eq_one_iff_zmod_eq_zero X.ep, l1_ap, ZMod.natCast_val, PadicInt.cast_toZModPow _ _ m.le_succ, ← pow_dvd_iff_toZModPow_eq_zero₂] at h
    obtain ⟨c, hc⟩ := h
    have := (ke ((s ^ c.appr 1)⁻¹ * u)).2 ⟨mul_mem (inv_mem (pow_mem sJ _)) o, by
      rw [ad _ (inv_mem (pow_mem sJ _)) _ o, iv _ (pow_mem sJ _), pw, hc, pow_succ, mul_comm _ (_ ^ m), neg_add_eq_sub, ← mul_sub]
      exact mul_dvd_mul_left _ (by simpa using Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 c))⟩
    rw [← mul_inv_cancel_left (s ^ c.appr 1) u, AlgEquiv.mul_apply, map_div₀ (_ * u), map_pow, uy _ this, (g2 i j).1 _ this, fs]) fun W w => (dv' i j W w).1
  refine ⟨fun j n => coeff n (κ ^ j * ∑ i, C (α i / p) * f i j), fun j => mul_mem (pow_mem k1 j) (sum_mem fun i _ => mul_mem ((TateSubalgebra p).algebraMap_mem _) (f1 i j)), sub_eq_zero.1 (eq_zero_of_frequently_seriesHasValueAt_zero ?_)⟩
  refine (k2.and_eventually (((eventually_seriesHasValueAt_rescale_derivCoeff p2 (ρ := ρ) lb rb n1 z1).and (eventually_all.2 fun i => (eventually_all_finset (Finset.Ico 1 p)).2 fun j _ => f2 i j)).and (eventually_norm_mul_le_norm (r := p) (Nat.cast_ne_zero.2 hp.out.ne_zero) 1))).mono fun T ⟨⟨W, w, x, x1, x2⟩, ⟨u1, u2⟩, l⟩ => ?_
  rw [one_mul, norm_prime_padicAlgClosure] at l
  have πT : ‖π * T ^ 2‖ ≤ (p : ℝ)⁻¹ := (norm_mul_le_of_norm_le_one (π0 hπ).2).trans (by rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) (l.trans q.le) two_ne_zero).trans l)
  have v := mem_PP_compl_of_mem_sheetPlacesAt w
  have w' := sub w.1
  have S := seriesHasValueAt_sum (Finset.Ico 1 p) fun j o => ((x1.pow j).mul (seriesHasValueAt_sum Finset.univ fun i _ => (seriesHasValueAt_C (α i / (p : ℂ_[p])) T).mul (u2 i j o W w))).mul (seriesHasValueAt_expSqSeries p2 (c := j * π) (T := T) (by rw [mul_assoc]; exact (norm_mul_le_of_norm_le_one (IsUltrametricDist.norm_natCast_le_one _ _)).trans πT))
  have Z : ∑ i, α i * X.ev W (Γ i 0) = 0 := by
    have := (integralClass_sum_and_value_sum_eq p2 (fun e h => (R e h).1) v (Finset.range p) fun j => hom_conjAction_normalizer lb.2.2.1 (nm _ (pow_mem sJ j))).2
    rw [nb, Finset.sum_congr rfl fun j _ => (cr_zC_cj_eq_cr_inv_smul p2 rb (gs j) v).trans (hα _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (gs j)) v)), Finset.sum_comm] at this
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) (this.symm.trans (integralClass_sum_and_value_sum_eq p2 (fun e h => (R e h).1) v (∅ : Finset ℕ) fun _ => lb.2.2.1).2)
    rw [g0, place_ev_sum v.1 _ _ fun j _ => gj i W w' j, coe_Qb_eq_algebraMap, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => congrArg (α i * ·) (congrArg _ (ev_inv_smul_eq_ev_apply (gs j) v.1 (gj i W w' j)).symm)
  have := (u1 W w).add ((seriesHasValueAt_C (-1) T).mul S)
  rw [map_neg, map_one, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, (sub_eq_zero (G := ℂ_[p])).2 ?_] at this
  · simp only [show ∀ g : PowerSeries ℂ_[p], (mk fun n => coeff n g) = g from fun g => PowerSeries.ext fun n => coeff_mk _ _]
    exact this
  rw [hα W v, Finset.sum_congr rfl (s₁ := Finset.Ico 1 p) (g := fun j => ∑ i, α i / p * X.ev W (Γ i j)) fun j _ => ?_, Finset.sum_comm, ← add_zero (∑ i, ∑ _ ∈ _, _), ← zero_div (p : ℂ_[p]), ← Z, Finset.sum_div, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (fun z => algebraMap _ ℂ_[p] (X.ev W z)) (g1 i)
    simp only [place_ev_sum v.1 _ _ fun j _ => gm i j W w', ← map_natCast X.c, place_ev_c_mul v.1 _ (gW i W w')] at this
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.out.pos, map_add, map_sum, map_mul, map_natCast] at this
    rw [← Finset.mul_sum]
    simp only [coe_Qb_eq_algebraMap]
    field_simp
    linear_combination -α i * this
  rw [mul_right_comm, mul_assoc (j : ℂ_[p]), ← nsmul_eq_mul, ← padicComplex_exp_pow_eq_exp_nsmul p2 πT, ← mul_pow, ← x2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(dv' i j W w').2, place_ev_pow v.1 (y0 W w').1, mul_left_comm]
  simp only [coe_Qb_eq_algebraMap, map_div₀, map_pow]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ ((map_ne_zero _).2 (y0 W w').2))]
theorem faithfulClassesNearZero_of_valuesAtPointsOverPoint (_ : ValuesAtPointsOverPoint₂) : FaithfulClassesNearZero := faithfulClassesNearZero_holds
end ProPGrothendieck.CurvesOverTowers
