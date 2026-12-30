import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.PowerSeriesEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open PowerSeries Filter
variable {p : ℕ} [Fact p.Prime]
theorem norm_le_natCast_mul_norm_natCast_mul {n : ℕ} (h : n ≠ 0) (x : ℂ_[p]) : ‖x‖ ≤ n * ‖n * x‖ := by
  have a : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  have b : (1 : ℝ) ≤ n * ‖(n : ℚ_[p])‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h), Padic.valuation_natCast, zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h) pow_padicValNat_dvd
  rw [norm_mul, a, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) b
theorem bound_of_one_add_X_mul_derivative {d g : ℂ_[p]⟦X⟧} {c : ℝ} (c0 : 0 ≤ c) (e : (1 + X) * derivative (R := ℂ_[p]) d = g) (d0 : coeff 0 d = 0) (h : ∀ n, ‖coeff n g‖ ≤ c * (n + 1)) (n : ℕ) : ‖coeff n d‖ ≤ c * n ^ 2 := by
  have k (m : ℕ) : ‖coeff m (derivative (R := ℂ_[p]) d)‖ ≤ c * (m + 1) := by
    induction m with
    | zero => simpa [← e, add_mul] using h 0
    | succ m ih =>
      have := h (m + 1)
      rw [← e, add_mul, one_mul, map_add, coeff_succ_X_mul] at this
      rw [← add_neg_cancel_right (coeff (m + 1) _) (coeff m (derivative (R := ℂ_[p]) d))]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this (by rw [norm_neg]; exact ih.trans (mul_le_mul_of_nonneg_left (by simp) c0)))
  cases n with
  | zero => simp [d0]
  | succ n =>
    have := k n
    rw [coeff_derivative, mul_comm, ← Nat.cast_succ] at this
    refine (norm_le_natCast_mul_norm_natCast_mul n.succ_ne_zero _).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by push_cast; ring)))
theorem gw_of_norm_coeff_le_quadratic {f : ℂ_[p]⟦X⟧} {c : ℝ} (h : ∀ n, ‖coeff n f‖ ≤ c * n ^ 2 + c) : B.ConvergesOnOpenPolydisc₄ (σ := Unit) f := fun r r1 r0 => by
  obtain ⟨M, m⟩ := (((tendsto_pow_const_mul_const_pow_of_lt_one 2 r0.le r1).const_mul c).add ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul c)).bddAbove_range
  refine ⟨M, fun I => ?_⟩
  rw [Finsupp.unique_single I, Finsupp.degree_single, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos r0 _)]
  exact (mul_le_mul_of_nonneg_right (h _) (pow_pos r0 _).le).trans ((le_of_eq (by ring)).trans (m ⟨_, rfl⟩))
theorem power_series_divisibility_holds : LA := by
  intro p _ t f g P t0 t1 gf g0 e
  obtain ⟨A, ev, mA, hA⟩ := B.ek.1 p Unit
  have hp := (Fact.out : p.Prime)
  have : CharZero ℂ_[p] := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  obtain ⟨z, m, z1, z2⟩ : ∃ (z : ℂ_[p]) (m : ℕ), z ^ p ^ m = 1 ∧ g.eval (z - 1) ≠ 0 := by
    by_contra! a
    choose ζ hζ using fun m : ℕ => haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩; HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ m)
    exact g0 (g.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem (f := fun m => ζ m - 1)
      (fun i j h => Nat.pow_right_injective hp.two_le ((hζ i).unique (sub_left_injective h ▸ hζ j))) fun m => a _ m (hζ m).pow_eq_one))
  have s1 : ‖z - 1‖ < 1 := PadicSimpsonCocycles.kf_root z1
  have hs (u : A) : HasSum (fun n : ℕ => coeff n (u.1 : ℂ_[p]⟦X⟧) * (z - 1) ^ n) (ev (fun _ => z - 1) u) := by
    have := (Finsupp.uniqueEquiv ()).symm.hasSum_iff.2 ((hA (fun _ => z - 1) fun _ => s1).1 u).1
    convert this using 2 with n
    simp [coeff, MvPowerSeries.coeff_apply]
  have tb := bound_of_one_add_X_mul_derivative (c := 1) zero_le_one t1 (by simpa using t0) fun n => by rw [coeff_one]; split_ifs <;> simp; positivity
  let T : A := ⟨t, (mA _).2 (gw_of_norm_coeff_le_quadratic fun n => (tb n).trans (le_add_of_nonneg_right zero_le_one))⟩
  let Y : A := ⟨(X : ℂ_[p]⟦X⟧), (mA _).2 (gw_of_norm_coeff_le_quadratic (c := 1) fun n => by rw [coeff_X]; split_ifs <;> simp; positivity)⟩
  have eY : ev (fun _ => z - 1) Y = z - 1 := (hs Y).unique (by simpa using hasSum_single (f := fun n : ℕ => coeff n (X : ℂ_[p]⟦X⟧) * (z - 1) ^ n) 1 fun n h => by simp [coeff_X, h])
  have eT : ev (fun _ => z - 1) T = 0 := by
    have sm := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := ‖z - 1‖) (by simpa using s1)).hasSum
    refine norm_le_zero_iff.1 (ge_of_tendsto (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (SurfaceGroupOuterActions.A.r1_p (p := p))).mul_const (∑' n : ℕ, (n : ℝ) ^ 2 * ‖z - 1‖ ^ n)) ((eventually_ge_atTop m).mono fun k hk => ?_))
    have n0 : ((p ^ k : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)
    let D : A := ((p ^ k : ℕ) : ℂ_[p])⁻¹ • ((1 + Y) ^ p ^ k - 1) - T
    have e1 : ev (fun _ => z - 1) D = -ev (fun _ => z - 1) T := by
      obtain ⟨j, rfl⟩ := exists_add_of_le hk
      simp only [D, map_sub, map_smul, map_pow, map_add, map_one, eY, add_sub_cancel, pow_add p, pow_mul, z1, one_pow, sub_self, smul_zero, zero_sub]
    have e2 : (D.1 : ℂ_[p]⟦X⟧) = ((p ^ k : ℕ) : ℂ_[p])⁻¹ • ((1 + X) ^ p ^ k - 1) - t := rfl
    have bd := bound_of_one_add_X_mul_derivative (d := D.1) (g := (1 + X) ^ p ^ k - 1) (norm_nonneg ((p ^ k : ℕ) : ℂ_[p])) (by
      obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne_zero)
      rw [e2, map_sub, mul_sub, t1, Derivation.map_smul, map_sub, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul ℂ_[p], Derivation.map_one_eq_zero, sub_zero, inv_smul_smul₀ n0, hN]
      simp [pow_succ']) (by rw [e2]; simp [t0]) fun n => by
      cases n with
      | zero => simp
      | succ n =>
        obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne_zero)
        rw [map_sub, coeff_one, if_neg n.succ_ne_zero, sub_zero, ← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, hN]
        refine (norm_le_natCast_mul_norm_natCast_mul n.succ_ne_zero _).trans ?_
        rw [← Nat.cast_mul, mul_comm n.succ, ← Nat.add_one_mul_choose_eq, Nat.cast_mul, norm_mul, mul_comm]
        exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)) (by simp) (by positivity) (norm_nonneg _)
    rw [← norm_neg, ← e1, ← (hs D).tsum_eq, ← norm_pow, ← Nat.cast_pow]
    exact tsum_of_norm_bounded (sm.mul_left _) fun n => by rw [norm_mul, norm_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (bd n) (by positivity)
  have : T * ⟨f, (mA _).2 gf⟩ = Polynomial.aeval Y g * Polynomial.aeval T P := Subtype.ext (e.trans (congrArg₂ (· * ·)
    (.trans (by rw [Polynomial.aeval_def, ← Polynomial.eval₂_C_X_eq_coe]; rfl) (Polynomial.aeval_algHom_apply A.val Y g)) (Polynomial.aeval_algHom_apply A.val T P)))
  have := congrArg (ev fun _ => z - 1) this
  rw [map_mul, map_mul, eT, zero_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, eT, eY, Polynomial.coe_aeval_eq_eval, Polynomial.coe_aeval_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left z2
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
