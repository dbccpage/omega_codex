import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Lemmas

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.DualTransformRankin
variable {F : Type} [NormedField F] {n : ℕ}

theorem fin_neg_neg (k : Fin n) : - -k = k := by
  cases n with
  | zero => exact k.elim0
  | succ n => exact neg_neg k
def star (u : Mx n F) : Mx n F := fun i k => u k.rev i.rev
def flat (h : Mx n F) : Mx n F := fun i k => h (-k) (-i)
theorem turn_mul (u g h : Mx n F) : turn (mul (mul u g) h) = mul (mul (flat h) (turn g)) (star u) := by
  apply of.injective
  change (of u * of g * of h)ᵀ.submatrix (fun i => -i) Fin.rev =
    (of h)ᵀ.submatrix (fun i => -i) (fun i => -i) * (of g)ᵀ.submatrix (fun i => -i) Fin.rev * (of u)ᵀ.submatrix Fin.rev Fin.rev
  rw [← submatrix_mul _ _ _ _ _ neg_bij, ← submatrix_mul _ _ _ _ _ Fin.rev_bijective, transpose_mul, transpose_mul, Matrix.mul_assoc]
theorem trace_symm (x g : Mx n F) : (of x * of (turn g)).trace = (of g * of (turn x)).trace := by
  simp only [trace, diag, Matrix.mul_apply, of_apply, turn]
  refine Fintype.sum_bijective _ Fin.rev_bijective _ _ fun i => Fintype.sum_bijective _ neg_bij _ _ fun k => ?_
  rw [fin_neg_neg, Fin.rev_rev, mul_comm]
theorem norm_le_turn (g : Mx n F) : ‖g‖ ≤ ‖turn g‖ := (norm_le_iff (norm_nonneg _)).2 fun i k => by
  simpa [turn, fin_neg_neg] using entry_le (turn g) (-k) i.rev
theorem star_one : star (one : Mx n F) = one := by
  ext i k; simp [star, one_apply, eq_comm]
theorem flat_one : flat (one : Mx n F) = one := by
  ext i k; simp [flat, one_apply, neg_bij.1.eq_iff, eq_comm]
theorem norm_star (u : Mx n F) : ‖star u‖ ≤ ‖u‖ := (norm_le_iff (norm_nonneg _)).2 fun _ _ => entry_le u _ _
theorem norm_flat (k : Mx n F) : ‖flat k - one‖ ≤ ‖k - one‖ := by
  rw [← flat_one]
  exact (norm_le_iff (norm_nonneg _)).2 fun _ _ => by rw [flat_one (n := n) (F := F)]; nth_rewrite 1 [← flat_one]; exact entry_le (k - one) _ _
theorem unipotent_star {u : Mx n F} (h : Unipotent u) : Unipotent (star u) := fun i k hk => by
  simpa [star, eq_comm] using h k.rev i.rev (Fin.rev_le_rev.2 hk)
theorem above_star (u : Mx n F) : above (star u) = above u := by
  unfold above
  rw [Finset.sum_comm]
  refine Fintype.sum_bijective _ Fin.rev_bijective _ _ fun i => Fintype.sum_bijective _ Fin.rev_bijective _ _ fun k => ?_
  refine if_congr ?_ rfl rfl
  simp only [Fin.val_rev]; omega
theorem continuous_pair : Continuous fun p : Mx n F × Mx n F => (of p.1 * of (turn p.2)).trace := by
  simp only [trace, diag, Matrix.mul_apply, of_apply, turn]; fun_prop

variable [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ}
theorem transform_move (B : Basic n μ ψ δ) (f : Mx n F → ℂ) {u h : Mx n F} (hd : ‖(of (star u)).det‖ * ‖(of (flat h)).det‖ = 1) (g : Mx n F) :
    transform μ ψ (fun x => f (mul (mul (star u) x) (flat h))) (turn (mul (mul u g) h)) = transform μ ψ f (turn g) := by
  unfold transform
  rw [← B.integral_twoSided hd fun x => f x * ψ (of x * of (turn g)).trace, turn_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [of_mul, ← Matrix.mul_assoc]
  rw [trace_mul_comm _ (of (star u))]
  simp only [← Matrix.mul_assoc]
theorem right_transform (B : Basic n μ ψ δ) (f : Mx n F → ℂ) {h : Mx n F} (hd : (of h).det = 1) :
    right h (transform μ ψ f ∘ turn) = transform μ ψ (right (sharp h) f) ∘ turn := funext fun g => by
  have := transform_move B f (u := one) (h := inv h) (by rw [star_one, show flat (inv h) = sharp h from rfl, det_sharp, hd]; simp) (mul g h)
  simp only [star_one, one_mul, mul_assoc, mul_inv (hd ▸ one_ne_zero : (of h).det ≠ 0), mul_one] at this
  exact this.symm
theorem continuous_transform (H : IsSelfDual μ ψ δ) {f : Mx n F → ℂ} (hf : Integrable f (mat μ n)) : Continuous (transform μ ψ f ∘ turn) := by
  have c := H.continuous.comp (continuous_pair (n := n))
  refine continuous_of_dominated (bound := fun x => ‖f x‖) (fun g => hf.1.mul (c.comp (Continuous.prodMk_left g)).aestronglyMeasurable)
    (fun g => .of_forall fun x => by simp [H.norm]) hf.norm (.of_forall fun x => continuous_const.mul (c.comp (Continuous.prodMk_right x)))
theorem zeta_transform (H : IsSelfDual μ ψ δ) {Φ f : Mx n F → ℂ} (hΦ : Integrable Φ (mat μ n)) (hf : Integrable f (mat μ n)) :
    zeta μ (transform μ ψ Φ ∘ turn) f = zeta μ Φ (transform μ ψ f ∘ turn) := by
  have := H.haarMat n
  have c := H.continuous.comp (continuous_pair (n := n))
  have i : Integrable (Function.uncurry fun x g : Mx n F => Φ x * f g * ψ (of x * of (turn g)).trace) ((mat μ n).prod (mat μ n)) :=
    (hΦ.mul_prod hf).mono ((hΦ.mul_prod hf).1.mul c.aestronglyMeasurable) (.of_forall fun p => by simp [Function.uncurry, H.norm])
  simp only [zeta, transform, Function.comp, ← integral_mul_const, ← integral_const_mul]
  refine Eq.trans ?_ ((integral_integral_swap i).symm.trans ?_) <;> refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
  · ring
  · rw [trace_symm]; ring

variable [IsUltrametricDist F]
theorem norm_unit (B : Basic n μ ψ δ) {k : Mx n F} (h : ‖k - one‖ < 1) (x : Mx n F) : ‖mul k x‖ = ‖x‖ ∧ ‖mul x k‖ = ‖x‖ := by
  have a (k : Mx n F) (h : ‖k - one‖ < 1) : ‖k‖ ≤ 1 := (norm_le_iff zero_le_one).2 fun i l => by
    rw [show k i l = (k - one : Mx n F) i l + (one : Mx n F) i l by simp]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((entry_le _ _ _).trans h.le) ((entry_le _ _ _).trans norm_one_le))
  have b (k : Mx n F) (h : ‖k - one‖ < 1) (x : Mx n F) : ‖mul k x‖ ≤ ‖x‖ ∧ ‖mul x k‖ ≤ ‖x‖ :=
    ⟨(B.norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (a k h)), (B.norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (a k h))⟩
  have d : (of k).det ≠ 0 := by have := (B.unit k h).1; rintro e; simp [e] at this
  have b' := b (inv k) ((B.unit k h).2.trans_lt h)
  refine ⟨(b k h x).1.antisymm ?_, (b k h x).2.antisymm ?_⟩
  · simpa only [← mul_assoc, inv_mul d, one_mul] using (b' (mul k x)).1
  · simpa only [mul_assoc, mul_inv d, mul_one] using (b' (mul x k)).2
theorem exists_set (H : IsSelfDual μ ψ δ) (B : Basic n μ ψ δ) (L R : ℝ) : ∃ Ω : Set (Mx n F), IsCompact Ω ∧ (∀ x, ‖x‖ ≤ R → x ∈ Ω) ∧
    (∀ u x, Unipotent u → ‖u‖ ≤ L → (mul u x ∈ Ω ↔ x ∈ Ω)) ∧ ∀ k x, ‖k - one‖ < 1 → (mul x k ∈ Ω ↔ x ∈ Ω) := by
  obtain ⟨a, ha⟩ := H.exists_large (max 1 L)
  have a1 : 1 ≤ ‖a.val‖ := ((le_max_left _ _).trans_lt ha).le
  let s (x : Mx n F) : Mx n F := fun i k => a.val ^ i.val * x i k
  refine ⟨{x | ‖s x‖ ≤ ‖a.val‖ ^ n * R}, ?_, fun x hx => ?_, fun u x hu hL => ?_, fun k x hk => ?_⟩
  · refine (isCompact_closedBall 0 (‖a.val‖ ^ n * R)).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_
    refine mem_closedBall_zero_iff.2 (le_trans ((norm_le_iff (norm_nonneg _)).2 fun i k => le_trans ?_ (entry_le (s x) i k)) hx)
    simp only [s, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ a1)
  · refine (norm_le_iff (mul_nonneg (by positivity) ((norm_nonneg _).trans hx))).2 fun i k => ?_
    simp only [s, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_right₀ a1 i.2.le) ((entry_le _ _ _).trans hx) (norm_nonneg _) (by positivity)
  · have e : s (mul u x) = mul (fun i k => a.val ^ i.val * u i k / a.val ^ k.val) (s x) := by
      ext i k
      simp only [s, mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by have := a.ne_zero; field_simp
    simp only [Set.mem_ofPred_eq]
    rw [e, (norm_unit B ?_ _).1]
    refine (pi_norm_lt_iff one_pos).2 fun i => (pi_norm_lt_iff one_pos).2 fun k => ?_
    simp only [Pi.sub_apply, one_apply]
    rcases le_or_gt k i with h | h
    · rw [hu i k h]; split_ifs with h' <;> simp [h']
    · rw [if_neg h.ne, sub_zero, norm_div, norm_mul, norm_pow, norm_pow, div_lt_one (by positivity)]
      refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ a1 (show i.val + 1 ≤ k.val from h))
      rw [pow_succ]
      exact mul_lt_mul_of_pos_left ((((entry_le _ _ _).trans hL).trans (le_max_right _ _)).trans_lt ha) (by positivity)
  · have e : s (mul x k) = mul (s x) k := by
      ext i l
      simp only [s, mul_apply, Finset.mul_sum, _root_.mul_assoc]
    simp only [Set.mem_ofPred_eq]
    rw [e, (norm_unit B hk _).2]
theorem exists_cut (H : IsSelfDual μ ψ δ) (B : Basic n μ ψ δ) (L R : ℝ) {t : ℝ} (ht : t < 1) {W : Mx n F → ℂ} (hW : Partial μ ψ⁻¹ L t W) :
    ∃ f, Integrable f (mat μ n) ∧ (∀ x, ‖x‖ ≤ R → f x = W x) ∧ Partial μ ψ L t (transform μ ψ f ∘ turn) := by
  obtain ⟨Ω, c, b, l, r⟩ := exists_set H B L R
  have := H.haarMat n
  have i : Integrable (Ω.indicator W) (mat μ n) := (integrable_indicator_iff c.measurableSet).2 (hW.int.integrableOn_isCompact c)
  refine ⟨_, i, fun x hx => Set.indicator_of_mem (b x hx) _, (continuous_transform H i).locallyIntegrable, fun u g hu hL => ?_, fun k hk g => ?_⟩
  · have := transform_move B (Ω.indicator W) (u := u) (h := one) (by simp [flat_one, (unipotent_star hu).det]) g
    rw [Function.comp_apply, Function.comp_apply, ← this]
    simp only [flat_one, mul_one, transform, ← integral_const_mul, Set.indicator_apply,
      l _ _ (unipotent_star hu) ((norm_star u).trans hL), hW.left _ _ (unipotent_star hu) ((norm_star u).trans hL), above_star]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    split_ifs
    · rw [AddChar.inv_apply, ← _root_.mul_assoc, ← _root_.mul_assoc, ← AddChar.map_add_eq_mul]; simp
    · simp
  · have hk' := (norm_flat k).trans hk
    have := transform_move B (Ω.indicator W) (u := one) (h := k) (by simp [star_one, (B.unit _ (hk'.trans_lt ht)).1]) g
    rw [Function.comp_apply, Function.comp_apply, ← this]
    simp only [star_one, one_mul, transform, Set.indicator_apply, r _ _ (hk'.trans_lt ht), hW.level _ hk']

omit [ProperSpace F] [BorelSpace F] [IsUltrametricDist F] in
theorem rankin_act (j : ℕ) (ν : Mx n F →₀ ℂ) (f : Mx n F → Mx n F) (W : Mx n F → ℂ) (h : ∀ k ∈ ν.support, Integrable (right (f k) W ∘ firstCol n) (vec μ (j + 1))) :
    rankin μ j (act (ν.mapDomain f) W) = ν.sum fun k a => a * rankin μ j (right (f k) W) := by
  simp only [act_mapDomain, rankin, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_finsetSum _ fun k hk => (h k hk).const_mul _

end WeightedShifting.DualTransformRankin
