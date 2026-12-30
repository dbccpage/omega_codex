import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Slopes

noncomputable section

namespace FormsAsCovers.Infinity

open Set Filter Topology Real MeasureTheory Unit

variable {n M : ℕ} {R ρ : ℝ} {x y : Point n} {X : Type} {U : X → Point n → ℝ} {c d : ℂ}

theorem Unit.cellGreen_const_mul (M t) (c : ℝ) (φ : Vec n → ℝ) (x) : cellGreen M t (fun v => c * φ v) x = c * cellGreen M t φ x := by
  simp only [cellGreen, cellIntegrand, cellBall, atomTerm, blur_const_mul, mul_left_comm _ c, tsum_mul_left, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

namespace LeafUnits

theorem mul (h : LeafUnits M U) {c : X → ℝ} (B : ℝ) (b : ∀ x, |c x| ≤ B) : LeafUnits M fun x y => c x * U x y := by
  induction h with
  | const k =>
    obtain ⟨C, k⟩ := k
    exact .const ⟨B * C, fun x => by rw [abs_mul]; exact mul_le_mul (b x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (b x))⟩
  | @cell t φ k =>
    simp only [← cellGreen_const_mul]
    refine .cell t ⟨fun x => (k.bump x).const_mul _, fun x => by rw [integral_const_mul, k.integral, mul_zero], k.radius.imp fun R h x v e => h x v (right_ne_zero_of_mul e), fun i => ?_⟩
    obtain ⟨C, l⟩ := k.deriv i
    refine ⟨B * C, fun x v => ?_⟩
    simp only [← smul_eq_mul (c x)]
    rw [iteratedFDeriv_const_smul_apply' ((k.bump x).1.contDiffAt.of_le (mod_cast le_top)), norm_smul]
    exact mul_le_mul (b x) (l x v) (norm_nonneg _) ((abs_nonneg _).trans (b x))
  | add _ _ p q => simpa only [mul_add] using p.add q

theorem sum {ι : Type} (s : Finset ι) {U : ι → X → Point n → ℝ} (h : ∀ i, LeafUnits M (U i)) : LeafUnits M fun x y => ∑ i ∈ s, U i x y := by
  induction s using Finset.cons_induction with
  | empty => exact .const (c := fun _ => 0) ⟨0, by simp⟩
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem affine {φ : Vec n → ℝ} (h : Bump φ) (z : ∫ v, φ v = 0) (t) (B : X → Vec n ≃ₗ[ℂ] Vec n) (a : X → Vec n) {K : ℝ} (k : 0 ≤ K)
    (l : ∀ x v, ‖B x v‖ ≤ K * ‖v‖ ∧ ‖v‖ ≤ K * ‖B x v‖) (m : ∀ x, ‖a x‖ ≤ R) : LeafUnits M fun x y => cellGreen M t (fun v => φ (v + a x)) (move (B x) y) := by
  simp only [cellGreen_move]
  obtain ⟨S, -, r⟩ := h.exists_radius
  refine .cell t ⟨fun x => (h.shift (a x)).comp ((B x).restrictScalars ℝ).toContinuousLinearEquiv,
    fun x => integral_comp_zero (φ := fun v => φ (v + a x)) (B x) (by rwa [integral_add_right_eq_self]), ⟨K * (S + R), fun x v e => ?_⟩, fun i => ?_⟩
  · grw [(l x v).2, norm_le_add_norm_add (B x v) (a x), r _ e, m]
  obtain ⟨C, b⟩ := h.exists_deriv_le i
  exact ⟨C * K ^ i, fun x => (h.shift (a x)).deriv_comp_le (fun v => by rw [iteratedFDeriv_comp_add_right]; exact b _)
    ((B x).restrictScalars ℝ).toContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearMap.opNorm_le_bound _ k fun v => (l x v).1)⟩

end LeafUnits

namespace Unit

abbrev Coords (n : ℕ) := Mat n × Mat n × Mat n

theorem coords_rescale (h : ‖c * d‖ = 1) (x : Point n) : coords (rescale c d x) = coords x := by
  have c0 : (‖c‖ : ℂ) ≠ 0 := by simpa using left_ne h
  have e (c a b : ℂ) : c * a * star (c * b) = ‖c‖ ^ 2 * (a * star b) := by rw [← Complex.mul_conj']; simp; ring
  replace h : (‖c‖ * ‖d‖ : ℂ) ^ 2 = 1 := by rw [← Complex.ofReal_mul, ← norm_mul, h]; simp
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext i k <;> simp only [coords, rescale, len_smul, Pi.smul_apply, smul_eq_mul, e, Complex.ofReal_mul]
  · field_simp
  · linear_combination x.2.2 i * star (x.2.2 k) * (len x.2.1 : ℂ) ^ 2 * h

theorem eventually_centre (t : Atom n) : ∀ᶠ M in atTop, ∀ φ, centre M t φ = if t = 0 then φ 0 else 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖atomVec t‖] with M l φ
  suffices (∃ s, t + M • s = 0) ↔ t = 0 by simp only [centre, this]
  refine ⟨fun ⟨s, e⟩ => ?_, fun e => ⟨0, by simp [e]⟩⟩
  obtain rfl | ne := eq_or_ne s 0
  · simpa using e
  have := atomVec_cell t s M
  rw [e, atomVec_zero, eq_comm, add_eq_zero_iff_eq_neg] at this
  rw [this, norm_neg, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at l
  nlinarith [one_le_atom ne, M.cast_nonneg (α := ℝ)]

variable [NeZero n]

theorem exists_frame (p : Vec n) : ∃ B : Vec n ≃ₗ[ℂ] Vec n, (∀ v, len (B v) = len v) ∧ B p = (len p : ℂ) • axis n := by
  obtain rfl | ne := eq_or_ne p 0
  · exact ⟨1, fun _ => rfl, by simp [len]⟩
  have z := len_pos ne
  obtain ⟨b, e⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n)) (ι := Fin n) (by simp)
    (v := fun _ => (len p : ℂ)⁻¹ • WithLp.toLp 2 p) (s := {0}) ⟨fun _ => by simp [norm_smul, ← len_eq, abs_of_pos z, z.ne'], Subsingleton.pairwise⟩
  let w := WithLp.linearEquiv 2 ℂ (Vec n)
  refine ⟨w.symm ≪≫ₗ b.repr.toLinearEquiv ≪≫ₗ w, fun v => by rw [len_eq, len_eq]; exact b.repr.norm_map _, ?_⟩
  have : w.symm p = (len p : ℂ) • b 0 := by rw [e 0 rfl, smul_inv_smul₀ (mod_cast z.ne')]; rfl
  change w (b.repr (w.symm p)) = _
  rw [this, map_smul, map_smul, b.repr_self]; rfl

def frame (x : Point n) : Vec n ≃ₗ[ℂ] Vec n := (exists_frame x.2.1).choose

theorem len_frame (x : Point n) (v) : len (frame x v) = len v := (exists_frame x.2.1).choose_spec.1 v

theorem frame_le (x : Point n) (v) : ‖frame x v‖ ≤ (n + 1) * ‖v‖ ∧ ‖v‖ ≤ (n + 1) * ‖frame x v‖ :=
  ⟨(norm_le_len _).trans ((len_frame x v).trans_le (len_le_norm _)), (norm_le_len _).trans ((len_frame x v).ge.trans (len_le_norm _))⟩

def phase (x y : Point n) : ℂ := (Complex.exists_norm_eq_mul_self (frame x y.2.1 0)).choose / len y.2.1

theorem norm_phase (x y : Point n) : ‖phase x y‖ = (len y.2.1)⁻¹ := by
  rw [phase, norm_div, (Complex.exists_norm_eq_mul_self _).choose_spec.1]; simp [len_nonneg]

theorem phase_inv (x : Point n) (h : y.2.1 ≠ 0) : ‖phase x y * (phase x y)⁻¹‖ = 1 := by simp [norm_phase, (len_pos h).ne']

def view (x y : Point n) : Point n := move (frame x) (rescale (phase x y) (phase x y)⁻¹ y)

theorem view_period (x y : Point n) : (view x y).2.1 = phase x y • frame x y.2.1 := (frame x).map_smul _ _

theorem upper_view (x : Point n) (h : y.2.1 ≠ 0) : Upper (view x y).2.1 := by
  rw [view_period]
  refine ⟨by rw [len_smul, norm_phase, len_frame, inv_mul_cancel₀ (len_pos h).ne'], ?_⟩
  rw [Pi.smul_apply, norm_smul, norm_phase, smul_eq_mul, phase, div_mul_eq_mul_div, ← (Complex.exists_norm_eq_mul_self _).choose_spec.2]; push_cast; ring

theorem view_self (h : x.2.1 ≠ 0) : (view x x).2.1 = axis n := by
  obtain ⟨a, b⟩ := upper_view x h
  rw [view_period, frame, (exists_frame x.2.1).choose_spec.2, smul_smul] at a b ⊢
  rw [len_smul, len_axis, mul_one] at a
  rw [Pi.smul_apply, axis_zero, smul_eq_mul, mul_one, a] at b
  simp [b]

theorem normal_view (x : Point n) (h : y ∈ leafPatch n R ρ) : Normal ((n + 1) * R) ρ (view x y) := by
  have z := (norm_nonneg _).trans h.2.1.1
  refine ⟨(h.1.rescale (phase_inv x h.1.p_ne)).move _, ⟨?_, fun v => ?_⟩, upper_view x h.1.p_ne, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have := mulVec_move (frame x) y (Pi.single k 1)
    simp only [Matrix.mulVec_single_one] at this
    rw [show (view x y).1 i k = _ from congrFun this i]
    refine (norm_le_pi_norm _ i).trans ((frame_le _ _).1.trans ?_); gcongr
    exact (pi_norm_le_iff_of_nonneg z).2 fun i => (norm_le_pi_norm (y.1 i) k).trans ((norm_le_pi_norm y.1 i).trans h.2.1.1)
  · rw [view, mulVec_move, mul_comm _ R, mul_assoc]; exact (h.2.1.2 v).trans (mul_le_mul_of_nonneg_left (frame_le _ _).2 z)
  · change ‖_ • y.2.2‖ ≤ _
    rw [norm_smul, norm_inv, norm_phase, inv_inv, mul_comm]; exact h.2.2

theorem lam_view (x : Point n) (h : y.2.1 ≠ 0) (j) : lam j (view x y) = lam j y := by
  rw [lam, logAtom, (upper_view x h).len_eq, show alphaAt (view x y) _ = _ from alphaAt_rescale (phase x y) _ y _, mul_one, norm_mul, norm_inv, norm_phase, inv_inv, mul_comm]; rfl

theorem off_view (j) (x y : Point n) : off j (view x x) (view x y) = frame x (off j x y) := by simp only [off, view, address_move, map_sub]; rfl

theorem Combo.leafUnits {u} {κ : ℝ} (h : Combo (n := n) u κ) (R) : ∀ᶠ M in atTop, ∀ {X : Type} (x : X → Point n), (∀ i, BoundedLabel R (x i)) →
    ∃ U, LeafUnits M U ∧ ∀ i y, Tame y → u M (view (x i) (x i)) (view (x i) y) = U i y + κ * log (len y.2.1) := by
  induction h with
  | zero => exact .of_forall fun M X x _ => ⟨_, .const (c := fun _ => 0) ⟨0, by simp⟩, by simp⟩
  | @cell t φ r =>
    filter_upwards [eventually_centre t, eventually_ne_atTop 0] with M e m X x b
    refine ⟨_, .affine (R := (n + 1) * (n * ‖atomVec t‖ * R)) r.bump r.integral t (fun i => frame (x i)) (fun i => -address (view (x i) (x i)) t) (by positivity) (fun _ => frame_le _) fun i => ?_, fun i y h => ?_⟩
    · rw [norm_neg, view, address_move]; exact (frame_le _ _).1.trans (by gcongr _ * ?_; exact (b i).address_le t)
    have s := r.shift (-address (view (x i) (x i)) t)
    have := (cell_rescale (phase_inv (x i) h.p_ne) ((h.move (frame (x i))).integrable M m t _ s.bump (Regular.integral s))).2
    rw [show rescale _ _ (move (frame (x i)) y) = view (x i) y by simp [view, move, rescale], e, norm_phase, log_inv] at this
    rw [this]; split_ifs with z <;> simp [z]
  | add k _ _ p q =>
    filter_upwards [p, q] with M p q X x b
    obtain ⟨U, p, e⟩ := p x b; obtain ⟨V, q, f⟩ := q x b
    exact ⟨_, p.add (q.mul (c := fun _ => k) _ fun _ => le_rfl), fun i y h => by rw [e i y h, f i y h]; ring⟩

theorem exists_undo (n : ℕ) [NeZero n] : ∃ C ≥ 1, ∀ x : Point n, ∃ L : Coords n →L[ℝ] Coords n, ‖L‖ ≤ C ∧
    ∀ y, y.2.1 ≠ 0 → coords y = L ((view x y).1, herm (view x y).2.1, herm (view x y).2.2) := by
  let L (B : Mat n) : Coords n →L[ℝ] Coords n := ⟨⟨⟨fun z => (fun i k => ∑ a, B i a * z.1 a k, fun i k => ∑ a, ∑ b, B i a * star (B k b) * z.2.1 a b, z.2.2),
    fun _ _ => by ext <;> simp [mul_add, Finset.sum_add_distrib]⟩, fun _ _ => by ext <;> simp [Finset.mul_sum, mul_left_comm]⟩, by fun_prop⟩
  have cont : Continuous L := continuous_clm_apply.2 fun z => by simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]; fun_prop
  obtain ⟨C, le⟩ := (isCompact_closedBall (0 : Mat n) 1).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max 1 C, by simp, fun x => ?_⟩
  let B : Mat n := fun i a => (frame x).symm (Pi.single a 1) i
  have undo (v : Vec n) (i) : ∑ a, B i a * frame x v a = v i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (LinearMap.toMatrix'_mulVec (frame x).symm.toLinearMap (frame x v)) i
  refine ⟨L B, le_max_of_le_right (le _ (mem_closedBall_zero_iff.2 ?_)), fun y h => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (norm_le_pi_norm _ i).trans ((norm_le_len _).trans ?_)
    rw [← len_frame x]; simp [len_eq]
  have l := (upper_view x h).len_eq
  rw [← coords_rescale (phase_inv x h) y, view] at *
  generalize rescale _ _ y = y at l
  replace l : len y.2.1 = 1 := (len_frame _ _).symm.trans l
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i k
  · have := mulVec_move (frame x) y (Pi.single k 1)
    simp only [Matrix.mulVec_single_one] at this
    exact (this ▸ undo ((Matrix.of y.1).col k) i).symm
  · simp only [coords, l, Complex.ofReal_one, one_pow, div_one]
    rw [← undo y.2.1 i, ← undo y.2.1 k, star_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [herm, move]; ring
  · simp [coords, l, L, herm, move]

end Unit

end FormsAsCovers.Infinity
