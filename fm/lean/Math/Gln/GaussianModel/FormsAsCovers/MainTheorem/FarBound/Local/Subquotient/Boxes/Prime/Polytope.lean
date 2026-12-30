import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.FlatBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.GlobalUnit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Legs

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Real Filter Grand Set NumberField FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders FormsAsCovers.Infinity.Pole
open IsDedekindDomain (HeightOneSpectrum)

variable {P : Type} {n m : ℕ} {ψ : ℝ → ℝ} {V : P → ℝ} {δ ε : ℝ}

theorem exists_greatest {c : P → Chain n} {u} (h : Exact.IsBasePolytope c 0 u) :
    ∃ (I : Type) (_ : Finite I) (g : I → Test (Fin n) ℝ), ∀ p, (∀ i, (c p).G (g i) ≤ u p) ∧ ∃ i, (c p).G (g i) = u p := by
  induction h with
  | unit f => exact ⟨Unit, inferInstance, fun _ => f, by simp⟩
  | line t => exact ⟨Unit, inferInstance, 0, by simp⟩
  | @smul _ t pos _ h => obtain ⟨I, _, g, h⟩ := h; exact ⟨I, ‹_›, t • g, fun p => ⟨fun i => by simpa using mul_le_mul_of_nonneg_left ((h p).1 i) pos, (h p).2.imp fun _ e => by simp [e]⟩⟩
  | add _ _ a b =>
    obtain ⟨⟨I, _, f, a⟩, J, _, g, b⟩ := And.intro a b
    exact ⟨I × J, inferInstance, fun x => f x.1 + g x.2, fun p => ⟨fun x => by simpa using add_le_add ((a p).1 x.1) ((b p).1 x.2),
      let ⟨⟨i, x⟩, j, y⟩ := And.intro (a p).2 (b p).2; ⟨(i, j), by simp [x, y]⟩⟩⟩
  | @sup u v _ _ a b =>
    obtain ⟨⟨I, _, f, a⟩, J, _, g, b⟩ := And.intro a b
    exact ⟨I ⊕ J, inferInstance, Sum.elim f g, fun p => ⟨Sum.forall.2 ⟨(le_max_of_le_left <| (a p).1 ·), (le_max_of_le_right <| (b p).1 ·)⟩,
      Sum.exists.2 ((max_choice (u p) (v p)).imp (fun e => (a p).2.imp fun _ k => k.trans e.symm) fun e => (b p).2.imp fun _ k => k.trans e.symm)⟩⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n]

section
variable [RankOne n] {c : Chain n}

variable (n m) in
def margin : Test (Fin n) ℝ := (thetaUnit n 0).val + (Chain.shrink m (Chain.origin n) + (Chain.shrink m (Chain.origin n)).mirror)

theorem margin_eq (z : IsFinite c) : c.G (margin n m) = c.val (thetaUnit n 0) + (c.zp m + c.mirror.zp m) := by
  rw [zp_eq_anomaly_of_z_eq_zero z.1, zp_eq_anomaly_of_z_eq_zero z.2, margin, map_add, map_add, ← Chain.mirror_G]; rfl

theorem theta_nonneg (two : n ≤ 2) (fixed : c.IsFixed) (z : IsFinite c) : 0 ≤ c.val (thetaUnit n 0) :=
  (hasSum_thetaUnit fixed z 0).nonneg fun _ => mul_nonneg (graph_nonneg ..) (profile_pos two _).le

theorem exists_multiple {v} (m0 : m ≠ 0) (l : FinitePlace.mk v (m : Fld n) < 1) : ∃ r > (0 : ℝ), ∀ ⦃c : Chain n⦄, c.IsFixed → r * c.zFin v ≤ c.zp m ∧ (0 < c.zFin v → c.zp m = r * c.zFin v) :=
  ⟨_, neg_pos.2 (log_neg (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 m0)) l), fun c fixed =>
    have eq (pos : 0 < c.zFin v) : c.zp m = -log (FinitePlace.mk v (m : Fld n)) * c.zFin v := by
      rw [Horoball.primeOrder_eq_neg_mul_log fixed (FormsAsCovers.Blur.Hodge.of_zFin_pos pos).1 m0, (FormsAsCovers.Blur.Hodge.of_zFin_pos pos).2]; ring
    ⟨(c.zFin_nonneg v).eq_or_lt.elim (fun e => by rw [← e, mul_zero]; exact c.fibreWeight_nonneg m) (eq · |>.ge), eq⟩⟩

theorem exists_legUnit (v) : ∃ a, ∀ ⦃c : Chain n⦄, c.IsFixed → c.z = 0 → c.G a = c.zFin v := by
  obtain ⟨_, b, -, -, -, h⟩ := exists_generator (n := n) (v := v)
  exact ⟨(step v)⁻¹ • _, fun c fixed z => (map_smul ..).trans ((congrArg _ (h fixed z)).trans (by simp [mul_comm, (step_pos (v := v)).ne']))⟩

theorem eventually_ratio (cont : Continuous ψ) (compact : HasCompactSupport ψ) (v) (pos : 0 < δ) : ∀ᶠ R : ℝ in atTop, ∀ ⦃c : Chain n⦄ ⦃W⦄, c.IsFixed → 0 < c.zFin v →
    HasSum (fun σ => graph c σ * ψ σ) W → δ * (c.zFin v + c.fieldMirror.zFin v) ≤ W → c.zFin v ≤ R * c.fieldMirror.zFin v ∧ c.fieldMirror.zFin v ≤ R * c.zFin v := by
  obtain ⟨⟨A, bounded⟩, B, near⟩ := And.intro ((cont.mul (by fun_prop : Continuous (exp |·|))).bounded_above_of_compact_support compact.mul_right) compact.bddAbove
  obtain ⟨⟨C, single⟩, E, E1, meet⟩ := And.intro (Wild.eventually_single n ((norm_nonneg _).trans (bounded 0))).exists (Period.Plain.exists_meet (m := n) cont compact v)
  have ℓ := step_pos (v := v)
  filter_upwards [eventually_ge_atTop (E * step v / min (step v) δ), eventually_ge_atTop (C * step v / δ), eventually_ge_atTop (exp B)] with R a b e c W fixed z sum le
  have legs := And.intro (mul_pos pos z) (mul_nonneg pos.le (c.fieldMirror.zFin_nonneg v))
  have low : min (step v) δ * c.zFin v ≤ c.fieldMirror.zFin v * (E * step v) := (min_mul_of_nonneg _ _ z.le).trans_le
    ((min_le_min (mul_comm ..).le (le_trans (by linarith) sum.tsum_eq.ge)).trans ((meet c fixed).trans_eq (mul_left_comm ..)))
  have z' : 0 < c.fieldMirror.zFin v := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) low) (by positivity)
  refine ⟨by grw [← a, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith, ?_⟩
  obtain out | on := eq_or_ne (ψ (log (c.fieldMirror.zFin v / c.zFin v))) 0
  · have := le_of_abs_le (single fixed z z' sum fun σ => by rw [exp_neg, le_mul_inv_iff₀ (exp_pos _)]; simpa using bounded σ)
    rw [out] at this; grw [← b, div_mul_eq_mul_div, le_div_iff₀ pos]; linarith
  exact (div_le_iff₀ z).1 (((log_le_iff_le_exp (div_pos z' z)).1 (near (subset_tsupport _ on))).trans e)

end

def level (c : P → Chain (base n)) (V : P → ℝ) (m : ℕ) (ε : ℝ) : P → ℝ := V - (ε • fun p => (c p).G (margin _ m))⁺

structure IsNode {B J : Type} (c : P → Chain (base n)) (v : B → HeightOneSpectrum (𝓞 (Fld (base n)))) (V W : P → ℝ) (w : B → J → Exponent (base n)) : Prop where
  inside (b : B) ⦃p : P⦄ : (∀ j, 0 < (c p).val (w b j)) → IsFinite (c p) ∧ (∃ j, (c p).val (w b j) ≤ V p) ∧ ∃ j, (c p).val (w b j) ≤ (c p).zFin (v b)
  ratio : ∃ R, ∀ b p, (∀ j, 0 < (c p).val (w b j)) → IsFinite (c p) →
    (c p).zFin (v b) ≤ R * (c p).fieldMirror.zFin (v b) ∧ (c p).fieldMirror.zFin (v b) ≤ R * (c p).zFin (v b)
  cuts : ∀ᶠ k : ℝ in atTop, ∀ a b p, 0 < W p → 0 < (c p).zFin (v a) → ∀ j, (c p).zFin (v b) ≤ k * (c p).val (w b j)

variable [Limit.Divisors P] (two : fdeg n = 2) {N o : ℕ} {r η : ℝ} {pr : P → Pair n} {A : Exact.TubeFamily N pr r} (band : A.IsBand o ψ V) (bell : Near.IsBell η ψ)
include band

theorem finite_of_pos {v p} (on : 0 < V p) (pos : 0 < (pr p).det.zFin v) : IsFinite (pr p).det ∧ ∃ W ≥ V p, HasSum (fun σ => graph (pr p).det σ * ψ σ) W := by
  have z := sharp_of_pos pos; have legs := legs_det (pr p)
  have z' := legs.2.trans ((band.legs p on).1 (legs.1.symm.trans z))
  exact ⟨⟨z, z'⟩, _, by rw [z, z']; dsimp; linarith [(pr p).det.fibreWeight_nonneg N, (pr p).det.fibreWeight_nonneg A.d], (band.strict.order.choose_spec.2 p).finite ⟨z, z'⟩⟩

include two bell in
set_option maxHeartbeats 800000 in
theorem exists_node (large : BoundsNodes n o) {B : Type} [Finite B] {v : B → _} (m0 : m ≠ 0) (divides : ∀ b, FinitePlace.mk (v b) (m : Fld (base n)) < 1) (ε0 : 0 ≤ ε) (less : ε < δ) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (w : B → J → _), letI c := (pr · |>.det); IsNode c v (level c V m ε) (level c V m δ) w := by
  obtain ⟨δ, δ0, rfl⟩ : ∃ t > 0, δ = ε + 3 * t := ⟨(δ - ε) / 3, by linarith, by ring⟩
  have fixed p := (pr p).det_fixed; have τ0 {p} := theta_nonneg (c := (pr p).det) (show base n = 2 from two).le (fixed p)
  choose x x0 multiple using fun b => exists_multiple m0 (divides b)
  choose a leg using (exists_legUnit <| v ·)
  have other b p : x b * (pr p).det.fieldMirror.zFin (v b) ≤ (pr p).det.mirror.zp m := by simpa using (multiple b (fixed p).isFixed_fieldMirror).1
  have leg' b {p} (z : IsFinite (pr p).det) : (pr p).det.G (a b).realPartFourierTransform = _ := (Chain.fieldMirror_G ..).symm.trans (leg b (fixed p).isFixed_fieldMirror (by simpa using z.2))
  obtain ⟨R, R1, ratio⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun b => eventually_ratio bell.smooth.continuous bell.compact (v b) (mul_pos δ0 (x0 b)))).exists
  choose C C0 large using fun b => large (v b) (log (2 * R))
  obtain ⟨D, D0, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun b => eventually_ge_atTop (C b * (1 + (x b)⁻¹)))).exists
  obtain ⟨u, polytope, near⟩ := band.own.near (δ / D) (by positivity)
  obtain ⟨I, _, g, top⟩ := exists_greatest polytope
  obtain ⟨_, _, _, exponent⟩ := Limit.Build.exists_exponent (HasField.pos (base n)).ne' 0
  choose E _ val using exponent
  refine ⟨Fin 5 ⊕ I, .ofFinite _, inferInstance, fun b => E ∘ Sum.elim ![Chain.shrink m (Chain.origin _), (Chain.shrink m (Chain.origin _)).mirror, a b,
    (2 * R) • (a b).realPartFourierTransform - a b, (2 * R) • a b - (a b).realPartFourierTransform] (-g · - (ε + δ) • margin _ m), fun b p => ?_, ⟨2 * R, fun b p => ?_⟩, ?_⟩ <;>
    simp only [Function.comp, ← val, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true,
      map_sub, map_neg, map_smul, smul_eq_mul, ← Chain.mirror_G]
  · rintro ⟨⟨first, second, z, i, j⟩, -⟩
    replace first : 0 < (pr p).det.zp m := lt_max_of_lt_left first; replace second : 0 < (pr p).det.mirror.zp m := lt_max_of_lt_left second
    have off {c : Chain (base n)} (h : 0 < c.zp m) : c.z = 0 := c.z_nonneg.eq_of_not_lt' fun z => h.ne' (c.zp_eq_zero_of_z_pos z m)
    have fin : IsFinite (pr p).det := ⟨off first, off second⟩
    simp only [leg' b fin, leg b (fixed p) fin.1] at z i j
    have z' : 0 < (pr p).det.fieldMirror.zFin (v b) := pos_of_mul_pos_right (a := 2 * R) (by linarith) (by positivity)
    have T0 : x b * (pr p).det.zFin (v b) ≤ (pr p).det.G (margin _ m) := by linarith [margin_eq (m := m) fin, τ0 fin, (multiple b (fixed p)).1]
    have T := (mul_pos (x0 b) z).trans_le T0; have := C0 b
    have close := near p (D * (pr p).det.G (margin _ m)) (by positivity) <| (large b (fixed p) z z' (abs_le'.2
      ⟨log_le_log (by positivity) ((div_le_iff₀ z).2 (by linarith)), by rw [← log_inv, inv_div]; exact log_le_log (by positivity) ((div_le_iff₀ z').2 (by linarith))⟩) first second).mono
        (by grw [add_right_comm, ← margin_eq fin, (le_inv_mul_iff₀ (x0 b)).2 T0, ← big b]; linarith)
    rw [Pi.zero_apply, abs_zero, add_zero, ← mul_assoc, div_mul_cancel₀ _ D0.ne', Pi.neg_apply] at close
    exact ⟨fin, .inr ((top p).2.imp fun _ e => by dsimp [level]; rw [posPart_eq_self.2 (mul_nonneg ε0 T.le)]; linarith [le_of_abs_le close]), .inl ⟨2, (leg b (fixed p) fin.1).le⟩⟩
  · rintro ⟨⟨-, -, -, i, j⟩, -⟩ fin; rw [leg' b fin, leg b (fixed p) fin.1] at i j; exact ⟨(sub_pos.1 i).le, (sub_pos.1 j).le⟩
  filter_upwards [eventually_ge_atTop 1, eventually_all.2 fun b => (eventually_ge_atTop (R / x b)).and (eventually_ge_atTop (1 / (δ * x b)))] with k k1 more e b p on pos
  obtain ⟨deep, on⟩ := max_lt_iff.1 (sub_pos.1 on)
  obtain ⟨fin, W, le, sum⟩ := finite_of_pos band on pos
  have z b := (pr p).det.zFin_nonneg (v b); have z' b := (pr p).det.fieldMirror.zFin_nonneg (v b)
  have T b : x b * ((pr p).det.zFin (v b) + (pr p).det.fieldMirror.zFin (v b)) ≤ (pr p).det.G (margin _ m) := by
    linarith [margin_eq (m := m) fin, τ0 fin, (multiple b (fixed p)).1, other b p]
  have T0 := (mul_nonneg (x0 b).le (add_nonneg (z b) (z' b))).trans (T b)
  replace deep : (ε + 3 * δ) * (pr p).det.G (margin _ m) < V p := deep
  replace ratio := ratio e (fixed p) pos sum (by linarith [mul_le_mul_of_nonneg_left (T e) δ0.le, mul_nonneg ε0 T0, mul_nonneg δ0.le T0])
  have pos' := pos_of_mul_pos_right (pos.trans_le ratio.1) (by positivity)
  have close := near p (D * (pr p).det.G (margin _ m)) (by positivity) <| (large e (fixed p) pos pos' (abs_le'.2
    ⟨log_le_log (by positivity) ((div_le_iff₀ pos).2 (by linarith)), by rw [← log_inv, inv_div]; exact log_le_log (by positivity) ((div_le_iff₀ pos').2 (by linarith))⟩)
      ((mul_pos (x0 e) pos).trans_le (multiple e (fixed p)).1) ((mul_pos (x0 e) pos').trans_le (other e p))).mono (by
        have := C0 e; grw [add_right_comm, ← margin_eq fin, (le_add_of_nonneg_right (z' e)).trans ((le_inv_mul_iff₀ (x0 e)).2 (T e)), ← big e]; linarith)
  rw [Pi.zero_apply, abs_zero, add_zero, ← mul_assoc, div_mul_cancel₀ _ D0.ne', Pi.neg_apply] at close
  obtain ⟨i, j⟩ : (pr p).det.zFin (v b) ≤ R * (pr p).det.fieldMirror.zFin (v b) ∧ (pr p).det.fieldMirror.zFin (v b) ≤ R * (pr p).det.zFin (v b) := by
    obtain eq | ne := eq_or_ne (v b) (v e)
    · rwa [eq]
    have off {c : Chain (base n)} (h : 0 < c.zFin (v e)) : c.zFin (v b) = 0 := ite_eq_right (by rwa [(FormsAsCovers.Blur.Hodge.of_zFin_pos h).2])
    simp [off pos, off pos']
  have := x0 b; have := z b; have := z' b
  simp only [leg' b fin, leg b (fixed p) fin.1]
  have one {y} (l : (pr p).det.zFin (v b) ≤ y) : (pr p).det.zFin (v b) ≤ k * y := by grw [← l, ← k1, one_mul]
  refine ⟨⟨?_, ?_, one le_rfl, one (by linarith), one (by linarith [le_mul_of_one_le_left (z b) R1])⟩, fun i => ?_⟩
  · grw [← Chain.anomaly, ← zp_eq_anomaly_of_z_eq_zero fin.1, ← (multiple b (fixed p)).1, ← (more b).1, ← R1]; exact le_of_eq (by field_simp)
  · grw [← Chain.anomaly, ← zp_eq_anomaly_of_z_eq_zero fin.2, ← other b p, ← (more b).1, i]; exact le_of_eq (by field_simp)
  grw [← show δ * (x b * (pr p).det.zFin (v b)) ≤ -(pr p).det.G (g i) - _ from (mul_le_mul_of_nonneg_left (le_trans (by gcongr; simpa) (T b)) δ0.le).trans
    (by linarith [(top p).1 i, (abs_le.1 close).1] : _ ≤ -(pr p).det.G (g i) - (ε + δ) * (pr p).det.G (margin _ m)), ← (more b).2]
  exact le_of_eq (by field_simp)

end FormsAsCovers.Summit.Far.Boxes
