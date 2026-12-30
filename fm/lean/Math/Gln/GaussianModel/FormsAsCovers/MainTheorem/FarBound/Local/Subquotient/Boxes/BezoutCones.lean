import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Lengths

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule MulOpposite
open Filter (atTop)
open Tiles (Space Grid gauge_sup_le cone)
open scoped ENNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {Γ : Grid K F} {T n : ℕ} {c : F} {κ μ ν ε : ℝ}

variable (Γ T n) in
inductive Columns : F → ℝ → ℝ → Prop
  | zero : Columns 0 0 0
  | add {c κ ν a} {t : ℕ} (e : K) : Columns c κ ν → t ≤ T → a ∈ Γ.sec t n → Columns (c + a * emb K F e) (κ + t * ‖e‖) (ν + ‖e‖)

variable (Γ T n c μ) in
def HasBoundedFibreZeros : Prop := ∃ κ ν, Columns Γ T n c κ ν ∧ ν ≤ 1 ∧ κ + T * (1 - ‖c‖) ≤ μ

theorem Columns.mem (h : Columns Γ T n c κ ν) : c ∈ Γ.sec T n ∧ 0 ≤ κ ∧ 0 ≤ ν := by
  induction h with
  | zero => simp
  | @add _ _ _ _ t e _ l m h =>
  obtain ⟨h, _, _⟩ := h
  exact ⟨add_mem h (smul_mem _ (op e) (by simpa [l] using Γ.mul m (Γ.one (T - t) 0))), by positivity, by positivity⟩

theorem HasBoundedFibreZeros.mem : HasBoundedFibreZeros Γ T n c μ → c ∈ Γ.sec T n ∧ 0 ≤ μ | ⟨_, _, h, _, l⟩ => ⟨h.mem.1, (add_nonneg h.mem.2.1 (mul_nonneg T.cast_nonneg (sub_nonneg.2 (rank_le_one c)))).trans l⟩

variable [Serves K F]

theorem exists_hasBoundedFibreZeros [Algebra ℚ F] (E : Tiles.Free Γ) {J : Submodule Kᵐᵒᵖ F} {V : E.Sub} (n0 : 0 < n)
    (dense : ∀ t τ, (∀ a ∈ J ⊓ Γ.sec (t + 1) (n + 1), τ * a = 0) → E.G (V ⊓ E.row t n) (E.φ τ).ker = 0) (T : ℕ) :
    ∃ c ∈ J, HasBoundedFibreZeros Γ (T + 1) (n + 1) c (E.G.real (E.row T n) V / (n * E.u) + 4) := by
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt one_pos ((T + 1) * T : ℝ)
  have u0 := E.pos
  suffices ∀ t ≤ T, ∃ (f : K), ∃ c ∈ J, ∃ κ, f * f = f ∧ c * emb K F f = c ∧ ‖f‖ ≤ ‖c‖ + t * ε ∧
      Columns Γ (T + 1) (n + 1) c κ ‖f‖ ∧ κ + E.G.real (V ⊓ E.row t n) ⊥ / (n * E.u) ≤ (t + 2) * ‖f‖ + t * ε by
    obtain ⟨f, c, mem, κ, -, -, near, cost, le⟩ := this T le_rfl
    refine ⟨c, mem, _, _, cost, rank_le_one f, ?_⟩
    rw [E.real_eq le_rfl, E.real_row, inf_comm, sub_div, mul_assoc, mul_div_cancel_right₀ _ (by positivity), Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left near T.cast_nonneg, rank_le_one f, norm_nonneg c]
  intro t top
  induction t with
  | zero => exact ⟨0, 0, zero_mem _, 0, by simp, by simp, by simp, by simpa using .zero,
      by simp [Gauge.real, show E.G (V ⊓ E.row 0 n) ⊥ = 0 by simpa [E.vol] using E.G.mono_left (Y := ⊥) (inf_le_right (a := V) (b := E.row 0 n))]⟩
  | succ t h =>
    obtain ⟨f, c, mem, κ, idem, on, near, cost, le⟩ := h (by omega)
    obtain ⟨a, ha⟩ : ∃ a, E.G.real (V ⊓ E.row (t + 1) n) (E.row t n) / (n * E.u) = a := ⟨_, rfl⟩
    have split := ha
    rw [E.real_eq inf_le_right, inf_assoc, inf_of_le_right (E.mono t.le_succ le_rfl), sub_div, sub_eq_iff_eq_add] at split
    simp only [split, Nat.cast_succ]
    obtain small | big := le_or_gt (a - ε) ‖f‖
    · exact ⟨f, c, mem, κ, idem, on, by linarith, cost, by linarith⟩
    have a1 : a ≤ 1 := ha ▸ div_le_one_of_le₀ (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (((E.G.mono_left inf_le_right).trans (E.gauge_row t.le_succ le_rfl).le).trans (by simp [add_mul]))) (by positivity)
    obtain ⟨e, ee, ef, fe, size⟩ : ∃ e : K, e * e = e ∧ e * f = 0 ∧ f * e = 0 ∧ ‖e‖ = a - ε - ‖f‖ := by
      have room : 0 < 1 - ‖f‖ := by linarith
      obtain ⟨e, i, size⟩ := exists_idempotent (R := K) (div_nonneg (sub_nonneg.2 big.le) room.le) (div_le_one_of_le₀ (by linarith) room.le)
      obtain ⟨g, d⟩ := exists_apart_copy e f
      have d' : 1 - f ⫫ g • e := .sub .one d.symm
      exact ⟨(1 - f) * g • e, (IsIdempotentElem.one_sub idem).mul_of_commute d'.commute (by rw [IsIdempotentElem, ← smul_mul', i]), by simp [d.commute.right_comm, sub_mul _ _ f, idem],
        by simp [← mul_assoc, mul_sub, idem], by rw [d'.rank_mul, rank_smul, size, rank_one_sub idem]; field_simp⟩
    obtain ⟨b, m, new⟩ := E.exists_independent (t := t) n0 dense c e (by linarith [on ▸ rank_mul_le_right c (emb K F f), (emb K F).rank_map f]) pos
    have p : (c + b * emb K F e) * emb K F f = c := by simp [add_mul, on, mul_assoc, ← map_mul, ef]
    have q : (c + b * emb K F e) * emb K F e = b * emb K F e := by rw [← on]; simp [add_mul, mul_assoc, ← map_mul, fe, ee]
    refine ⟨f + e, c + b * emb K F e, add_mem mem (smul_mem _ (op e) m.1), _, by simp [mul_add, add_mul, idem, ee, ef, fe], by rw [map_add, mul_add, p, q], ?_,
      rank_add idem ee fe ef ▸ cost.add e (by omega) m.2, by rw [rank_add idem ee fe ef]; push_cast; linarith⟩
    have := (Rk.sup_left ..).ge.trans (Rk.mono_left (Y := ⊥) (sup_le (Tiles.img_le_of_dvd ⟨_, p.symm⟩) (Tiles.img_le_of_dvd ⟨_, q.symm⟩)))
    grw [sup_bot_eq, ← new, Rk_img, Rk_img, ← ENNReal.ofReal_add_le] at this
    replace this : ‖c‖ + _ ≤ ‖c + b * emb K F e‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 this
    linarith [rank_add idem ee fe ef]

theorem coker_le {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (c : Module.End R N) {Z Y : Submodule R N} (l : Z ≤ Y) (fin : G Y ⊥ ≠ ∞) :
    G Y (Z.map c) ≤ G Y Z + G Z (Y.comap c) + G (Z ⊓ c.ker) ⊥ := by
  have sub : (Z ⊓ Y.comap c).map c ≤ Y := map_le_iff_le_comap.2 inf_le_right
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (G.mono_left sub)) ?_
  grw [G.anti_right (X := Y) (map_mono (inf_le_left (a := Z) (b := Y.comap c))), G.add_of_le sub bot_le, G.triangle Y Z ⊥, G.triangle Z (Z ⊓ Y.comap c) ⊥, G.self_inf,
    G.triangle (Z ⊓ _) (Z ⊓ Y.comap c ⊓ c.ker) ⊥, G.self_inf, G.map_bot, G.mono_left (inf_le_inf_right c.ker (inf_le_left (a := Z)))]
  exact le_of_eq (by ring)

variable {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {f s D E : P → ℝ}

omit [Serves K F] in
theorem Bundle.full (B : Bundle S r D₀) (D) : IsFull K B.φ ∅ (B.row D) := fun c _ v m => by
  simpa using B.keeps D (zero_mem _) (show 1 * emb K F c ∈ _ from (S.sec 0).smul_mem (op c) S.one) ⟨v, m, rfl⟩

theorem Bundle.corner (B : Bundle S r D₀) (m : E ∈ S.cone) (l : D ≤ E) (e : K) : B.G ((B.row E).map (B.φ (emb K F e))) (B.row D) ≤ .ofReal ‖e‖ * B.G (B.row E) (B.row D) := by
  have le D : (B.row D).map (B.φ (emb K F e)) ≤ B.row D := map_le_iff_le_comap.2 fun _ => (B.full D).mem e
  have size {D} (l : D ≤ E) : B.G ((B.row D).map (B.φ (emb K F e))) ⊥ = .ofReal ‖e‖ * B.G (B.row D) ⊥ :=
    (ENNReal.toReal_eq_toReal_iff' (B.ne_top m ((le D).trans (B.mono l)) _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (B.ne_top m (B.mono l) _))).1
      (((B.full D).rank_const (B.ne_top m (B.mono l) _) e).trans (by simp [Gauge.real, mul_comm]))
  refine (B.G.anti_right (le D)).trans (ENNReal.le_of_add_le_add_right (B.ne_top m ((le D).trans (B.mono l)) ⊥) ?_)
  rw [B.G.add_of_le (map_mono (B.mono l)) bot_le, size le_rfl, size l, ← mul_add, B.G.add_of_le (B.mono l) bot_le]

variable (Γ s) in
structure Cross.Carries (X : Cross S f) : Prop where
  mem : s ∈ S.cone
  nonneg : 0 ≤ s
  le : s ≤ X.A
  sec (t n : ℕ) : Γ.sec t n ≤ S.sec (t • s + n • f)

variable {X : Cross S f} (h : X.Carries Γ s)
include h

omit [Serves K F] in
theorem Cross.Carries.sec_le (t n) : Γ.sec t n ≤ S.sec ((t + n) • X.A) :=
  (h.sec t n).trans (S.mono (by grw [add_smul, nsmul_le_nsmul_right h.le t, nsmul_le_nsmul_right X.fast.2.2.2 n]))

theorem Cross.Carries.raises (B : Bundle S r D₀) (cols : Columns Γ T n c κ ν) (mem : E ∈ S.cone) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (steps : ∀ t ≤ T, B.G (B.row E) (B.row (E - (t • s + n • f))) ≤ .ofReal (t * x + y)) : B.G (B.row E) ((B.row E).comap (B.φ c)) ≤ .ofReal (κ * x + ν * y) := by
  induction cols with
  | zero => simp [Gauge.eq_zero]
  | @add c κ ν a t e cols l i ih =>
  obtain ⟨-, κ0, ν0⟩ := cols.mem
  have := (B.corner mem (sub_le_self _ (add_nonneg (nsmul_nonneg h.nonneg t) (nsmul_nonneg X.fast.2.2.1 n))) e).trans (mul_le_mul' le_rfl (steps t l))
  rw [B.G.map_left] at this
  refine (B.G.anti_right fun v o => ?_).trans ((B.G.inf_le_add ..).trans ((add_le_add ih this).trans_eq ?_))
  · rw [mem_comap, map_add, map_mul]
    exact add_mem o.1 (B.congr (by module) (B.keeps _ (add_mem (nsmul_mem h.mem t) (nsmul_mem X.fast.1 n)) (h.sec _ _ i) ⟨_, o.2, rfl⟩))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

omit [Serves K F] in
theorem Cross.Carries.eventually_far (mem : D ∈ S.cone) (pos : 0 < ε) (T n : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ B : Bundle S r D₀, ∃ a i : ℕ, ∀ t ≤ T, letI E := D + a • s + i • f + m • f
    B.G (B.row E) (B.row (E - (t • s + n • f))) ≤ .ofReal (t * ((S.dot s f + ε) * (m * B.u)) + ε * (m * B.u)) := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (S.dot s f)
  obtain ⟨c, rows⟩ := X.exists_rows r D₀ δ0; have s0 := S.nonneg h.mem X.fast.1; have D0 := S.nonneg mem X.fast.1
  obtain ⟨J, big⟩ := (eventually_linear small (δ * S.dot D f + |c| + ε * (T + 1))).exists
  let E (p : ℕ × ℕ) := D + p.1 • s + (p.2 * n) • f
  have cone p : E p ∈ S.cone := add_mem (add_mem mem (nsmul_mem h.mem _)) (nsmul_mem X.fast.1 _)
  have mono {p q : ℕ × ℕ} (l : p ≤ q) : E p ≤ E q := add_le_add (add_le_add_right (nsmul_le_nsmul_left h.nonneg l.1) _) (nsmul_le_nsmul_left X.fast.2.2.1 (Nat.mul_le_mul_right _ l.2))
  filter_upwards [(Set.finite_Iic (J, J)).eventually_all.2 fun p l => rows (cone _) (cone p) (mono l), Filter.eventually_gt_atTop 0] with m rows m0 B
  have u0 := B.pos; let v p := (B.G (B.row (E p + m • f)) ⊥).toReal
  have fin p := B.ne_top (add_mem (cone p) (nsmul_mem X.fast.1 m)) le_rfl
  have gap {p q x} (l : p ≤ q) (x0 : 0 ≤ x) : B.G (B.row (E q + m • f)) (B.row (E p + m • f)) ≤ .ofReal x ↔ v q ≤ x + v p := by
    rw [ENNReal.le_ofReal_iff_toReal_le (fin _ _) x0, ← add_le_add_iff_right (v p), ← ENNReal.toReal_add (fin _ _) (fin _ _), B.G.add_of_le (B.mono (add_le_add_left (mono l) _)) bot_le]
  obtain ⟨⟨a, i⟩, le, best⟩ := (Set.Iic (J, J)).exists_min_image (fun p => v p - (p.1 * (S.dot s f + ε) + p.2 * ε) * (m * B.u)) (Set.finite_Iic _) Set.nonempty_Iic
  have top := (gap (x := ((J - a) * S.dot s f + δ * (S.dot D f + J * S.dot s f) + |c|) * (m * B.u)) le (by have : (0 : ℝ) ≤ J - a := sub_nonneg.2 (mod_cast le.1); positivity)).1 <|
    (rows _ le B).1.trans (by gcongr .ofReal (?_ * _); simp [E, X.null, -nsmul_eq_mul, nsmul_eq_mul _ (S.dot s f)]; linarith [le_abs_self c])
  have far : J + (T + 1) ≤ a + i := Nat.cast_le (α := ℝ).1 <| le_of_mul_le_mul_left (a := ε * (m * B.u))
    (by push_cast; linear_combination top + best (J, J) Set.self_mem_Iic + m * B.u * big) (by positivity)
  have := le.1; have := le.2
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < i by omega)
  refine ⟨a, (i + 1) * n, fun t l => ?_⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ a by omega)
  have less : (a, i) ≤ (t + a, i + 1) := by simp
  refine (B.G.anti_right (B.congr (by simp only [E]; module))).trans ((gap less (by positivity)).2 ?_)
  have := best _ (less.trans le); push_cast at this; linarith only [this]

omit h in
theorem Bundle.saturation (B : Bundle S r D₀) (mem : E ∈ S.cone) (c) :
    B.G (B.row E ⊓ (B.φ c).range) ((B.row E).map (B.φ c)) ≤ B.G (B.row E) ((B.row E).comap (B.φ c)) := by
  obtain ⟨t, e⟩ := OpField.regular c; have fin := B.ne_top mem le_rfl
  have sum := congrArg ENNReal.toReal (B.G.map_add_ker (f := B.φ c) (B.row E))
  have image := (B.G.map_left (f := B.φ c) (B.row E) ⊥).trans_ne (fin _)
  have le : B.G (B.row E ⊓ (B.φ c).range) ⊥ ≤ B.G ((B.row E).map (B.φ c)) ⊥ := by
    refine (B.G.mono_left (inf_le_inf_left _ (LinearMap.range_le_ker_iff.2 (show B.φ (1 - c * t) * B.φ c = 0 by rw [← map_mul, one_sub_mul, e, sub_self, map_zero])))).trans
      ((ENNReal.toReal_le_toReal (B.ne_top mem inf_le_left _) image).1 ?_)
    rw [ENNReal.toReal_add image (B.ne_top mem inf_le_left _)] at sum
    have rank := norm_sub_norm_le 1 (c * t); grw [OpField.norm_one, OpField.rank_mul_le_left c t] at rank
    linarith! [(B.full E).ker_le (fin _) c, (B.full E).ker_le (fin _) (1 - c * t), mul_le_mul_of_nonneg_left rank (B.G (B.row E) ⊥).toReal_nonneg]
  refine ENNReal.le_of_add_le_add_right image ((B.G.swap bot_le bot_le).trans_le (add_le_add ?_ le))
  rw [B.G.map_left]; exact B.G.anti_right fun v m => ⟨m, v, rfl⟩

omit h [Serves K F] in
theorem Cross.cone_le (B : Bundle S r D₀) {G} (flat : G - D ∈ X.flat) (mem : D ∈ S.cone) {k m t : ℕ} (low : X.poles r k + m • f + D ≤ E) (high : E ≤ t • X.A + D) :
    cone B.G (B.φ c) (X.hi B G) (X.lo B k m G) ≤ B.G (B.row (X.poles r k + m • f + D)) (B.row (X.poles r k + m • f + (D - k • X.U)) ⊔ (B.φ c).range) +
      B.G (B.row E ⊓ (B.φ c).range) ((B.row E).map (B.φ c)) := by
  let C := B.shift mem
  have eq (G) : X.hi B G = X.hi C (G - D) := iSup_congr fun _ => congrArg B.row (by module)
  rw [lo, eq, eq, eq, sub_right_comm G _ D, sub_right_comm G _ D]
  refine (twist_le C (((C.natural_loc _).map c).sup (X.natural_lo C)) (fun _ n => sup_le_sup (map_mono (C.loc_le _ n)) (X.lo_le_lo C n)) (fun _ => le_sup_right) flat).trans
    ((C.G.mono_left (layer_spans C k m)).trans ((gauge_sup_le le_sup_right).trans ((B.G.triangle ..).trans (add_le_add (B.G.self_inf ..).le ?_))))
  change B.G (B.row (X.poles r k + m • f + D) ⊓ _) _ ≤ _
  rw [inf_comm, sup_inf_assoc_of_le _ (B.mono (add_le_add_right (sub_le_self _ (nsmul_nonneg X.U_nonneg k)) _)), sup_comm, inf_comm]
  refine (gauge_sup_le (le_sup_of_le_right (le_sup_of_le_left (le_iSup_of_le t (B.mono ?_))))).trans
    (B.G.mono (inf_le_inf_right _ (B.mono low)) (le_sup_of_le_left (map_mono (le_iSup_of_le t (B.mono (by rwa [zero_add]))))))
  grw [← add_sub_assoc, low, high]; exact le_of_eq (by module)

theorem Cross.Carries.eventually_cone (k : ℕ) (pos : 0 < ε) : ∀ᶠ T in atTop, ∀ n, ∀ᶠ m : ℕ in atTop, ∀ B : Bundle S r D₀, ∀ G ∈ X.flat, ∀ ⦃c μ⦄, HasBoundedFibreZeros Γ T n c μ →
    cone B.G (B.φ c) (X.hi B G) (X.lo B k m G) ≤ .ofReal ((μ * (S.dot s f + ε) + 2 * ε) * (m * B.u)) := by
  have mf := X.fast.1; have s0 := S.nonneg h.mem mf; have a0 := S.nonneg X.mem mf
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (add_pos_of_nonneg_of_pos s0 pos)).eventually_ge_atTop (k * S.dot X.A f + ε)] with T big n
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (k * S.dot X.A f)
  obtain ⟨e, rows⟩ := X.exists_rows r D₀ δ0
  obtain ⟨N, N0, many⟩ := ((Filter.eventually_gt_atTop 0).and (eventually_linear small ((1 + δ) * (S.dot (X.poles r k) f + T * S.dot s f) + e))).exists
  let D (i : ℕ) := (N * k) • X.A - (i * k) • X.U
  have mem {i} (l : i ≤ N) : D i ∈ S.cone := ((X.band.smul _).mono (Nat.mul_le_mul_right _ l)).2
  have first {i} (l : i ≤ N) := add_mem (X.poles_mem (r := r) (n := k)) (mem l); have step := add_mem (nsmul_mem h.mem T) (nsmul_mem mf n)
  have more := le_add_of_nonneg_right (a := X.poles r k + D 0) (add_nonneg (nsmul_nonneg h.nonneg T) (nsmul_nonneg X.fast.2.2.1 n))
  filter_upwards [(Set.finite_Iic N).eventually_all.2 fun i l => h.eventually_far (r := r) (D₀ := D₀) (first l) pos T n, rows (add_mem (first N.zero_le) step) (first N.zero_le) more]
    with m far rows B G flat c μ ⟨κ, ν, cols, one, le⟩
  obtain ⟨⟨-, κ0, ν0⟩, gap, size⟩ := And.intro cols.mem (rows B); have u0 := B.pos; have rest := sub_nonneg.2 (rank_le_one c)
  let Z (i : ℕ) := B.row (X.poles r k + m • f + D i); have p0 := S.nonneg (X.poles_mem (r := r) (n := k)) mf
  have sum : ∑ i ∈ .range N, B.G (Z i ⊔ (B.φ c).range) (Z (i + 1) ⊔ (B.φ c).range) ≤ ∑ _ ∈ .range N, .ofReal ((ε + (k * S.dot X.A f + ε) * (1 - ‖c‖)) * (m * B.u)) := by
    have fin := add_mem (first N.zero_le) (nsmul_mem mf m); replace more := B.mono (add_le_add_left more (m • f))
    have ker : B.G (B.row (X.poles r k + D 0 + m • f) ⊓ (B.φ c).ker) ⊥ ≤ .ofReal (N * (k * S.dot X.A f + ε) * (m * B.u) * (1 - ‖c‖)) := by
      refine (ENNReal.le_ofReal_iff_toReal_le (B.ne_top fin inf_le_left _) (by positivity)).2 (((B.full _).ker_le (B.ne_top fin le_rfl _) c).trans
        (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) ((B.G.mono_left more).trans (size.trans ?_))) rest))
      gcongr .ofReal (?_ * _); simp [D, X.null, -nsmul_eq_mul, nsmul_eq_mul _ (S.dot _ f)]; linarith only [many]
    replace gap := gap.trans (b := _) (c := .ofReal (N * ε * (m * B.u))) (by gcongr .ofReal (?_ * _); simp [D, X.null, -nsmul_eq_mul, nsmul_eq_mul _ (S.dot _ f)]; linarith only [many, p0])
    rw [B.G.sum_chain (X := (Z · ⊔ (B.φ c).range)) fun _ _ l => sup_le_sup_right (B.mono (add_le_add_right (sub_le_sub_left (nsmul_le_nsmul_left X.U_nonneg (by gcongr)) _) _)) _]
    refine (gauge_sup_le le_sup_right).trans ((B.G.mono ((B.congr (add_right_comm ..)).trans more) (le_sup_of_le_right LinearMap.map_le_range)).trans
      ((coker_le B.G (B.φ c) more (ne_top_of_le_ne_top ENNReal.ofReal_ne_top size)).trans ?_))
    grw [gap, ker, B.G.eq_zero (map_le_iff_le_comap.1 ((B.keeps _ step (h.sec _ _ cols.mem.1)).trans (B.congr (add_right_comm ..)))), add_zero,
      ← ENNReal.ofReal_add (by positivity) (by positivity), Finset.sum_const, ← ENNReal.ofReal_nsmul, Finset.card_range]
    exact le_of_eq (congrArg _ (by ring))
  obtain ⟨j, l, best⟩ := ENNReal.exists_le_of_sum_le (Finset.nonempty_range_iff.2 N0.ne') sum
  replace l := (Finset.mem_range.1 l).le
  obtain ⟨a, i, steps⟩ := far j l B
  have top := add_mem (add_mem (add_mem (first l) (nsmul_mem h.mem a)) (nsmul_mem mf i)) (nsmul_mem mf m)
  refine (Cross.cone_le B (sub_mem flat (sub_mem (nsmul_mem (show X.A ∈ X.flat from ⟨1, by simpa using add_mem X.mem X.mem, by simp⟩) _) (nsmul_mem (show X.U ∈ X.flat from ⟨1, X.band⟩) _)))
    (mem l) (t := (r + 1) ^ 2 * (k + 1 + 1) + a + i + m) ?_ ?_).trans ((add_le_add
    ((B.G.mono le_sup_left (sup_le_sup_right (B.congr (by simp only [D]; module)) _)).trans best) ((B.saturation top c).trans (h.raises B cols top (by positivity) (by positivity) steps))).trans ?_)
  · grw [← nsmul_nonneg h.nonneg a, ← nsmul_nonneg X.fast.2.2.1 i]; exact le_of_eq (by module)
  · grw [nsmul_le_nsmul_right h.le a, nsmul_le_nsmul_right X.fast.2.2.2 m, nsmul_le_nsmul_right X.fast.2.2.2 i, Cross.poles]; exact le_of_eq (by module)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linear_combination m * B.u * ((1 - ‖c‖) * big + (S.dot s f + ε) * le + ε * one))

end FormsAsCovers.Summit.Far.Boxes
