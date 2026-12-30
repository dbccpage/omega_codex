import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Bundle

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule Topology
open Filter (atTop Tendsto)
open Tiles (Space gauge_sup_le)
open Tiles.Space (gc mul_mono mul_map)
open scoped ENNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Offset} {D₁ : S.Excess} {f D E G U V : P → ℝ} {𝓐 : Set F} {b m n t : ℕ} {ε : ℝ}

def Chart.degrees (C : Chart S) : Degrees K F where
  sec c := S.sec (c • C.A)
  const c a := by simpa using! (S.sec _).smul_mem (.op a) (S.mono (nsmul_nonneg C.nonneg c) S.one) |> (show _ → 1 * emb K F a ∈ S.sec (c • C.A) from id)
  mul a b := add_nsmul C.A .. ▸ S.mul a b
  copy g _ _ := S.copy g

variable (S f) in
structure Cross extends Chart S where
  (U z : P → ℝ)
  band : toChart.Dom 1 U
  fibre : toChart.Dom 1 z
  apart : A ⊓ (U ⊓ z) = 0
  fast : f ∈ S.cone ∧ f - z ∈ S.cone ∧ 0 ≤ f ∧ f ≤ A
  same : S.dot z = S.dot f
  null : S.dot f f = 0

theorem Chart.more (C : Chart S) (n : ℕ) (e : D + n • C.A = E := by module) : D ≤ E := e ▸ le_add_of_nonneg_right (nsmul_nonneg C.nonneg n)

theorem tile {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (𝔤 : Gauge R) {Z : (P → ℝ) → Submodule R N} (mono : Monotone Z) (p : 0 ≤ U) {q}
    (h : ∀ i < n, 𝔤 (Z (D - i • U)) (Z (D - i • U - U) ⊔ Z (D - i • U - V)) ≤ q) : 𝔤 (Z D) (Z (D - n • U) ⊔ Z (D - V)) ≤ n * q := by
  induction n with
  | zero => simp [Gauge.eq_zero]
  | succ n ih =>
  rw [Nat.cast_succ, add_one_mul]
  refine (𝔤.triangle ..).trans (add_le_add (ih fun i l => h i (by omega)) ((gauge_sup_le le_sup_right).trans ((𝔤.anti_right ?_).trans (h n n.lt_succ_self))))
  exact sup_le_sup (mono (le_of_eq (by module))) (mono (sub_le_sub_right (sub_le_self _ (nsmul_nonneg p n)) _))

namespace Bundle
variable (B : Bundle S r D₁) {C : Chart S}

theorem gauge_rows (x : D ∈ S.cone) (y : E ∈ S.cone) (l : D ≤ E) : B.G (B.row E) (B.row D) ≤ .ofReal (B.u * (D₁.square E - S.dot D D) / 2) := by
  have := B.pos; have := S.nonneg x x
  rw [mul_sub, sub_div, ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.le_sub_of_add_le_right (by simp) (by grw [B.large x, B.G.add_of_le (B.mono l) bot_le, B.small y])

theorem mul_row (c) : B.mul (C.degrees.sec c) (B.row D) ≤ B.row (D + c • C.A) := iSup₂_le fun _ => B.keeps D (nsmul_mem C.mem c)

theorem word_ne (tame : C.degrees.IsTame 𝓐) (x : D ∈ S.cone) (Y) : B.G (B.mul 𝓐 (B.row D)) Y ≠ ∞ := let ⟨c, l⟩ := tame 2 (by simp)
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := 2) (by simp) (B.ne_top (add_mem x (nsmul_mem C.mem c)) (B.mul_row c) _)) ((B.G.anti_right bot_le).trans (l B.G B.φ _))

theorem eventually_word (tame : C.degrees.IsTame 𝓐) (x : D ∈ S.cone) (y : E ∈ S.cone) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, B.G (B.mul 𝓐 (B.row (D + n • E))) ⊥ ≤ .ofReal (n ^ 2 * (B.u * S.dot E E / 2 + ε)) := by
  have u0 := B.pos
  obtain ⟨δ, δ0, small⟩ := (((by fun_prop : Continuous fun δ => (1 + δ) * (B.u * (S.dot E E + 2 * δ) / 2)).tendsto 0).eventually_lt_const
    (u := B.u * S.dot E E / 2 + ε) (by linarith)).exists_gt
  obtain ⟨c, le⟩ := tame (.ofReal (1 + δ)) (by simpa)
  obtain ⟨T, mem, eT⟩ : ∃ T ∈ S.cone, D + c • C.A = T := ⟨_, add_mem x (nsmul_mem C.mem c), rfl⟩
  filter_upwards [Filter.eventually_gt_atTop 0, (((by fun_prop : Continuous fun x => (1 + δ) * (B.u * (S.dot E E + 2 * δ + x * (2 * S.dot E T + x * S.dot T T)) / 2)).tendsto 0).comp
    tendsto_inv_atTop_nhds_zero_nat).eventually_le_const (u := B.u * S.dot E E / 2 + ε) (by linarith), D₁.slow (add_mem y mem) δ0] with n n0 near slow
  replace slow := (D₁.mono (add_mem (nsmul_mem y n) mem) (S.congr (nsmul_mem mem (n - 1)) (by rw [sub_nsmul T n0]; module))).trans slow
  grw [le B.G B.φ _, B.G.mono_left ((B.mul_row c).trans (B.congr (E := n • E + T) (by rw [← eT]; module))), B.small (add_mem (nsmul_mem y n) mem),
    ← ENNReal.ofReal_mul (by positivity), ← near, D₁.le, slow, ← Nat.cast_smul_eq_nsmul ℝ]
  refine le_of_eq (congrArg _ ?_)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Function.comp, S.comm T E]; field_simp; ring

abbrev shift (m : D ∈ S.cone) : Bundle S r (D₁.shift m) := { B with
  row E := B.row (E + D)
  mono _ _ l := B.mono (add_le_add_left l _)
  keeps _ k s := (B.keeps _ k s).trans B.congr
  large k := le_trans (by have := B.pos; gcongr; simp only [map_add, LinearMap.add_apply]; linarith [S.nonneg m m, S.nonneg m k, S.nonneg k m]) (B.large (add_mem k m))
  small k := B.small (add_mem k m)
  skoda k x y := le_trans B.congr ((B.skoda (add_mem k m) x y).trans (sup_le_sup B.congr B.congr))
  axes k := (B.axes k).imp fun _ => .imp_right (.imp_right (.imp (fun h i _ => (h i _).trans B.congr) fun h E x y _ k =>
    (h E x y _ (add_mem k m)).trans (iSup_mono fun _ => Submodule.map_mono B.congr))) }

end Bundle

theorem eventually_linear {a b : ℝ} (l : a < b) (c : ℝ) : ∀ᶠ m : ℕ in atTop, c + a * m ≤ b * m :=
  ((tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 l)).eventually_ge_atTop c).mono fun _ l => by linarith

variable (S f D₀) in
def slack : ℝ := D₀.lin f + 1

theorem eventually_rows (mf : f ∈ S.cone) (x : D ∈ S.cone) (y : E ∈ S.cone) (l : D ≤ E) : ∀ᶠ m : ℕ in atTop, ∀ B : Bundle S r D₀,
    B.G (B.row (E + m • f)) (B.row (D + m • f)) ≤ .ofReal ((S.dot (E - D) f + slack S D₀ f) * (m * B.u)) := by
  filter_upwards [eventually_linear (a := S.dot (E - D) f + D₀.lin f) (b := S.dot (E - D) f + slack S D₀ f) (by simp [slack])
    ((D₀.square E - S.dot D D) / 2)] with m le B
  have := B.pos
  refine (B.gauge_rows (add_mem x (nsmul_mem mf m)) (add_mem y (nsmul_mem mf m)) (by grw [l])).trans (ENNReal.ofReal_le_ofReal ?_)
  grw [← mul_assoc, ← le, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, S.comm f, Surface.Offset.square]; linarith

namespace Cross
variable (X : Cross S f) (B : Bundle S r D₁)

include X in
theorem dot_long (D) (m : ℕ) : S.dot (D + m • f) (D + m • f) = S.dot D D + 2 * m * S.dot D f := by
  simp only [← Nat.cast_smul_eq_nsmul ℝ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, S.comm f D, X.null]; ring

include X in
variable (r D₁) in
theorem exists_rows (pos : 0 < ε) : ∃ c, ∀ ⦃E⦄, E ∈ S.cone → ∀ ⦃D⦄, D ∈ S.cone → D ≤ E → ∀ᶠ m : ℕ in atTop, ∀ B : Bundle S r D₁,
    B.G (B.row (E + m • f)) (B.row (D + m • f)) ≤ .ofReal (((1 + ε) * S.dot E f - S.dot D f + c) * (m * B.u)) ∧
      B.G (B.row (E + m • f)) ⊥ ≤ .ofReal (((1 + ε) * S.dot E f + c) * (m * B.u)) := by
  obtain ⟨D₀, le⟩ := D₁.exists_offset (lt_add_of_pos_right 1 pos)
  refine ⟨(1 + ε) * D₀.lin f + 1, fun E y D x l => (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((1 + ε) * D₀.square E / 2)).mono fun m long B => ?_⟩
  have u0 := B.pos; have mem := nsmul_mem X.fast.1 m
  specialize le _ (add_mem y mem)
  rw [Surface.Offset.square] at le long; rw [X.dot_long, map_add, map_nsmul] at le
  refine ⟨(B.gauge_rows (add_mem x mem) (add_mem y mem) (by grw [l])).trans ?_, (B.small (add_mem y mem)).trans ?_⟩ <;> apply ENNReal.ofReal_le_ofReal
  · rw [X.dot_long]; linear_combination B.u * (le / 2 + long + S.nonneg x x / 2)
  linear_combination B.u * (le / 2 + long)

include X in
variable (r D₁) in
theorem eventually_gap (A T : P → ℝ) (pos : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ ⦃E D⦄, E ∈ S.cone → D ∈ S.cone → D ≤ E → k • A + T - E ∈ S.cone → ∀ᶠ m : ℕ in atTop, ∀ B : Bundle S r D₁,
    B.G (B.row (E + m • f)) (B.row (D + m • f)) ≤ .ofReal ((S.dot (E - D) f + ε * k) * (m * B.u)) := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (S.dot A f)
  obtain ⟨c, rows⟩ := X.exists_rows r D₁ δ0
  filter_upwards [eventually_linear small (c + δ * S.dot T f)] with k big E D x y l top
  replace top := S.nonneg top X.fast.1
  simp only [map_sub, map_add, map_nsmul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply] at top ⊢
  exact (rows x y l).mono fun m le B => (le B).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linear_combination big + δ * top) (mul_nonneg m.cast_nonneg B.pos.le)))

theorem U_nonneg : 0 ≤ X.U := X.apart.ge.trans (inf_le_of_right_le inf_le_left)
theorem z_nonneg : 0 ≤ X.z := X.apart.ge.trans (inf_le_of_right_le inf_le_right)

def width : ℝ := S.dot X.U f

abbrev hi (G) := B.loc X.toChart G

def lo (b m : ℕ) (G : P → ℝ) : B.Sub := X.hi B (G - b • X.U) ⊔ X.hi B (G - m • X.z)

def rel (b m : ℕ) (D : P → ℝ) : B.Sub := B.row (D - b • X.U) ⊔ B.row (D - m • X.z)

theorem natural_lo : B.Natural (X.lo B b m) := ((B.natural_loc _).sub _).sup ((B.natural_loc _).sub _)
theorem natural_rel : B.Natural (X.rel B b m) := (Bundle.Natural.row.sub _).sup (Bundle.Natural.row.sub _)

theorem hi_mono : Monotone (X.hi B) := (B.natural_loc _).mono

theorem lo_le : X.lo B b m G ≤ X.hi B G := sup_le (X.hi_mono B (sub_le_self _ (nsmul_nonneg X.U_nonneg _))) (X.hi_mono B (sub_le_self _ (nsmul_nonneg X.z_nonneg _)))

theorem lo_le_lo (n : ℕ) (l : D ≤ E + n • X.A := by exact le_of_eq (by module)) : X.lo B b m D ≤ X.lo B b m E := by
  apply sup_le_sup <;> exact B.loc_le _ n (by grw [l, add_sub_right_comm])

theorem lo_eq : X.lo B b m G = ⨆ n : ℕ, X.rel B b m (G + n • X.A) := by simp only [lo, rel, Bundle.loc, iSup_sup_eq, add_sub_right_comm]

variable (r) in
def Spans (b m : ℕ) (D : P → ℝ) : Prop := D - ((r + 1) ^ 2 * (b + m + 1)) • X.A ∈ S.cone

variable {X}

theorem Spans.add (h : X.Spans r b m D) (k : E ∈ S.cone) : X.Spans r b m (D + E) := S.congr (add_mem h k)
theorem Spans.mem (h : X.Spans r b m D) : D ∈ S.cone := sub_add_cancel D _ ▸ add_mem h (nsmul_mem X.mem _)

theorem Spans.le (h : X.Spans r b m D) (n : ℕ) : B.row (D + n • X.A) ≤ B.row D ⊔ X.rel B b m (D + n • X.A) := by
  have := B.spans X.toChart (W := (b + m + 1) • X.A) h (S.congr (nsmul_mem X.mem (b + m))) ((X.band.smul b).mono (by omega)).2 ((X.fibre.smul m).mono (by omega)).2 (funext fun p => by
    have e := congrFun X.apart p
    have x := nsmul_nonneg (X.U_nonneg p) b; have y := nsmul_nonneg (X.z_nonneg p) m
    simp only [Pi.inf_apply, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul b (X.U p), nsmul_eq_mul m (X.z p)] at *; clear * - e x y; grind) n
  rwa [← mul_smul, add_sub_cancel] at this

theorem Spans.hi_le (h : X.Spans r b m D) : X.hi B D ≤ B.row D ⊔ X.lo B b m D :=
  iSup_le fun n => (h.le B n).trans (sup_le_sup_left (X.lo_eq B ▸ le_iSup_of_le n le_rfl) _)

theorem eventually_spans (flat : G ∈ X.flat) : ∀ᶠ n : ℕ in atTop, X.Spans r b m (G + n • X.A) := let ⟨t, h⟩ := flat
  (Filter.eventually_ge_atTop (t + (r + 1) ^ 2 * (b + m + 1))).mono fun _ l => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l; exact S.congr (add_mem h.1 (nsmul_mem X.mem n))

theorem Spans.down (h : X.Spans r b m D) (n : ℕ) (a : G ≤ D) (c : D ≤ G + n • X.A) : X.hi B G ≤ B.row D ⊔ X.lo B b m G :=
  (X.hi_mono B a).trans ((h.hi_le B).trans (sup_le_sup_left (X.lo_le_lo B n c) _))

theorem twist_le {Y} (k : B.Natural Y) (loc : ∀ D (n : ℕ), Y (D + n • X.A) ≤ Y D) (box : X.lo B b m ≤ Y) (flat : G ∈ X.flat) : B.G (X.hi B G) (Y G) ≤ B.G (X.hi B 0) (Y 0) :=
  le_of_ratios (r := r) fun j => by
    have ⟨t, dom⟩ := flat
    obtain ⟨c, first⟩ := (X.eventually_spans (r := r) (b := b) (m := m) (zero_mem _)).exists
    obtain ⟨n, big, second⟩ := ((Filter.eventually_ge_atTop ((2 * j + 2 * r + 3) * t)).and (X.eventually_spans (r := r) (b := b) (m := m) flat)).exists
    have one Z : B.mul {1} Z = Z := by simp [times, Module.End.one_eq_id]
    have := k.twist X.toChart (𝓐 := {1}) first.mem (fun E mem n => by
      rw [one, one]; exact ((first.add mem).le B n).trans (sup_le_sup_left (le_trans (sup_le_sup (B.row_le_loc _ 0) (B.row_le_loc _ 0)) (box _)) _)) dom big
    rw [one, one] at this
    refine le_trans (mul_le_mul' le_rfl ?_) (this.trans (mul_le_mul' le_rfl (B.G.mono (B.row_le_loc _ c) (k.mono (X.more c)))))
    exact (B.G.mono_left (second.down B n (X.more n) le_rfl)).trans ((gauge_sup_le (box _)).trans
      (B.G.mono (B.mono (X.more c)) (le_of_eq_of_le (congrArg Y (by module)) (loc G (c + n)))))

variable (X r) in
def poles (k : ℕ) : P → ℝ := ((r + 1) ^ 2 * (k + 1 + 1)) • X.A

theorem poles_mem : X.poles r n ∈ S.cone := nsmul_mem X.mem _

theorem layer_spans (k m : ℕ) : X.hi B 0 ≤ B.row (X.poles r k + m • f) ⊔ X.lo B k m 0 := by
  induction m with
  | zero => exact le_sup_of_le_right (le_sup_of_le_right (by simp))
  | succ m h =>
  have spans : X.Spans r k 1 (X.poles r k + m • (f - X.z)) := .add (by simp [Spans, poles, -nsmul_eq_mul]) (nsmul_mem X.fast.2.1 m)
  have f0 := nsmul_nonneg X.fast.2.2.1 m; have z0 := nsmul_nonneg X.z_nonneg m
  refine h.trans (sup_le (le_sup_of_le_left (B.mono (by grw [nsmul_le_nsmul_left X.fast.2.2.1 m.le_succ]))) (sup_le (le_sup_of_le_right le_sup_left)
    ((spans.down B ((r + 1) ^ 2 * (k + 1 + 1) + m) ?_ ?_).trans (sup_le_sup (B.mono ?_) (sup_le_sup (X.hi_mono B (by grw [← z0, sub_zero])) (B.loc_le _ 0))))))
  · grw [smul_sub, ← f0, poles, ← nsmul_nonneg X.nonneg _, zero_add]
  · grw [smul_sub, nsmul_le_nsmul_right X.fast.2.2.2 m, poles]; exact le_of_eq (by module)
  grw [smul_sub, ← z0, sub_zero, nsmul_le_nsmul_left X.fast.2.2.1 m.le_succ]

theorem layer_le (flat : G ∈ X.flat) (k m : ℕ) : B.G (X.hi B G) (X.lo B k m G) ≤ B.G (B.row (X.poles r k + m • f)) (B.row (X.poles r k - k • X.U + m • f)) :=
  (twist_le B (X.natural_lo B) (fun _ n => X.lo_le_lo B n) le_rfl flat).trans <| (B.G.mono_left (layer_spans B k m)).trans <| (gauge_sup_le le_rfl).trans <|
    B.G.anti_right (le_sup_of_le_left (B.row_le_loc _ ((r + 1) ^ 2 * (k + 1 + 1) + m) (by grw [nsmul_le_nsmul_right X.fast.2.2.2 m, poles]; exact le_of_eq (by module))))

variable (X r D₁) in
theorem exists_layer (pos : 0 < ε) : ∃ k > (0 : ℕ), ∃ c, c / k < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ B : Bundle S r D₁, ∀ G ∈ X.flat,
    B.G (X.hi B G) (X.lo B k m G) ≤ .ofReal ((k * X.width + c) * (m * B.u)) := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos pos) ((r + 1) ^ 2 * S.dot X.A f)
  obtain ⟨c, rows⟩ := X.exists_rows r D₁ δ0
  obtain ⟨k, k0, big⟩ := ((Filter.eventually_gt_atTop 0).and (eventually_linear small (c + 2 * δ * (r + 1) ^ 2 * S.dot X.A f))).exists
  refine ⟨k, k0, ε / 2 * k, (mul_div_cancel_right₀ _ (by positivity)).trans_lt (half_lt_self pos), (rows (X.poles_mem (r := r) (n := k)) (D := X.poles r k - k • X.U)
    ((X.band.smul k).mono (le_mul_of_one_le_of_le (Nat.one_le_pow' ..) (by omega))).2 (sub_le_self _ (nsmul_nonneg X.U_nonneg k))).mono fun m le B G flat =>
      (layer_le B flat k m).trans ((le B).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (mul_nonneg m.cast_nonneg B.pos.le))))⟩
  simp only [poles, width, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul _ (S.dot _ f)]; push_cast; linarith

variable (X) in
theorem eventually_layer (k : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ B : Bundle S r D₀, ∀ G ∈ X.flat,
    B.G (X.hi B G) (X.lo B k m G) ≤ .ofReal ((k * X.width + slack S D₀ f) * (m * B.u)) := by
  filter_upwards [eventually_rows (r := r) (D₀ := D₀) (E := X.poles r k) X.fast.1 ((X.band.smul k).mono (n := (r + 1) ^ 2 * (k + 1 + 1))
    (le_mul_of_one_le_of_le (Nat.one_le_pow' ..) (by omega))).2 poles_mem (sub_le_self _ (nsmul_nonneg X.U_nonneg k))] with m le B G flat
  refine (twist_le B (X.natural_lo B) (fun _ n => X.lo_le_lo B n) le_rfl flat).trans ((B.G.mono_left (layer_spans B k m)).trans ((gauge_sup_le le_rfl).trans
    ((B.G.anti_right (le_sup_of_le_left (B.row_le_loc _ ((r + 1) ^ 2 * (k + 1 + 1) + m) ?_))).trans ((le B).trans_eq ?_))))
  · grw [nsmul_le_nsmul_right X.fast.2.2.2 m]; exact le_of_eq (by module)
  rw [poles, sub_sub_cancel, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, width]

theorem Spans.area_le (h : X.Spans r b m D) (tame : X.degrees.IsTame 𝓐) (one : 1 ∈ 𝓐) :
    .ofReal (b * X.width * (m * B.u)) ≤ B.G (B.mul 𝓐 (B.row D)) (B.mul 𝓐 (X.rel B b m D)) := le_of_ratios (r := r) fun j => by
  obtain ⟨q, (eq : (q : ℝ≥0∞) = _)⟩ := WithTop.ne_top_iff_exists.1 (show (j + (r + 1)) * B.G (B.mul 𝓐 (B.row D)) (B.mul 𝓐 (X.rel B b m D)) / (j + 1) ≠ ∞ from
    ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (B.word_ne tame h.mem _)) (by simp))
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (by simp) (by simp), ← eq, ENNReal.ofReal_le_coe]
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨c, ec⟩ : ∃ c, (2 * j + 2 * r + 3) * (b + m) = c := ⟨_, rfl⟩
  have big : b + m ≤ c := ec ▸ Nat.le_mul_of_pos_left _ (by simp)
  have x := ((X.band.smul b).mono (n := c) (by omega)).2; have y := ((X.fibre.smul m).mono (n := c) (by omega)).2
  have z := (((X.band.smul b).add (X.fibre.smul m)).mono big).2; have u0 := B.pos
  obtain ⟨n, n0, first, second⟩ := ((Filter.eventually_gt_atTop 0).and ((B.eventually_word tame h.mem x (half_pos pos)).and (B.eventually_word tame h.mem y (half_pos pos)))).exists
  have mono := (Bundle.Natural.row.mul (B := B) 𝓐).mono
  have tiled := tile B.G mono (nsmul_nonneg X.U_nonneg b) (n := n) (D := D + n • c • X.A) (V := n • m • X.z) (q := n * q) fun i l => by
    rw [sup_comm]
    refine tile B.G mono (nsmul_nonneg X.z_nonneg m) fun k o => ?_
    have := ((X.natural_rel B).mul 𝓐).twist X.toChart (𝓐 := 𝓐) (j := j) (n := n * c) h.mem (fun _ mem n => (mul_mono ((h.add mem).le B n)).trans Space.mul_sup.le)
      ((X.band.smul (i * b)).add (X.fibre.smul (k * m))).neg (by grw [l, o, ← ec]; linarith)
    rw [eq, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, sup_comm, ← Space.mul_sup]
    rwa [show D + n • c • X.A - i • b • X.U - k • m • X.z = D + -((i * b) • X.U + (k * m) • X.z) + (n * c) • X.A by module]
  have low {E} (mem : E ∈ S.cone) : .ofReal (n ^ 2 * (B.u * S.dot E E / 2)) ≤ B.G (B.mul 𝓐 (B.row (D + n • E))) ⊥ := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((B.large (add_mem h.mem (nsmul_mem mem n))).trans (B.G.mono_left (le_times one)))
    simp only [← Nat.cast_smul_eq_nsmul ℝ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    grw [← S.nonneg h.mem h.mem, ← S.nonneg h.mem mem, ← S.nonneg mem h.mem]; linarith
  have key {T Y Z W : B.Sub} (a : W ≤ Y) (c : W ≤ Z) : B.G T ⊥ + B.G W ⊥ ≤ B.G T (Y ⊔ Z) + (B.G Y ⊥ + B.G Z ⊥) := by
    grw [B.G.triangle T (Y ⊔ Z), B.G.sup_left, sup_bot_eq, B.G.anti_right (X := Z) a, add_assoc, add_assoc, B.G.add_of_le c bot_le]
  have U0 := nsmul_nonneg X.U_nonneg b; have z0 := nsmul_nonneg X.z_nonneg m
  simp only [add_sub_assoc, ← smul_sub] at tiled
  have := (add_le_add (low (nsmul_mem X.mem c)) (low z)).trans ((key (mono (by gcongr; exact le_add_of_nonneg_right z0)) (mono (by gcongr; exact le_add_of_nonneg_left U0))).trans
    (add_le_add tiled (add_le_add first second)))
  have x0 := S.nonneg x x; have y0 := S.nonneg y y
  rw [show (n * (n * q) : ℝ≥0∞) = .ofReal (n * (n * q)) by simp [ENNReal.ofReal_mul]] at this
  replace this := ENNReal.ofReal_add_le.trans this
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  rw [width, S.comm, ← X.same]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, S.comm X.U X.z] at this
  exact le_of_mul_le_mul_left (a := (n : ℝ) ^ 2) (by linarith only [this]) (by positivity)

theorem area_le (tame : X.degrees.IsTame 𝓐) (one : 1 ∈ 𝓐) (flat : G ∈ X.flat) : .ofReal (b * X.width * (m * B.u)) ≤ B.G (B.mul 𝓐 (X.hi B G)) (B.mul 𝓐 (X.lo B b m G)) := by
  obtain ⟨c, spans⟩ := (X.eventually_spans (r := r) (b := b) (m := m) flat).exists
  refine le_trans ?_ (B.G.mono (mul_mono (B.row_le_loc _ c le_rfl)) (mul_mono ((X.natural_lo B).mono (X.more c rfl))))
  rw [lo_eq, (gc 𝓐).l_iSup, B.G.iSup_right (i := 0) (Monotone.directed_le fun _ _ l => mul_mono ((X.natural_rel B).mono (by grw [nsmul_le_nsmul_left X.nonneg l])))
    (B.word_ne tame spans.mem _)]
  exact le_iInf fun n => ((spans.add (nsmul_mem X.mem n)).area_le B tame one).trans ((B.G.mono_left ((mul_mono (spans.le B n)).trans Space.mul_sup.le)).trans (gauge_sup_le le_rfl))

end Cross
end FormsAsCovers.Summit.Far.Boxes
