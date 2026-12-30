import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.SubquotientLayers

noncomputable section
namespace FormsAsCovers.Bound.Flat
open Finset

variable {Λ : Type} [Ring Λ] {V V' : Values} {B W : Mod Λ V} {W' : Mod Λ V'} {b c j k : ℕ} {μ ν : ∀ ⦃V⦄, Mod Λ V → ℝ} {η A C : ℝ} {g : Λ} {Z : Set Λ}

theorem Mod.Short.top_le {A Q : Mod Λ V} (h : A.Short B Q) (t a) : B.top t a ≤ A.top t a + Q.top t a := by
  have len := h.len_eq
  obtain ⟨f, g, i, e, s, cf, cg⟩ := h
  have p (a) : (A.im a).map f ≤ B.im a := by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, (cf ..).symm⟩
  have q (a) : (B.im a).map g = Q.im a := by ext x; simp [s.exists, cg]
  have l := B.dim_mono (le_inf ((Submodule.map_sup ..).trans_le (sup_le_sup (p t) (p a))) LinearMap.map_le_range)
  have d := dim_map g (B.im t ⊔ B.im a)
  rw [dim_map, LinearMap.ker_eq_bot.2 i, inf_bot_eq, dim_bot] at l
  rw [Submodule.map_sup, q, q, e.linearMap_ker_eq] at d
  simp only [top]; linarith

namespace Mod.Tiles

theorem pos (h : B.Tiles j W') : 0 < j := by induction h <;> omega

theorem len_eq (h : B.Tiles j W') : W'.len = j * B.len := by
  induction h with
  | one e => simpa [top] using congrFun₂ e 0 0
  | ext s _ _ a c => rw [s.len_eq, a, c]; push_cast; ring

theorem top_le (h : B.Tiles j W') (t g) : W'.top t g ≤ j * B.top t g := by
  induction h with
  | one e => simp [e]
  | ext s _ _ a c => push_cast; linarith [s.top_le t g]

theorem gauge_le (h : B.Tiles j W') (m : IsGauge Z C μ) (l : B.Lies Z) (l' : W'.Lies Z) : μ W' ≤ j * μ B := by
  induction h with
  | one e => simp [m.congr l' l fun a => by simpa only [top_of_dvd (dvd_zero a)] using congrFun₂ e 0 a]
  | ext s _ _ a c => push_cast; linarith [m.subadditive l' s, a (l'.of_zero fun _ z => (s.zero z).1), c (l'.of_zero fun _ z => (s.zero z).2)]

end Mod.Tiles

def count (b c : ℕ) : ℕ := (b + c - 1) / c

theorem le_count (h : c ≠ 0) : b ≤ c * count b c := by
  have := Nat.div_add_mod (b + c - 1) c; have := Nat.mod_lt (b + c - 1) h.bot_lt; unfold count; omega

theorem count_le : c * count b c ≤ b + c - 1 := Nat.mul_div_le ..

namespace Band
variable {𝔹 : Band Λ} {L L' : (Λ → ℝ) →L[ℝ] ℝ} {v w : ℕ → Λ → ℝ}

@[simp] theorem weight_zero : 𝔹.weight W c 0 = W.corank (𝔹.y ^ c) := congrArg (W.len - W.dim ·) (sup_of_le_left (W.im_le (dvd_zero _)))

@[simp] theorem share_bot : 𝔹.share W c k ⊥ = 0 := by ext; simp [share]

namespace Depth
variable (d : 𝔹.Depth b W)
include d

theorem weight_eq : 𝔹.weight W b = W.corank := funext fun a => by rw [weight, Mod.top, d.zero, LinearMap.range_zero, bot_sup_eq]; rfl

theorem le_corank (l : k ≤ b) : k * W.corank 𝔹.y ≤ W.corank (𝔹.y ^ k) + 𝔹.defect b W := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  have := W.corank_mul_le (𝔹.y ^ k) (𝔹.y ^ n)
  rw [← pow_add, W.corank_of_zero d.zero] at this
  rw [defect]; push_cast; linarith [W.corank_pow_le 𝔹.y n]

theorem defect_nonneg : 0 ≤ 𝔹.defect b W := by simpa using d.le_corank b.zero_le

theorem len_le : W.len ≤ b * W.corank 𝔹.y := sub_nonneg.1 d.defect_nonneg

theorem exists_top (c) : ∃ T : Mod Λ V, 𝔹.Depth c T ∧ T.corank = 𝔹.weight W c ∧ T.len = W.corank (𝔹.y ^ c) := by
  obtain ⟨T, p, z⟩ := Mod.exists_layer (B := W) .bot .top Commute.one_left (𝔹.comm c)
  simp only [Mod.step, mul_one, Mod.im_one, top_inf_eq, bot_sup_eq] at p
  exact ⟨T, ⟨d.lies.of_zero p.zero, z⟩, funext fun a => by rw [p.corank, Submodule.map_top, W.dim_top]; rfl, by rw [p.len_eq, W.dim_top]; rfl⟩

theorem abs_share (c0 : c ≠ 0) (a) : |𝔹.share W c (count b c) ⊤ a - b / c * 𝔹.weight W c a| ≤ 𝔹.defect b W + c * W.corank 𝔹.y := by
  set t := 𝔹.y ^ c with ht
  have key (k : ℕ) : k * W.top t a - 𝔹.share W c k ⊤ a ∈ Set.Icc 0 (k * W.corank t - W.corank (t ^ k)) := by
    induction k with
    | zero => simp [share]
    | succ k h =>
      have e : (W.im t ⊔ W.im a).map (W.act (t ^ k)) = W.im (t * t ^ k) ⊔ (W.im (t ^ k)).map (W.act a) := by
        simp only [Submodule.map_sup, ← W.im_mul, t, ((𝔹.comm c _).pow_left k).eq]
      have p := W.shrink _ le_top e.le (le_sup_of_le_right (Submodule.map_top _).ge)
      have q := W.shrink _ (le_sup_left (a := W.im t) (b := W.im a)) (W.im_mul (t ^ k) t).ge (le_sup_of_le_right e.ge)
      rw [← pow_succ, pow_succ'] at q
      simp only [share, sum_range_succ, top_inf_eq, Mod.corank, Mod.top, pow_succ', ← ht, Nat.cast_succ, W.dim_top] at h p ⊢
      constructor <;> linarith [h.1, h.2]
  obtain ⟨p, q⟩ := key (count b c)
  rw [W.corank_of_zero (a := t ^ _) (by rw [← pow_mul, ← Nat.sub_add_cancel (le_count (b := b) c0), pow_add, map_mul, d.zero, mul_zero])] at q
  have z : (0 : ℝ) < c := by positivity
  have lo : 0 ≤ count b c - (b / c : ℝ) := sub_nonneg.2 ((div_le_iff₀' z).2 (mod_cast le_count c0))
  have hi : (c * count b c : ℝ) ≤ b + c := mod_cast count_le.trans (Nat.sub_le ..)
  replace hi := mul_le_mul_of_nonneg_right hi (W.corank_nonneg 𝔹.y)
  have y := W.corank_pow_le 𝔹.y c
  have u : W.top t a ≤ W.corank t := sub_le_sub_left (W.dim_mono le_sup_left) _
  rw [abs_le, weight]; constructor
  · rw [defect]; linarith [mul_nonneg lo (W.top_nonneg t a), mul_le_mul_of_nonneg_left y (count b c).cast_nonneg]
  · linarith [mul_le_mul_of_nonneg_left (u.trans y) lo, d.defect_nonneg, congrArg (· * W.corank 𝔹.y) (div_mul_cancel₀ (b : ℝ) z.ne')]

end Depth

theorem IsGeneric.nonneg (h : 𝔹.IsGeneric b v) {f : (ℕ → Λ → ℝ) → ℝ} (m : g ∈ 𝔹.G) (A : ℝ)
    (k : ∀ ⦃V⦄ ⦃W : Mod Λ V⦄, 𝔹.Depth b W → 0 ≤ f (𝔹.weight W) + A * (W.corank g + 𝔹.defect b W)) (c : Continuous f := by fun_prop) : 0 ≤ f v := by
  simpa [h.generic g m, h.flat] using closure_minimal (t := {v | 0 ≤ f v + A * (v b g + (b * v 1 0 - v b 0))})
    (by rintro _ ⟨V, W, d, rfl⟩; simpa [d.weight_eq, defect, W.corank_of_zero d.zero] using k d) (isClosed_le continuous_const (by fun_prop)) h.mem

theorem IsGeneric.total_nonneg (h : 𝔹.IsGeneric b v) (c a) : 0 ≤ v c a :=
  h.nonneg (f := (· c a)) (one_mem _) 0 fun _ W _ => by rw [zero_mul, add_zero]; exact W.top_nonneg ..

namespace IsBox
variable (h : 𝔹.IsBox b B w)
include h

theorem len_eq : B.len = b * B.corank 𝔹.y := (sub_eq_zero.1 h.flat).symm

theorem mem {S : Set (ℕ → Λ → ℝ)} (c : IsClosed S) (k : ∀ ⦃V⦄ ⦃W : Mod Λ V⦄ ⦃j : ℕ⦄ ⦃v : ℕ → Λ → ℝ⦄, 𝔹.Depth b W → B.Tiles j W → (0 : ℝ) < j →
    (∀ c a, 𝔹.weight W c a = j * v c a) → v ∈ S) : w ∈ S :=
  closure_minimal (by rintro _ ⟨_, _, _, d, t, e⟩; exact k d t (mod_cast t.pos) (congrFun₂ e)) c h.tiles

theorem total (b0 : b ≠ 0) : w 1 0 = B.corank 𝔹.y := h.mem (S := {v | v 1 0 = _}) (isClosed_eq (by fun_prop) continuous_const) fun _ W j v d t j0 e =>
  mul_left_cancel₀ j0.ne' <| (e 1 0).symm.trans <| le_antisymm (by simpa using show 𝔹.weight W 1 0 ≤ j * 𝔹.weight B 1 0 from t.top_le ..) <|
    le_of_mul_le_mul_left (a := (b : ℝ)) (by rw [weight_zero, pow_one]; linarith [h.len_eq ▸ t.len_eq, d.len_le]) (by positivity)

theorem isGeneric (b0 : b ≠ 0) : 𝔹.IsGeneric b w := by
  refine ⟨h.mem isClosed_closure fun _ W j v d t j0 e => ?_, h.generic, ?_⟩
  · obtain ⟨U, X, x, z⟩ := W.exists_rescale (inv_pos.2 j0)
    exact subset_closure ⟨U, X, d.of_zero z, funext₂ fun c a => (x ..).trans ((inv_mul_eq_iff_eq_mul₀ j0.ne').2 (e c a))⟩
  · rw [h.total b0, ← h.len_eq]
    exact h.mem (S := {v | v b 0 = _}) (isClosed_eq (by fun_prop) continuous_const) fun _ W j v d t j0 e =>
      mul_left_cancel₀ j0.ne' (by rw [← e, d.weight_eq, W.corank_zero, t.len_eq])

theorem le_gauge (m : IsGauge 𝔹.Z C μ) (f : 𝔹.Fits η μ b L g A) : L (w b) ≤ μ B + η * B.len := by
  simpa [h.generic g f.mem] using h.mem (S := {v | L (v b) ≤ μ B + η * B.len + A * v b g}) (isClosed_le (by fun_prop) (by fun_prop))
    fun _ W j v d t j0 e => le_of_mul_le_mul_left (by
      have := neg_le_of_abs_le (f.near d)
      rw [← d.weight_eq, e, show 𝔹.weight W b = (j : ℝ) • v b from funext (e b), map_smul, smul_eq_mul, t.len_eq] at this
      linarith [t.gauge_le m h.depth.lies d.lies]) j0

theorem abs_top (f : 𝔹.Fits η μ c L g A) (le : c ≤ b) : |L (𝔹.weight B c) - L (w c)| ≤ c * (η * B.corank 𝔹.y + A * B.top 𝔹.y g) :=
  h.mem (S := {v | |L (𝔹.weight B c) - L (v c)| ≤ _}) (isClosed_le (by fun_prop) continuous_const) fun _ W j v d t j0 e => by
    obtain ⟨S, ds, cs, ls⟩ := d.exists_top c
    obtain ⟨T, dt, ct, lt⟩ := h.depth.exists_top c
    obtain ⟨U, X, x, z⟩ := T.exists_smul j0
    have lx : X.len = j * T.len := by simpa using x 0
    have l : S.corank ≤ X.corank := fun a => by rw [x, cs, ct]; exact t.top_le ..
    have y : W.corank 𝔹.y ≤ j * B.corank 𝔹.y := by simpa using show 𝔹.weight W 1 0 ≤ j * 𝔹.weight B 1 0 from t.top_le ..
    replace lt := lt.trans ((B.corank_pow_le 𝔹.y c).antisymm (by simpa [h.flat] using h.depth.le_corank le))
    have r := f.rigid ds (dt.of_zero z) (le_antisymm (by simpa using l 0) (by
      have := d.le_corank le
      rw [defect, t.len_eq, h.len_eq] at this
      rw [lx, lt, ls]; linarith [mul_le_mul_of_nonneg_left y (sub_nonneg.2 (Nat.cast_le (α := ℝ) |>.2 le))])) l
    rw [defect, x, x, lx, lt, show X.corank - S.corank = (j : ℝ) • (𝔹.weight B c - v c) by ext a; simp [x, cs, ct, e, mul_sub], map_smul, smul_eq_mul,
      abs_mul, abs_of_pos j0, map_sub, ct] at r
    have : 𝔹.weight B c g + c * 𝔹.weight B c 𝔹.y ≤ c * B.top 𝔹.y g + c * B.corank 𝔹.y :=
      add_le_add (Mod.top_pow_le (𝔹.central g) c) (mul_le_mul_of_nonneg_left (B.top_le ..) c.cast_nonneg)
    exact le_of_mul_le_mul_left (r.trans (by linarith [mul_le_mul_of_nonneg_left this (mul_nonneg j0.le f.nonneg)])) j0

end IsBox

def rate (L : (Λ → ℝ) →L[ℝ] ℝ) (c : ℕ) : (ℕ → Λ → ℝ) →L[ℝ] ℝ := (c : ℝ)⁻¹ • L.comp (.proj c)

theorem rate_apply : rate L c v = L (v c) / c := inv_mul_eq_div ..

theorem Fits.zero (η0 : 0 < η) : 𝔹.Fits η (fun _ _ => 0) c 0 1 0 :=
  ⟨η0, one_mem _, le_rfl, by simp, by simp [η0, Mod.len_nonneg], by simp [Rigid, η0, Mod.len_nonneg]⟩

namespace Fits
variable (f : 𝔹.Fits η μ c L g A) (c0 : c ≠ 0) {g' : Λ} {A' : ℝ}
include f c0

theorem abs_share (d : 𝔹.Depth b W) : |L (𝔹.share W c (count b c) ⊤) - b * rate L c (𝔹.weight W)| ≤ A * (𝔹.defect b W + c * W.corank 𝔹.y) := by
  simpa [rate_apply, mul_div_assoc, div_mul_eq_mul_div] using f.norm (w := 𝔹.share W c (count b c) ⊤ - (b / c : ℝ) • 𝔹.weight W c) (d.abs_share c0)

theorem compare (f' : 𝔹.Fits η ν c L' g' A') (le : ∀ ⦃V⦄ ⦃W : Mod Λ V⦄, W.Lies 𝔹.Z → ν W ≤ μ W + C * W.len) (C0 : 0 ≤ C) (h : 𝔹.IsGeneric b v) :
    rate L' c v - rate L c v ≤ (C + 2 * η) * v 1 0 := by
  rw [rate_apply, rate_apply, ← sub_div, div_le_iff₀ (by positivity), ← sub_nonneg]
  refine h.nonneg (f := fun v => (C + 2 * η) * v 1 0 * c - (L' (v c) - L (v c))) (mul_mem f.mem f'.mem) (A + A') fun _ W d => ?_
  obtain ⟨T, t, e, len⟩ := d.exists_top c
  have top (g) : T.corank g ≤ W.corank g := e ▸ W.top_le ..
  simp only [weight_zero, pow_one, ← e]
  linarith [le t.lies, le_of_abs_le (f.near t), neg_le_of_abs_le (f'.near t), mul_nonneg (add_nonneg f.nonneg f'.nonneg) d.defect_nonneg,
    mul_le_mul_of_nonneg_left (len.trans_le (W.corank_pow_le ..)) (show 0 ≤ C + 2 * η by linarith [f.pos]),
    mul_le_mul_of_nonneg_left ((top g).trans (W.corank_mono (dvd_mul_right g g'))) f.nonneg,
    mul_le_mul_of_nonneg_left ((top g').trans (W.corank_le_mul g g')) f'.nonneg]

theorem falls (m : IsGauge 𝔹.Z C μ) (f' : 𝔹.Fits η μ b L' g' A') (b0 : b ≠ 0) (large : A * c * (4 * c + 3) ≤ η * b) (h : 𝔹.IsGeneric b v) :
    rate L' b v ≤ rate L c v + 4 * η * v 1 0 := by
  have a := f.nonneg
  rw [rate_apply, div_le_iff₀ (by positivity), ← sub_nonneg]
  refine h.nonneg (f := fun v => (rate L c v + 4 * η * v 1 0) * b - L' (v b)) (mul_mem f.mem f'.mem) (3 * A * count b c * c + A + A') fun _ W d => ?_
  have up := f.le_share m c0 d (le_count c0) .self
  have z : 0 ≤ 3 * A * count b c * c := by positivity
  rw [share_bot, map_zero] at up
  simp only [weight_zero, pow_one, d.weight_eq]
  linarith [le_of_abs_le (f.abs_share c0 d), neg_le_of_abs_le (f'.near d), mul_le_mul_of_nonneg_left d.len_le f.pos.le,
    mul_le_mul_of_nonneg_right large (W.corank_nonneg 𝔹.y), mul_nonneg (add_nonneg z f'.nonneg) d.defect_nonneg, mul_nonneg a (W.corank_nonneg (g * g')),
    mul_le_mul_of_nonneg_left ((W.top_le 𝔹.y g).trans (W.corank_mono (dvd_mul_right g g'))) z, mul_le_mul_of_nonneg_left (W.corank_le_mul g g') f'.nonneg]

end Fits
end Band
end FormsAsCovers.Bound.Flat
