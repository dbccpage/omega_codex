import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.MarkingsLocalTerms
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.HeightsLiouville

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Index Model Model.Noise

variable {I : Index} {X : Primes} {A B : Carrier I} {S : Type*} [Plots I S] {ι : Type} [Fintype ι]

namespace Pretheory
variable (T : Pretheory I X) (M : Marking X ι A) (t ξ u : I.K)

def degree : I.K := T.gain M 0 (T.gen.box M.width t)

def h1 : I.K := T.h0 M t u - T.degree M t - u * T.rk.dim (T.gen.box M.width t)

def corank : I.K := T.rk.dim (T.gen.box M.width t) - T.rk.dim (T.piece M t ξ u)

def height : I.K := T.gain M ξ (T.piece M t ξ u) + u * T.rk.dim (T.piece M t ξ u) - T.h0 M t u

def Regular (g ε : I.K) : Prop :=
  ∀ ξ ξ', ∀ v ≤ u + g, ∀ v' ≥ u - g, T.rk.dim (T.piece M t ξ v) ≤ T.rk.dim (T.piece M t ξ' v') + ε

end Pretheory

namespace Internal
variable {T : Theory I X} {M : Marking X ι A} {t ξ u : S → I.K}

@[fun_prop] theorem piece (ht : Exact t) (hξ : Exact ξ) (hu : Exact u) : Internal fun x => T.piece M (t x) (ξ x) (u x) :=
  ⟨fun h => T.pieces.internal_piece (M := fun _ => M) (fun _ => ⟨rfl, rfl⟩) (fun _ => internal_const _) (ht.comp h.internal)
    (hξ.comp h.internal) (hu.comp h.internal)⟩
@[fun_prop] theorem h0 (ht : Internal t) (hu : Internal u) : Internal fun x => T.h0 M (t x) (u x) :=
  ⟨fun h => T.pieces.internal_h0 (M := fun _ => M) (fun _ => ⟨rfl, rfl⟩) (fun _ => internal_const _) (ht.comp h.internal)
    (hu.comp h.internal)⟩
@[fun_prop] theorem h1 (ht : Internal t) (hu : Internal u) : Internal fun x => T.h1 M (t x) (u x) := by
  unfold Pretheory.h1 Pretheory.degree; fun_prop
@[fun_prop] theorem corank (ht : Exact t) (hξ : Exact ξ) (hu : Exact u) : Internal fun x => T.corank M (t x) (ξ x) (u x) := by
  unfold Pretheory.corank; fun_prop
@[fun_prop] theorem height (ht : Exact t) (hξ : Exact ξ) (hu : Exact u) : Internal fun x => T.height M (t x) (ξ x) (u x) := by
  unfold Pretheory.height; fun_prop

variable {s : S → PrimeSet I} {good : ∀ x, ∀ p ∈ s x, p.Has X.Good} {θ : I.K}

theorem piece_dvd (hs : Internal s) (ht : Exact t) (hξ : Exact ξ) (hu : Exact u) :
    Internal fun x => T.piece (.dvd (s x) (good x) θ) (t x) (ξ x) (u x) := ⟨fun h =>
  T.pieces.internal_piece (m := fun _ _ => Mark.dvd θ) (w := 0) (fun _ => ⟨rfl, rfl⟩) (fun _ => hs.comp h.internal) (ht.comp h.internal)
    (hξ.comp h.internal) (hu.comp h.internal)⟩
theorem h0_dvd (hs : Internal s) (ht : Internal t) (hu : Internal u) :
    Internal fun x => T.h0 (.dvd (s x) (good x) θ) (t x) (u x) := ⟨fun h =>
  T.pieces.internal_h0 (m := fun _ _ => Mark.dvd θ) (w := 0) (fun _ => ⟨rfl, rfl⟩) (fun _ => hs.comp h.internal) (ht.comp h.internal)
    (hu.comp h.internal)⟩

end Internal

namespace Theory
variable (T : Theory I X) (M : Marking X ι A) (t ξ u : I.K)

theorem piece_le : T.piece M t ξ u ≤ T.gen.box M.width t := T.pieces.piece_le M t ξ u
theorem ht_piece : T.Ht ξ (T.piece M t ξ u) (T.height M t ξ u) := T.pieces.ht_piece M t ξ u
theorem height_nonneg : 0 ≤ T.height M t ξ u := (T.ht_piece M t ξ u).nonneg

theorem height_eq : T.height M t ξ u = T.gain M ξ (T.piece M t ξ u) + u * T.rk.dim (T.piece M t ξ u) - T.h0 M t u := rfl

variable {t ξ} in
theorem le_h0 {Y H} (le : Y ≤ T.gen.box M.width t) (h : T.Ht ξ Y H) : T.gain M ξ Y - H + u * T.rk.dim Y ≤ T.h0 M t u :=
  T.pieces.le_h0 M u le h

theorem height_le {H} (h : T.Ht ξ (T.piece M t ξ u) H) : T.height M t ξ u ≤ H := by
  linarith [T.height_eq M t ξ u, T.le_h0 M u (T.piece_le M t ξ u) h]

theorem corank_eq : T.corank M t ξ u = T.rk.gap (T.gen.box M.width t) (T.piece M t ξ u) := (T.rk.gap_of_ge (T.piece_le ..)).symm
theorem corank_nonneg : 0 ≤ T.corank M t ξ u := sub_nonneg.2 (T.rk.mono (T.piece_le ..))
theorem h0_nonneg : 0 ≤ T.h0 M t u := by simpa using T.le_h0 M (t := t) (ξ := 0) u bot_le .bot

theorem gain_piece_le : T.gain M ξ (T.piece M t ξ u) ≤ T.gain M ξ (T.gen.box M.width t) + M.down * T.corank M t ξ u := by
  simpa [corank_eq, T.rk.gap_of_le (T.piece_le ..)] using T.gain_le_add M ξ (T.piece M t ξ u) (T.gen.box M.width t)

variable {u} in
theorem piece_eq_box (h : M.down < u) : T.piece M t ξ u = T.gen.box M.width t := T.eq_of_dim_le (T.piece_le ..) <| by
  have := T.gain_piece_le M t ξ u
  rw [Pretheory.corank] at this
  nlinarith [T.height_eq M t ξ u, T.height_nonneg M t ξ u, T.le_h0 M (ξ := ξ) u le_rfl (.box _ t)]

variable {u} in
theorem piece_eq_bot (h : u < -M.up) : T.piece M t ξ u = ⊥ := .symm <| T.eq_of_dim_le bot_le <| by
  have := T.gain_le_add M ξ (T.piece M t ξ u) ⊥
  simp only [T.gain_bot, Rank.gap_bot, Rank.bot_gap, Rank.dim_bot] at this ⊢
  nlinarith [T.height_eq M t ξ u, T.height_nonneg M t ξ u, T.h0_nonneg M t u]

variable {u} in
theorem h0_eq_gain (h : M.down < u) : T.h0 M t u = T.gain M ξ (T.gen.box M.width t) + u * T.rk.dim (T.gen.box M.width t) := by
  have := T.height_nonneg M t ξ u
  rw [height_eq, T.piece_eq_box M t ξ h] at this
  linarith [T.le_h0 M (ξ := ξ) u le_rfl (.box _ t)]

theorem gain_box : T.gain M ξ (T.gen.box M.width t) = T.degree M t :=
  add_right_cancel ((T.h0_eq_gain M t ξ (lt_add_one _)).symm.trans (T.h0_eq_gain M t 0 (lt_add_one _)))

@[simp] theorem h0_turn (σ) : T.h0 (M.turn σ) t u = T.h0 M t u := T.pieces.h0_turn M σ t u

@[simp] theorem degree_turn (σ) : T.degree (M.turn σ) t = T.degree M t :=
  add_right_cancel (((T.h0_eq_gain (M.turn σ) t 0 (by simp)).symm.trans (T.h0_turn ..)).trans (T.h0_eq_gain M t 0 (lt_add_one _)))

@[simp] theorem h1_turn (σ) : T.h1 (M.turn σ) t u = T.h1 M t u := by simp [Pretheory.h1]

theorem h1_nonneg : 0 ≤ T.h1 M t u := by
  rw [Pretheory.h1, Pretheory.degree]; linarith [T.le_h0 M (ξ := 0) u le_rfl (.box _ t)]

theorem h1_eq : T.h1 M t u = T.gain M ξ (T.piece M t ξ u) - T.degree M t - T.height M t ξ u - u * T.corank M t ξ u := by
  rw [Pretheory.h1, height_eq, Pretheory.corank]; ring

theorem height_le_corank : T.height M t ξ u + T.h1 M t u ≤ (M.down - u) * T.corank M t ξ u := by
  linarith [T.h1_eq M t ξ u, T.gain_piece_le M t ξ u, T.gain_box M t ξ]

theorem ht_piece_bound : T.Ht ξ (T.piece M t ξ u) ((M.up + M.down) * T.rk.dim (T.gen.box M.width t)) := by
  refine (T.ht_piece M t ξ u).mono ?_
  have a := T.height_le_corank M t ξ u
  have b := T.gain_le_add M ξ (T.piece M t ξ u) ⊥
  have c := T.corank_nonneg M t ξ u
  have d := T.rk.dim_nonneg (T.piece M t ξ u)
  simp only [T.gain_bot, Rank.gap_bot, Rank.bot_gap, Pretheory.corank] at a b c
  rcases le_total 0 u with h | h
  · nlinarith [T.h1_nonneg M t u, M.up_nonneg, M.down_nonneg]
  · nlinarith [T.h0_nonneg M t u, T.height_eq M t ξ u, M.up_nonneg, M.down_nonneg]

theorem h0_convex (v) : T.h0 M t u + (v - u) * T.rk.dim (T.piece M t ξ u) ≤ T.h0 M t v := by
  linarith [T.height_eq M t ξ u, T.le_h0 M v (T.piece_le M t ξ u) (T.ht_piece M t ξ u)]

theorem h1_convex (v) : T.h1 M t u + (u - v) * T.corank M t ξ u ≤ T.h1 M t v := by
  unfold Pretheory.h1 Pretheory.corank; linarith [T.h0_convex M t ξ u v]

theorem h1_anti : Antitone (T.h1 M t) := fun v u le => by nlinarith [T.h1_convex M t 0 u v, T.corank_nonneg M t 0 u]

variable {t ξ u} {t' u' H g a : I.K} {Y : T.gen.Noise A} {M' : Marking X ι B} {f : A.Hom B}

theorem h1_eq_zero (t) (h : M.down ≤ u) : T.h1 M t u = 0 := (T.h1_nonneg ..).antisymm' <| by
  nlinarith [T.height_le_corank M t 0 u, T.height_nonneg M t 0 u, T.corank_nonneg M t 0 u]

theorem le_h1 (u) (le : Y ≤ T.gen.box M.width t) (h : T.Ht ξ Y H) :
    T.gain M ξ Y - T.degree M t - H - u * (T.rk.dim (T.gen.box M.width t) - T.rk.dim Y) ≤ T.h1 M t u := by
  rw [Pretheory.h1]; linarith [T.le_h0 M u le h]

section
variable {M}

theorem degree_split {Z H'} (m : M.Maps M' f a) (h : T.Ht ξ Y H) (k : T.Ht ξ Z H') :
    ∃ H₁ H₂, T.Ht ξ (Y.pull f Z) H₁ ∧ T.Ht ξ (Y.map f ⊔ Z) H₂ ∧ T.gain M ξ Y + a * T.gain M' (ξ + a.log) Z + H₁ + H₂ ≤
      T.gain M ξ (Y.pull f Z) + a * T.gain M' (ξ + a.log) (Y.map f ⊔ Z) + H + H' := by
  simpa only [zero_mul, add_zero] using T.pieces.gain_split (c := 0) (δ := 0) (s := .window 0) m h k (by simp)

theorem stable_map (m : M.Maps M' f a) (u u') (le : Y ≤ T.gen.box M.width t) (le' : Y.map f ≤ T.gen.box M'.width t')
    (h : T.Ht ξ Y H) :
    T.gain M ξ Y - H + u * T.rk.dim Y + (a * u' - u) * T.rk.gap (Y.map f) (T.piece M' t' (ξ + a.log) u') ≤ T.h0 M t u := by
  obtain ⟨H₁, H₂, h₁, h₂, sum⟩ := T.degree_split m h ((T.ht_piece M' t' _ u').scale m.pos le_rfl)
  obtain ⟨H₂, rfl⟩ := m.pos.ne'.isUnit.dvd (a := H₂)
  have x := T.le_h0 M u (pull_le.trans le) h₁
  have y := mul_le_mul_of_nonneg_left (T.le_h0 M' u' (sup_le le' (T.piece_le ..)) ((T.ht_unit m.pos).2 h₂)) m.pos.le
  rw [height_eq] at sum
  rw [Rank.gap]
  linear_combination x + y + sum - u * T.rk.dim_pull Y (T.piece M' t' (ξ + a.log) u') f

theorem map_piece_le (m : M.Maps M' f a) (ξ) (le : (T.gen.box M.width t).map f ≤ T.gen.box M'.width t') (lt : u < a * u') :
    (T.piece M t ξ u).map f ≤ T.piece M' t' (ξ + a.log) u' := T.le_iff_gap.2 <| by
  have := T.stable_map m u u' (T.piece_le M t ξ u) ((map_mono (T.piece_le ..)).trans le) (T.ht_piece ..)
  exact nonpos_of_mul_nonpos_right (by linarith [T.height_eq M t ξ u]) (sub_pos.2 lt)

theorem map_piece_le' (m : M.Maps M' f 1) (ξ) (le : (T.gen.box M.width t).map f ≤ T.gen.box M'.width t') (lt : u < u') :
    (T.piece M t ξ u).map f ≤ T.piece M' t' ξ u' := by simpa using T.map_piece_le m ξ le (lt.trans_eq (one_mul _).symm)

end

theorem stable (u g) (le : Y ≤ T.gen.box M.width t) (h : T.Ht ξ Y H) :
    T.gain M ξ Y - H + u * T.rk.dim Y + g * T.rk.gap Y (T.piece M t ξ (u + g)) ≤ T.h0 M t u := by
  simpa using T.stable_map M.maps_id u (u + g) le (map_id.trans_le le) h

theorem stable' (u g) (le : Y ≤ T.gen.box M.width t) (h : T.Ht ξ Y H) :
    T.gain M ξ Y - H + u * T.rk.dim Y + g * T.rk.gap (T.piece M t ξ (u - g)) Y ≤ T.h0 M t u := by
  obtain ⟨H₁, H₂, h₁, h₂, sum⟩ := T.degree_split M.maps_id (T.ht_piece M t ξ (u - g)) h
  simp only [pull_id, map_id, K.log_one, add_zero, height_eq] at h₁ h₂ sum
  rw [Rank.gap]
  linear_combination T.le_h0 M (u - g) (inf_le_right.trans le) h₁ + T.le_h0 M u (sup_le (T.piece_le ..) le) h₂ + sum -
    (u - g) * T.rk.dim_sup_add_inf (T.piece M t ξ (u - g)) Y

theorem smul_piece_le (ξ) {N : I.Z} (le : t + N.size ≤ t') (lt : u < u') : N • T.piece M t ξ u ≤ T.piece M t' ξ u' :=
  T.map_piece_le' (M.maps_id.smul N) ξ (smul_box_le le) lt

theorem piece_mono (ξ) (le : t ≤ t') (lt : u < u') : T.piece M t ξ u ≤ T.piece M t' ξ u' := by
  simpa using T.smul_piece_le M ξ (N := 1) (t := t) (t' := t') (by simpa) lt

theorem dim_piece_turn_le (σ σ' t ξ ξ') (lt : u < u') :
    T.rk.dim (T.piece (M.turn σ) t ξ u) ≤ T.rk.dim (T.piece (M.turn σ') t ξ' u') := by
  have a := T.h0_convex (M.turn σ) t ξ u u'
  have b := T.h0_convex (M.turn σ') t ξ' u' u
  simp only [h0_turn] at a b
  exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 lt)

theorem dim_piece_le (t ξ ξ') (lt : u < u') : T.rk.dim (T.piece M t ξ u) ≤ T.rk.dim (T.piece M t ξ' u') := by
  simpa using T.dim_piece_turn_le M 1 1 t ξ ξ' lt

theorem corank_anti (t ξ ξ') (lt : u < u') : T.corank M t ξ' u' ≤ T.corank M t ξ u := sub_le_sub_left (T.dim_piece_le M t ξ ξ' lt) _

theorem exists_regular (t ξ) (pos : 0 < g) (le : u + 4 * g ≤ u') : ∃ v, u + g < v ∧ v + g < u' ∧
    T.Regular M t v g (8 * g / (u' - u) * (T.corank M t ξ u - T.corank M t ξ u')) := by
  have D : 0 < u' - u := by linarith
  obtain ⟨n, lo, hi⟩ : ∃ n : I.N, (u' - u) / (4 * g) ≤ n.val ∧ n.val - 1 < (u' - u) / (4 * g) :=
    ⟨_, K.le_ceil _, sub_lt_iff_lt_add.2 (K.ceil_lt_add_one (by positivity))⟩
  have n0 : 0 < n.val := lo.trans_lt' (by positivity)
  rw [div_le_iff₀ (by positivity)] at lo
  rw [lt_div_iff₀ (by positivity)] at hi
  obtain ⟨d, e⟩ := n0.ne'.isUnit.dvd (a := u' - u)
  have gd : 2 * g < d := lt_of_mul_lt_mul_left (by linarith) n0.le
  obtain ⟨j, lt, h⟩ := n.exists_small_rise (fun j => T.rk.dim (T.piece M t ξ (u + j.val * d))) (N.val_pos.1 n0)
  simp only [N.val_add, N.val_one, N.val_zero, zero_mul, add_zero, ← e, add_sub_cancel] at h
  refine ⟨u + j.val * d + d / 2, by nlinarith [j.val_nonneg], by nlinarith [N.val_add_one_le lt], fun ξ₁ ξ₂ v hv v' hv' => ?_⟩
  have a := T.dim_piece_le M t ξ₁ ξ (show v < u + (j.val + 1) * d by linarith)
  have b := T.dim_piece_le M t ξ ξ₂ (show u + j.val * d < v' by linarith)
  have c := mul_le_mul_of_nonneg_right (show n.val⁻¹ ≤ 8 * g / (u' - u) by rw [inv_eq_one_div, div_le_div_iff₀ n0 D]; linarith)
    (sub_nonneg.2 (T.corank_anti M t ξ ξ (sub_pos.1 D)))
  rw [← le_inv_mul_iff₀ n0] at h
  unfold Pretheory.corank at c ⊢
  linarith

end Theory
end FiniteCoverTheory.DivisibilityMarkings
