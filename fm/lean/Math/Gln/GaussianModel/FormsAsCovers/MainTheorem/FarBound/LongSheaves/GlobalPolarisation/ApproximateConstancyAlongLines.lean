import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.BlindEndIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.CuttingAndGluing

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration
open Grand.Limit (Divisors)
open Tests.Mods (res)
open FormsAsCovers.Shear (tw)
open scoped Grand.GradedComplexes

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n q : ℕ} [NeZero d']
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} (k : f.lines.Fits H H')
  {E : (X'.self.all.axes H').Mod R} {x y : ℝ}

local notation "row" => Tests.Mods.row
local notation "eqn" => Tests.Cox.form (X'.self.all.cox H')
local notation "𝐀" => X'.self.all.rich H'

theorem row_twice (E : (X'.self.all.axes H').Mod R) (i a) (K : ℕ) : row E (a + (2 * K : ℝ) • k.tip (i, true)) = row E (a + K • ∑ b, k.tip (i, b)) := by
  induction K generalizing a with
  | zero => simp
  | succ K ih =>
  refine .trans (congrArg _ (by module)) ((row_tips k E i true (a + (2 * K : ℝ) • k.tip (i, true) + k.tip (i, true))).trans
    (.trans (congrArg _ ?_) ((ih (a + ∑ b, k.tip (i, b))).trans (congrArg _ (by module)))))
  rw [Fintype.sum_bool, Bool.not_true]; module

theorem nil_res (y) (E : (X'.self.all.axes H').Mod R) : Large.Nil y (res y E).obj := Lift.nil_iff_sec.2 ⟨2, sec_eq_zero_iff.2 (by rw [sq]; exact Tests.Mods.kills_cone ..)⟩

theorem size_cone {h g : Deg H'} (nef : h ∈ (𝐀).nef) (dom : Dom 𝐀 (x • h) g) (E : (X'.self.all.axes H').Mod R) : size h (res (eqn g) E) ≤ (1 + cost d' x) * size h E := by
  rw [size_res]; exact loss_le_size (A := 𝐀) nef dom _ E

set_option maxHeartbeats 600000 in
theorem row_le_pow {h a : Deg H'} {K : ℕ} (nef : h ∈ (𝐀).nef) (K0 : 0 < K) (tips : ∀ i, Dom 𝐀 ((2 : ℝ) • h) ((2 * K : ℝ) • k.tip (i, true))) (dom : Dom 𝐀 (x • h) a) (s : Finset ι) :
    row E (a + (n * K) • ∑ i ∈ s, ∑ b, k.tip (i, b)) ≤ ((1 + cost d' 2) * (n + 1)) ^ #s * (cost d' x * size h E) := by
  induction s using Finset.cons_induction generalizing E with
  | empty => simpa using row_le nef dom E
  | cons i s _ ih =>
  let y := eqn ((2 * K : ℝ) • k.tip (i, true))
  have line b (n : ℕ) : row E (b + (n * K) • ∑ b, k.tip (i, b)) ≤ row E b + n * row (res y E) b := by
    induction n with
    | zero => simp
    | succ n ih =>
    have := (isSize_row (b + (n * K) • ∑ b, k.tip (i, b))).le_add (Tests.Mods.ext_res y E)
    rw [row_of_nil k (E := res y E) (x := 2 * K) (by positivity) (nil_res y E), Tests.Mods.row_tw, show y.g = (2 * K : ℝ) • k.tip (i, true) from rfl, row_twice] at this
    rw [add_one_mul, add_nsmul, ← add_assoc]; push_cast; exact this.trans (by linarith)
  have := cost_twist_constant_pos d' 2; have := cost_twist_constant_pos d' x; have := size_nonneg h E
  grw [sum_cons, smul_add, add_comm ((n * K) • _), ← add_assoc, line, ih, ih, show size h (res y E) ≤ _ from size_cone nef (tips i) E, card_cons, pow_succ, ← sub_nonneg]
  have : 0 ≤ ((1 + cost d' 2) * (n + 1)) ^ #s := by positivity
  generalize ((1 + cost d' 2) * (n + 1)) ^ #s = u at this; ring_nf; positivity

namespace Levels
variable (L : Levels f.lines H H')

theorem dom_pol_tip_of_abs_le (e) (y0 : 0 ≤ y) (l : |x| ≤ y * 4 ^ n) : Dom 𝐀 (y • L.pol n) (x • L.fits.tip e) :=
  ((L.fits.dom_offset (c := Pi.single e x) (x := y * 4 ^ n) fun a => by by_cases a = e <;> simp [*]).mono
    (by rw [pol, smul_add, smul_smul, add_sub_cancel_right]; exact (𝐀).nef.smul_mem y0 L.ample.nef)).congr rfl (by simp [Lines.Fits.offset, Pi.single_apply])

theorem size_end {e} (pos : 0 < x) (nil : Large.Nil (eqn (x • L.fits.tip e)) E.obj) :
    size (L.pol (n + q)) E ≤ (d' + 1) * (((1 + cost d' 2) * ((d' + 1) * 4 ^ q)) ^ (Fintype.card ι - 1) * (cost d' d' * size (L.pol n) E)) := by
  refine (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ _ fun j m => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, Nat.cast_succ]))
  have le := mem_range_succ_iff.1 m; have := cost_twist_constant_pos d' 2; have := cost_twist_constant_pos d' d'; have := size_nonneg (L.pol n) E
  have dom : Dom 𝐀 (L.pol n) L.h := .of_nef L.ample.nef (by rw [pol, add_sub_cancel_left]; exact PointedCone.smul_mem _ (by simp) L.fits.convex_ends)
  refine le_of_eq_of_le (.trans (congrArg _ ?_) (row_of_nil L.fits pos nil _ (j * 4 ^ q * 4 ^ n))) ((row_le_pow L.fits (n := j * 4 ^ q) (K := 4 ^ n) (L.ample_pol n).nef (by simp)
    (fun _ => L.dom_pol_tip_of_abs_le _ zero_le_two (by simp)) ((dom.smul j.cast_nonneg).of_le (L.ample_pol n).nef (Nat.cast_le.2 le)) (univ.erase e.1)).trans ?_)
  · rw [pol, Lines.Fits.ends, Fintype.sum_prod_type, ← sum_erase_add _ _ (mem_univ e.1)]; module
  rw [card_erase_of_mem (mem_univ _), card_univ, add_one_mul]; push_cast; gcongr; exact one_le_pow₀ (by simp)

end Levels

variable (ι d') in
set_option maxHeartbeats 800000 in
theorem exists_drift (N : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {P P' R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Ring R] [Algebra ℚ R] [BigLength R] {d} {X : Summit.Model P d} {X' : Summit.Model P' d'}
    {f : Product ι X X'} {H H'} {L : Levels f.lines H H'} {t : Test H'} {B n q}, 0 ≤ B →
    (∀ E : (X'.self.all.axes H').Mod R, L.Has E → |t E.obj.chi| ≤ L.norm B (n + q) * size (L.pol (n + q)) E) → ∀ {c : ι × Bool → ℝ}, (∀ e, |c e| ≤ N * 4 ^ n) →
      ∀ {E : (X'.self.all.axes H').Mod R}, L.Has E → |t ((tw _ _ (L.fits.offset c)).obj E).obj.chi - t E.obj.chi| ≤ L.norm B n * (C / 4 ^ q) * size (L.pol n) E := by
  have := cost_twist_constant_pos d' 2; have := cost_twist_constant_pos d' d'; have c0 := cost_twist_constant_pos d' N
  obtain ⟨A, A0, eq⟩ : ∃ A > (0 : ℝ), (d' + 1) * ((1 + cost d' 2) * (d' + 1)) ^ (Fintype.card ι - 1) * cost d' d' = A := ⟨_, by positivity, rfl⟩
  refine ⟨A * (1 + cost d' N) ^ 2 * (1 + cost d' N) ^ Fintype.card (ι × Bool), by positivity, ?_⟩
  intro P P' R _ _ _ _ _ _ d X X' f H H' L t B n q B0 le c small
  have nef := (L.ample_pol n).nef; have a0 : 0 ≤ L.norm B n := div_nonneg B0 (by simp)
  let Ok (g : Deg H') (a : ℝ) := ∀ {E : (X'.self.all.axes H').Mod R}, L.Has E → |t ((tw _ _ g).obj E).obj.chi - t E.obj.chi| ≤ L.norm B n * (a / 4 ^ q) * size (L.pol n) E
  have twice (E : (X'.self.all.axes H').Mod R) a b : ((tw _ _ b).obj ((tw _ _ a).obj E)).obj.chi = ((tw _ _ (a + b)).obj E).obj.chi :=
    funext fun _ => by simp only [Frame.chi_shift, add_assoc, add_comm a]
  have none (E : (X'.self.all.axes H').Mod R) : ((tw _ _ 0).obj E).obj.chi = E.obj.chi := funext fun _ => by rw [Frame.chi_shift, add_zero]
  have zero {a} (p : 0 ≤ a) : Ok 0 a := fun {E} _ => by have := size_nonneg (L.pol n) E; rw [none, sub_self, abs_zero]; positivity
  have up {x : ℝ} e (pos : 0 < x) (l : |x| ≤ N * 4 ^ n) : Ok (x • L.fits.tip e) (A * (1 + cost d' N)) := fun {E} has => by
    have top : 0 ≤ L.norm B (n + q) := div_nonneg B0 (by simp)
    refine (congrArg abs (sub_eq_of_eq_add' (Scales.test_ext t (Tests.Mods.ext_res ((X'.self.all.cox H').form (x • L.fits.tip e)) E)))).trans_le ((le _ (has.res _)).trans ?_)
    grw [L.size_end (E := res ((X'.self.all.cox H').form (x • L.fits.tip e)) E) (e := e) (n := n) (q := q) pos (nil_res _ E), size_cone nef (L.dom_pol_tip_of_abs_le e N.cast_nonneg l) E, ← eq]
    obtain ⟨k, card⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 ⟨e.1⟩)
    simp only [Levels.norm, card, Nat.add_sub_cancel, pow_add, mul_pow]; apply le_of_eq; field_simp
  have one e : Ok (c e • L.fits.tip e) (A * (1 + cost d' N) ^ 2) := fun {E} has => by
    have := size_nonneg (L.pol n) E
    obtain l | l | l := lt_trichotomy (c e) 0
    · have back := up e (neg_pos.2 l) (by simpa using small e) (has.tw (c e • L.fits.tip e))
      rw [twice, ← add_smul, add_neg_cancel, zero_smul, none, abs_sub_comm] at back
      grw [back, size_tw nef (L.dom_pol_tip_of_abs_le e N.cast_nonneg (small e)), ← sub_nonneg]; ring_nf; positivity
    · rw [l, zero_smul]; exact zero (by positivity) has
    grw [up e l (small e) has, ← le_self_pow₀ (by linarith) two_ne_zero]
  suffices ∀ s : Finset _, Ok (∑ e ∈ s, c e • L.fits.tip e) (A * (1 + cost d' N) ^ 2 * (1 + cost d' N) ^ #s) from @this univ
  intro s
  induction s using Finset.cons_induction with
  | empty => exact zero (by positivity)
  | cons e s _ ih =>
  intro E has
  have := size_nonneg (L.pol n) E
  grw [sum_cons, ← twice, abs_sub_le _ (t ((tw _ _ (c e • L.fits.tip e)).obj E).obj.chi), ih (has.tw _), size_tw nef (L.dom_pol_tip_of_abs_le e N.cast_nonneg (small e)),
    (one e has).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := #s) (le_add_of_nonneg_right c0.le))), card_cons]
  exact le_of_eq (by ring)

variable (ι d') in
set_option maxHeartbeats 800000 in
theorem blind_exists_norm_mul_size_le [Nonempty ι] : ∃ C ≥ (0 : ℝ), ∀ {P P' R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Ring R] [Algebra ℚ R] [BigLength R] {d} {X : Summit.Model P d}
    {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {L : Levels f.lines H H'} {B n} (q) {E : (X'.self.all.axes H').Mod R}, 0 ≤ B →
    Grand.GradedComplexes.Kills ((X'.self.all.cox H').form ((4 ^ n : ℝ) • L.fits.ends)) (𝟙 E.obj) → L.norm B (n + q) * size (L.pol (n + q)) E ≤ L.norm B n * (C / 4 ^ q) * size (L.pol n) E := by
  have := cost_twist_constant_pos d' 2; have := cost_twist_constant_pos d' d'; have c0 := cost_twist_constant_pos d' 1
  obtain ⟨A, A0, eq⟩ : ∃ A > (0 : ℝ), (d' + 1) * ((1 + cost d' 2) * (d' + 1)) ^ (Fintype.card ι - 1) * cost d' d' * (1 + cost d' 1) = A := ⟨_, by positivity, rfl⟩
  refine ⟨(1 + cost d' 1) ^ Fintype.card (ι × Bool) * A, by positivity, ?_⟩
  intro P P' R _ _ _ _ _ _ d X X' f H H' L B n q E B0 kill
  have := size_nonneg (L.pol n) E; have top : 0 ≤ L.norm B (n + q) := div_nonneg B0 (by simp); have pos : (0 : ℝ) < 4 ^ n := by simp
  suffices ∀ s : Finset _, size (L.pol (n + q)) (res ((X'.self.all.cox H').form ((4 ^ n : ℝ) • ∑ e ∈ s, L.fits.tip e)) E) ≤
      (1 + cost d' 1) ^ #s * (A * (4 ^ q) ^ (Fintype.card ι - 1) * size (L.pol n) E) by
    refine (mul_le_mul_of_nonneg_left ((Robustness.Hodge.size_le_res kill _).trans (this univ)) top).trans_eq ?_
    obtain ⟨k, card⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := ι))
    simp only [Levels.norm, card_univ, card, Nat.add_sub_cancel, pow_add, mul_pow]; field_simp
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    rw [sum_empty, smul_zero, show (X'.self.all.cox H').form 0 = 1 by simpa using (X'.self.all.cox H').form_smul (g := 0) le_rfl 0]
    have zero : Limits.IsZero (res 1 E) := .of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ (Tests.Mods.avoids_iff.1 (Tests.Mods.avoids_one _))
    rw [(isSize_size _).iso zero.isoZero, (isSize_size _).zero]; positivity
  | cons e s _ ih =>
  rw [sum_cons, smul_add, (X'.self.all.cox H').form_add (g := (4 ^ n : ℝ) • L.fits.tip e) (g' := (4 ^ n : ℝ) • ∑ e ∈ s, L.fits.tip e) (smul_nonneg pos.le (tip_fst_nonneg _ e))
    (smul_nonneg pos.le (show 0 ≤ (∑ e ∈ s, L.fits.tip e).1 by simpa using sum_nonneg fun e _ => tip_fst_nonneg L.fits e))]
  refine ((isSize_size _).le_add (Tests.Mods.ext_res_mul ..)).trans ((add_le_add (b := (1 + cost d' 1) ^ #s * (A * (4 ^ q) ^ (Fintype.card ι - 1) * size (L.pol n) E)) ?_
    ((size_tw (L.ample_pol _).nef (L.dom_pol_tip_of_abs_le e zero_le_one (by simpa using pow_le_pow_right₀ (by simp) le_self_add)) _).trans (mul_le_mul_of_nonneg_left ih c0.le))).trans_eq (by rw [card_cons]; ring))
  grw [L.size_end (e := e) (n := n) (q := q) pos (nil_res _ E), size_cone (L.ample_pol n).nef (L.dom_pol_tip_of_abs_le (x := 4 ^ n) e zero_le_one (by simp)) E, ← one_le_pow₀ (n := #s) (le_add_of_nonneg_right c0.le), ← eq]
  simp only [mul_pow]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Line
