import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.AffineHilbertFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.TwistLipschitz

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration
open Grand.Limit (Divisors)
open Tests.Mods (res)
open FormsAsCovers.Shear (tw)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' : ℕ} [NeZero d']
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} (k : f.lines.Fits H H')
  {E : (X'.self.all.axes H').Mod R} {x B : ℝ}
local notation "row" => Tests.Mods.row
local notation "eqn" => Tests.Cox.form (X'.self.all.cox H')

theorem row_tips (E : (X'.self.all.axes H').Mod R) (i b a) : row E (a + k.tip (i, b)) = row E (a + k.tip (i, !b)) := by
  suffices row E (a + k.tip (i, true)) = row E (a + k.tip (i, false)) by cases b; exacts [this.symm, this]
  have p : f.lines.unit (-Pi.single i 1) ∈ X'.self.all.sec ↑(k.tip (i, false) - k.tip (i, true)) := by simpa using k.unit_back (c := 1) i
  have q : f.lines.unit (Pi.single i 1) ∈ X'.self.all.sec ↑(k.tip (i, true) - k.tip (i, false)) :=
    X'.self.sec_le (le_of_eq (by rw [← k.tip_true_sub_tip_false]; push_cast; module)) (f.lines.unit_single i 1)
  have back (M : GrMod (X'.self.all.deg H') (GenericFibreTheory.Rational.Spaces R)) {g g' : Deg H'} {u v} (m : u ∈ X'.self.all.sec ↑(g - g')) (n : v ∈ X'.self.all.sec ↑(g' - g)) (e : v * u = 1) :
      M.act (a + g') (a + g) (X'.self.all.of (g - g') u) ≫ M.act _ (a + g') (X'.self.all.of (g' - g) v) = 𝟙 _ := by
    rw [M.act_comp (by rw [add_sub_add_left_eq_sub]; exact of_mem ..), ← of_mul n m (by abel : g' - g + (g - g') = 0), e, of_one, M.act_one]
  refine congrArg (finiteSupportSum · |>.toReal) (funext fun j => (ENNReal.toReal_eq_toReal_iff' (Large.cohomologyLength_ne_top₂ E.2 _ j) (Large.cohomologyLength_ne_top₂ E.2 _ j)).1 ?_)
  simpa only [Language.Thick.len_coh] using len_congr ⟨_, _, back (Language.Thick.coh j E) p q (f.lines.unit_neg _).2, back _ q p (f.lines.unit_neg _).1⟩

theorem row_of_nil {i b} (pos : 0 < x) (nil : Large.Nil (eqn (x • k.tip (i, b))) E.obj) (a) (n : ℕ) : row E (a + n • ∑ b, k.tip (i, b)) = row E a := by
  have off := Tests.Mods.avoids_of_nil (y := eqn ((1 : ℝ) • k.tip (i, !b))) ((X'.self.all.cox H').noZero (by exact (inf_comm ..).trans (tips_apart k i b pos.le zero_le_one))) nil
  have one a c : row E (a + k.tip (i, c)) = row E a := by
    have : row E (a + k.tip (i, !b)) = row E a := by simpa using ((isSize_row a).iso off.iso).symm
    obtain rfl | rfl := c.eq_or_eq_not b; exacts [(row_tips ..).trans this, this]
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ← add_assoc, ← ih]; generalize a + _ = c; rw [Fintype.sum_bool, ← add_assoc, one, one]

theorem exists_row_le (s : Finset ι) (a) : ∃ C : ℝ, ∀ n ≥ (1 : ℕ), row E (a + n • ∑ i ∈ s, ∑ b, k.tip (i, b)) ≤ C * n ^ #s := by
  induction s using Finset.cons_induction generalizing E with
  | empty => exact ⟨row E a, by simp⟩
  | cons i s _ ih =>
  let y := eqn ((2 : ℝ) • k.tip (i, true))
  have line b (n : ℕ) : row E (b + n • ∑ b, k.tip (i, b)) ≤ row E b + n * row (res y E) b := by
    induction n with
    | zero => simp
    | succ n ih =>
    have := (isSize_row (b + n • ∑ b, k.tip (i, b))).le_add (Tests.Mods.ext_res y E)
    rw [row_of_nil k (E := res y E) two_pos (Grand.GradedComplexes.nil_cone y E.obj), Tests.Mods.row_tw, show y.g = _ from two_smul ℝ _, ← add_assoc, row_tips k E i true] at this
    rw [succ_nsmul, ← add_assoc]; generalize b + n • _ = c at *
    rw [Fintype.sum_bool, ← add_assoc]; push_cast; exact this.trans (by linarith)
  obtain ⟨⟨C, p⟩, D, q⟩ := And.intro (ih (E := E)) (ih (E := res y E))
  refine ⟨C + D, fun n l => ?_⟩
  grw [sum_cons, smul_add, add_comm (n • _), ← add_assoc, line, le_mul_of_one_le_left ((isSize_row _).nonneg E) (Nat.one_le_cast.2 l), p n l, q n l, card_cons]
  exact le_of_eq (by ring)

variable {L : Levels f.lines H H'}

theorem sec_eq_zero_iff {y : Form (X'.self.all.deg H')} : Shear.sec y.cen y.g E = 0 ↔ Grand.GradedComplexes.Kills y (𝟙 E.obj) :=
  (Grand.GradedComplexes.kills_id.trans ⟨fun e => ObjectProperty.hom_ext _ e, congrArg InducedCategory.Hom.hom⟩).symm

theorem Levels.Has.tw (h : L.Has E) (g) : L.Has ((tw _ _ g).obj E) :=
  ⟨h.1.twist (X'.self.all.rich H').toAmple g, fun y m => sec_eq_zero_iff.2 (Tests.Mods.kills_twist_obj.2 (sec_eq_zero_iff.1 (h.2 y m)))⟩

theorem Levels.Has.res (h : L.Has E) (z) : L.Has (res z E) :=
  ⟨squeeze_zero (fun _ => (size_nonneg ..).trans_eq (size_polar _)) (fun _ => by
    simp only [← size_polar]; exact (isSize_size _).le₃ (Infinity.Thickness.ext_of _ (Tests.Mods.ext_res z E))) ((Tendsto.add h.1 (h.tw z.g).1).mono_right (by simp)),
    fun y m => sec_eq_zero_iff.2 (Robustness.Inner.kills_res (sec_eq_zero_iff.1 (h.2 y m)) z)⟩

variable {t : (X'.self.all.axes H').Mod R → ℝ} (h : L.Bounds R t B)
include h

theorem Levels.Bounds.eq_zero {e} (has : L.Has E) (pos : 0 < x) (nil : Large.Nil (eqn (x • L.fits.tip e)) E.obj) : t E = 0 := by
  let s := univ.erase e.1
  have each (j : ℕ) : ∃ C : ℝ, ∀ n ≥ (1 : ℕ), row E (j • (L.h + (n : ℝ) • L.fits.ends)) ≤ C * n ^ #s := by
    obtain rfl | p := j.eq_zero_or_pos
    · exact ⟨row E 0, fun n l => by rw [zero_smul]; exact le_mul_of_one_le_right ((isSize_row _).nonneg E) (one_le_pow₀ (Nat.one_le_cast.2 l))⟩
    obtain ⟨C, le⟩ := exists_row_le L.fits (E := E) s (j • L.h)
    refine ⟨C * j ^ #s, fun n l => le_of_eq_of_le ?_ ((le (j * n) (Nat.mul_pos p l)).trans_eq (by push_cast; ring))⟩
    refine .trans (congrArg _ ?_) (row_of_nil L.fits pos nil _ (j * n))
    rw [Lines.Fits.ends, Fintype.sum_prod_type, ← sum_erase_add _ _ (mem_univ e.1)]; unfold s; module
  choose C le using each
  refine abs_nonpos_iff.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (B * ∑ j ∈ range (d' + 1), C j)) ((eventually_ge_atTop 1).mono fun n l => ?_))
  have := h.le (Nat.one_le_cast.2 l) has; have B0 := h.1
  grw [size_eq_sum, sum_le_sum fun j _ => le j n l, ← sum_mul, ← card_univ, ← card_erase_add_one (mem_univ e.1)] at this
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (a := (n : ℝ) ^ #s) (by unfold s at *; linear_combination this) (by positivity)

theorem Levels.Bounds.isSteady : L.IsSteady R t := fun c => by
  have up {x : ℝ} (p : 0 < x) e {E} (has : L.Has E) : t ((tw _ _ (x • L.fits.tip e)).obj E) = t E :=
    (h.add (Tests.Mods.ext_res (eqn _) E) has (has.tw _) (has.res _)).trans (by rw [h.eq_zero (has.res _) p (Grand.GradedComplexes.nil_cone _ E.obj), add_zero])
  have congr {E F} (i : E ≅ F) (p : L.Has E) (q : L.Has F) : t E = t F :=
    have s := has_iff.1 (((has_iff (n := 0)).2 p).sum (has_iff.2 p))
    add_right_cancel ((h.add (.biprod E E) p s p).symm.trans (h.add ((IsExt.biprod E E).of_iso i (.refl _) (.refl _)) q s p))
  have zero {E} (has : L.Has E) := congr (Tests.Mods.twZero E rfl) (has.tw 0) has
  have add {E} (has : L.Has E) a b : t ((tw _ _ (a + b)).obj E) = t ((tw _ _ b).obj ((tw _ _ a).obj E)) := congr (Tests.Mods.twAdd E rfl).symm (has.tw _) ((has.tw _).tw _)
  refine sum_induction _ (fun g => ∀ ⦃E⦄, L.Has E → t ((tw _ _ g).obj E) = t E) (fun a b p q E has => by rw [add has, q (has.tw _), p has]) (fun _ => zero) fun e _ E has => ?_
  obtain l | l | l := lt_trichotomy (c e) 0
  · rw [← up (neg_pos.2 l) e (has.tw _), ← add has, ← add_smul, add_neg_cancel, zero_smul, zero has]
  · rw [l, zero_smul, zero has]
  exact up l e has

end FormsAsCovers.Summit.Far.Line
