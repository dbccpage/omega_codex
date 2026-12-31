import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.TwistInvariantTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.SlightDivisors

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Robustness.Ranks
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Tests.Mods (row res)
open scoped Grand.GradedComplexes

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' : ℕ} [NeZero d']
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {L : Levels f.lines H H'}
  {E : (X'.self.all.axes H').Mod R} {x B : ℝ} {t : (X'.self.all.axes H').Mod R → ℝ}

local notation "𝐟" => Tests.Cox.form (X'.self.all.cox H')

theorem exists_res_le (k : f.lines.Fits H H') (pos : 0 < x) (s : Finset (ι × Bool)) (a) :
    ∃ C : ℝ, ∀ n ≥ (1 : ℕ), n * row (res (𝐟 (x • ∑ e ∈ s, k.tip e)) E) (a + n • k.ends) ≤ C * n ^ Fintype.card ι := by
  induction s using Finset.cons_induction generalizing a with
  | empty =>
    rw [sum_empty, smul_zero, show 𝐟 0 = 1 by simpa using (X'.self.all.cox H').form_smul (g := 0) le_rfl 0]
    have zero : Limits.IsZero (res 1 E) := .of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ (Tests.Mods.avoids_iff.1 (Tests.Mods.avoids_one _))
    exact ⟨0, fun _ _ => by rw [(isSize_row _).iso zero.isoZero, (isSize_row _).zero]; simp⟩
  | cons e s _ ih =>
  obtain ⟨⟨C, rest⟩, D, one⟩ := And.intro (ih (a + x • k.tip e)) (exists_row_le k (E := res (𝐟 (x • k.tip e)) E) (univ.erase e.1) a)
  refine ⟨D + C, fun n l => ?_⟩
  rw [sum_cons, smul_add, (X'.self.all.cox H').form_add (g := x • k.tip e) (g' := x • ∑ e ∈ s, k.tip e) (smul_nonneg pos.le (tip_fst_nonneg k e))
    (smul_nonneg pos.le (show 0 ≤ (∑ e ∈ s, k.tip e).1 by simpa using sum_nonneg fun e _ => tip_fst_nonneg k e))]
  grw [(isSize_row _).le_add (Tests.Mods.ext_res_mul ..), mul_add, add_mul, Tests.Mods.row_tw, add_right_comm]
  refine add_le_add ?_ (rest n l)
  grw [Lines.Fits.ends, Fintype.sum_prod_type, ← sum_erase_add _ _ (mem_univ e.1), smul_add, ← add_assoc, row_of_nil k (b := e.2) pos (Lift.nil_iff_sec.2 ⟨2, sec_eq_zero_iff.2 (by rw [sq]; exact Tests.Mods.kills_cone ..)⟩),
    one n l, ← card_univ, ← card_erase_add_one (mem_univ e.1)]
  exact le_of_eq (by ring)

theorem Levels.Bounds.blind_test_eq_zero_of_kills_ends (h : L.Bounds R t B) (has : L.Has E) (pos : 0 < x) (kill : Kills (𝐟 (x • L.fits.ends)) (𝟙 E.obj)) : t E = 0 := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · rw [show L.fits.ends = 0 from Fintype.sum_empty _, smul_zero, show 𝐟 0 = 1 by simpa using (X'.self.all.cox H').form_smul (g := 0) le_rfl 0] at kill
    have zero : Limits.IsZero (res 1 E) := .of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ (Tests.Mods.avoids_iff.1 (Tests.Mods.avoids_one _))
    simpa [(isSize_size _).iso zero.isoZero, (isSize_size _).zero] using (h.le le_rfl has).trans (mul_le_mul_of_nonneg_left (Robustness.Hodge.size_le_res kill _) h.1)
  have each (j : ℕ) : ∃ C : ℝ, ∀ n ≥ (1 : ℕ), n * row (res (𝐟 (x • L.fits.ends)) E) (j • (L.h + (n : ℝ) • L.fits.ends)) ≤ C * n ^ Fintype.card ι := by
    obtain rfl | p := j.eq_zero_or_pos
    · exact ⟨_, fun n l => by rw [zero_smul, mul_comm]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ (Nat.one_le_cast.2 l) Fintype.card_ne_zero) ((isSize_row 0).nonneg _)⟩
    obtain ⟨C, le⟩ := exists_res_le (E := E) L.fits pos univ (j • L.h)
    refine ⟨C * j ^ Fintype.card ι / j, fun n l => ?_⟩
    replace le := le (j * n) (Nat.mul_pos p l)
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 p), show j • (L.h + (n : ℝ) • L.fits.ends) = j • L.h + (j * n) • L.fits.ends by module]
    push_cast at le; rw [← Lines.Fits.ends] at le; linear_combination le
  choose C le using each
  refine abs_nonpos_iff.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (B * ∑ j ∈ range (d' + 1), C j)) ((eventually_ge_atTop 1).mono fun n l => ?_))
  have := mul_le_mul_of_nonneg_left (h.le (Nat.one_le_cast.2 l) has) n.cast_nonneg; have B0 := h.1
  grw [Robustness.Hodge.size_le_res kill, size_eq_sum, mul_left_comm _ B, mul_sum, sum_le_sum fun j _ => le j n l, ← sum_mul] at this
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (a := (n : ℝ) ^ Fintype.card ι) (by linear_combination this) (by positivity)

theorem Levels.Bounds.holds (h : L.Bounds R t B) (pos : 0 < B) (steady : L.IsSteady R t) {n n'} : L.Holds R n n' t B :=
  have key (E : (X'.self.all.axes H').Mod R) : |0| ≤ L.norm B n' * (1 / 2 ^ n) * size (L.pol n') E :=
    abs_zero.trans_le (mul_nonneg (mul_nonneg h.norm_nonneg (by positivity)) (size_nonneg ..))
  ⟨pos, h.add, fun _ _ _ => h.abs_le, fun c _ E has => by rw [steady c has, sub_self]; exact key E, fun E has k => h.blind_test_eq_zero_of_kills_ends has (by simp) k ▸ key E⟩

end FormsAsCovers.Summit.Far.Line
