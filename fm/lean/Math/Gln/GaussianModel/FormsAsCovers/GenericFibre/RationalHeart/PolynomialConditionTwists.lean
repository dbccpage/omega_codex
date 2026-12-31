import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HighTwistNarrow
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Roof.RegularSheafSlopes
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.HilbertComplexes

noncomputable section
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes FormsAsCovers.Hall.Angles.Regular
open FormsAsCovers.Tests (Ample)

variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {g g' u : G} {M : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {θ : ℝ} (A : Ample 𝔸)

section
open FormsAsCovers.Tests.Mods
variable (m : σ.Raises σ.toSlicing (tw (-u)).obj (π / 8))
include m

private theorem step (h : g ∈ A.nef) (e : g + g' = u) (b : σ.below θ M) (k : ∀ i ≤ r, σ.below (θ + 1) ((tw (i • g')).obj M)) (j : ℕ) :
    σ.below θ ((tw (j • g)).obj M) := by
  obtain ⟨N, rfl, K⟩ := A.koszul h M
  induction j using Nat.strong_induction_on with | _ j ih =>
  obtain _ | j := j
  · exact b.of_iso (twZero _ (by simp)).symm
  refine K.below fun n l => ?_
  obtain c | c := le_or_gt n j
  · obtain ⟨i, rfl⟩ := exists_add_of_le c
    rw [show (n + i + 1) • g - (n + 1) • g = i • g by module]
    exact (ih i (by omega)).mono (le_add_of_nonneg_right (by positivity))
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt c
    refine ((raises_nsmul m (i + 1) (k (i + 1) (by omega))).of_iso (twAdd _ (by rw [← e]; module))).mono ?_
    push_cast; nlinarith [two_le_pi, i.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]

private theorem raises_small (h : g ∈ A.nef) (h' : u - g ∈ A.nef) (b : σ.below θ M) (j : ℕ) : σ.below θ ((tw (j • g)).obj M) := by
  have ev (X : 𝔸.Mod R) : ∀ᶠ n : ℕ in .atTop, σ.below (θ + n) X :=
    let ⟨t, b⟩ := σ.exists_below X; (tendsto_natCast_atTop_atTop.eventually_ge_atTop (t - θ)).mono fun _ _ => b.mono
  obtain ⟨n, k⟩ := ((Set.finite_Iic r).eventually_all.2 fun i _ => (ev ((tw (i • g)).obj M)).and (ev ((tw (i • (u - g))).obj M))).exists
  refine step A m h (add_sub_cancel ..) b (fun i l => ?_) j
  induction n with
  | zero => exact (k i l).2.mono (by simp)
  | succ n ih =>
    have b := b.mono (le_add_of_nonneg_right n.cast_nonneg)
    rw [Nat.cast_succ, ← add_assoc] at k
    exact ih fun i _ => ⟨step A m h (add_sub_cancel ..) b (fun i l => (k i l).2) i, step A m h' (sub_add_cancel ..) b (fun i l => (k i l).1) i⟩

end

open FormsAsCovers.Shear FormsAsCovers.Labels

theorem deg_eq (d : Divisible 𝔸) (a : ℚ) : d.deg a = (a : ℝ) • 𝔸.h := by simpa [d.one] using map_ratCast_smul d.deg ℚ ℝ a 1

theorem exists_unit (r : ℕ) (K : ℝ) : ∃ a : ℚ, Narrow r K a ∧ (a : ℝ) < 1 / 4 / speed r K :=
  have _ := two_le_speed r K; exists_narrow r K (by positivity)

noncomputable def smallUnit (r : ℕ) (K : ℝ) : ℚ := (exists_unit r K).choose

theorem smallUnit_pos (r K) : 0 < smallUnit r K := (exists_unit r K).choose_spec.1.1

theorem exists_fits [Algebra ℚ R] {d : Divisible 𝔸} {z K C} (good : Hall.Angles.Regular.Good (s := d.setting R one_pos) σ z K) (pt : Points z 0)
    (pC : 0 < C) (size : ∀ X, σ.mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * σ.mass X) :
    ∃ a, a = smallUnit r K ∧ ∃ (nef : d.deg a ∈ A.nef) (β steps : _), (perfect R A nef).Fits σ β steps ∧
      ∀ E, σ.Between (-1) 1 E → Slopes σ (fun E => Shear.rank σ ((tw 𝔸 R (d.deg a)).obj E)) (1 / 2) 2 E := by
  have := pi_gt_three; have := pi_le_four; have sp := two_le_speed r K
  obtain ⟨n, small⟩ := (exists_unit r K).choose_spec
  generalize eq : (exists_unit r K).choose = a at n small
  replace small := ((lt_div_iff₀' (by positivity)).1 small).le
  have pa : (0 : ℝ) < a := mod_cast n.1
  have nef : d.deg (1 * a) ∈ A.nef := by rw [deg_eq, one_mul]; exact A.nef.smul_mem pa.le A.mem
  have turns := good.turns a (ε := 1 / 4) (by rwa [abs_of_pos pa])
  have down : σ.Raises σ.toSlicing (tw 𝔸 R (-d.deg (1 * a))).obj (π / 8) := by
    rw [← map_neg, ← mul_neg]; exact (good.turns (-a) (ε := π / 8) (by rw [Rat.cast_neg, abs_neg, abs_of_pos pa]; linarith)).1
  have positive : (perfect R A nef).Positive σ := fun c θ E p b => by
    obtain ⟨k, l⟩ := exists_nat_gt c
    have o := p.trans_lt l
    have := raises_small A down (A.nef.smul_mem (div_nonneg p o.le) nef)
      (by simpa only [sub_smul, one_smul] using A.nef.smul_mem (sub_nonneg.2 ((div_le_one o).2 l.le)) nef) b k
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ o.ne'] at this
  have mild : σ.Raises σ.toSlicing (tw 𝔸 R ((-1 : ℝ) • d.deg (1 * a))).obj 1 := by rw [neg_one_smul]; exact down.mono
  let L : ℝ := C * 2 ^ Tests.Mods.twistCostConstant r * C
  have pL : 0 < L := by positivity
  have mass (c : ℝ) (m : c ∈ Icc 0 1) E : σ.mass ((tw 𝔸 R (c • d.deg (1 * a))).obj E) ≤ L * σ.mass E := by
    have k := A.nef.smul_mem (r := 1 - c * a) (by nlinarith [m.2]) A.mem
    grw [(size _).1, Tests.Mods.norm_tw_le A le_rfl (add_mem (nsmul_mem A.mem 1) (A.nef.smul_mem m.1 nef))
      (by simpa [deg_eq, sub_smul, mul_smul] using k) (.refl _), (size E).2]
    exact le_of_eq (by push_cast; ring)
  choose! steps pos slow using fun w p => exists_steps.{1, 1} (w := w) r L p
  obtain ⟨β, b, drop⟩ := pt.exists_drop good n (π / 2) (by simp)
  have := b.1; have := b.2
  have steep : Steep σ (fun E => Shear.rank σ ((tw 𝔸 R (d.deg (1 * a))).obj E)) (β / 4) := fun E e => by
    have m := (σ.mass_iso ((d.setting R one_pos).cancel (a := a) (b := -a) E)).ge.trans (good.mass_twist n.neg _)
    have k := mass_le_rank (σ := σ) (β := β) ⟨(turns.above e.1).mono, (drop E).1 e.2.mono⟩ ⟨b.1.le, by linarith⟩
    linear_combination β / 4 * m + k / 2
  refine ⟨1 * a, (one_mul a).trans eq.symm, nef, min (β / 4) L⁻¹, steps, ⟨positive, ⟨by positivity, min_le_of_left_le (by linarith)⟩, mild,
    fun p => ⟨pos _ p, slow _ p _ positive mild mass⟩,
    fun m E => (mul_le_mul_of_nonneg_right (min_le_right ..) (σ.mass_nonneg _)).trans ((inv_mul_le_iff₀ pL).2 (mass _ m E)),
    by simpa only [perfect_T, one_smul] using steep.mono (min_le_left _ L⁻¹)⟩, fun E => ?_⟩
  refine Roofs.slopes_of_close (good.speed.up (speed_nonneg ..) n.1.le) (fun _ _ h => (turns.above h).mono) fun θ X => ?_
  refine .trans ?_ ((good.near (a := a) (by rw [abs_of_pos pa]; nlinarith) X).trans
    (mul_le_mul_of_nonneg_right (by rw [abs_of_pos pa]; linarith) (σ.mass_nonneg X)))
  have k (z : ℂ) : |cos θ * z.re + sin θ * z.im| ≤ ‖z‖ := by
    rw [← z.norm_mul_cos_arg, ← z.norm_mul_sin_arg, mul_left_comm, mul_left_comm (sin θ), ← mul_add, ← cos_sub, abs_mul, abs_norm]
    exact mul_le_of_le_one_right (norm_nonneg z) (abs_cos_le_one _)
  refine le_of_eq_of_le (congrArg _ ?_) (k (σ.Z X - σ.Z ((tw 𝔸 R (d.deg (1 * a))).obj X)))
  rw [Stability.proj, Stability.proj, Complex.sub_re, Complex.sub_im]; ring

end FormsAsCovers.GenericFibreTheory.Rational
