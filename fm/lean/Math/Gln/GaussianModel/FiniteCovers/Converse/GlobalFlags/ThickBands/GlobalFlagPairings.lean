import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.PairingStability
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main

noncomputable section
namespace FiniteCoverTheory.Converse.Thick
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open Probes.FlagTruncation (trunc)

variable {L : Lin} [World L] {Z Z' : Flow} {x ξ γ N b : ℝ} {V V' y : L.SubspaceFlag} {F F' Y Y' : Z → L.SubspaceFlag}

theorem pow_gap (l : 10 ^ 5 ≤ x) (a b : ℕ) (k : a < b := by decide) : 0 < (x ^ b)⁻¹ ∧ 10 ^ 5 * (x ^ b)⁻¹ ≤ (x ^ a)⁻¹ := by
  have p : 0 < x := by linarith
  refine ⟨by positivity, ?_⟩
  grw [← pow_le_pow_right₀ (by linarith) (Nat.add_one_le_of_lt k), l]; apply le_of_eq; field_simp; ring

theorem inMean_cells (s : Stepwise F) (f : L.SubspaceFlag → Z → ℝ) (l : ∫ z in unitBand Z ξ, f (F z) z ≤ γ) (b : ∀ y, BddReal (f y) := by fun_prop) :
    InMean ξ (fun z => f (F z) z) γ := by
  classical
  refine ⟨_, ?_, le_rfl, l⟩
  refine (integrable_finsetSum s.finite.toFinset (f := fun y z => (if F z = y then 1 else 0) * f y z) fun y _ => ?_).congr (.of_forall fun z => by simp)
  exact (b y).integrable.bdd_mul (c := 1) (s.comp fun a => if a = y then (1 : ℝ) else 0).aestronglyMeasurable.restrict
    (.of_forall fun z => by split_ifs <;> simp)

theorem abs_pair_sub_pair (y z y' z' : L.SubspaceFlag) : |pair y z - pair y' z'| ≤ d2 y' y * ‖z‖ + (‖y‖ + d2 y' y) * d2 z' z := by
  have a := abs_pair_sub_le y' y z
  have b := abs_pair_sub_le z' z y'
  rw [Flag.pair_comm, Flag.pair_comm z] at b
  grw [show ‖y'‖ ≤ ‖y‖ + d2 y' y by linarith [(abs_le.1 (Flag.abs_norm_sub_le y' y)).2]] at b
  · grind
  all_goals simp

theorem inMean_pair (k : InMean ξ (fun z => |pair (F z) (F' z) - b| + (d2 (F z) (Y z) + d2 (F' z) (Y' z))) γ) (l : γ ≤ 1) (one : 1 ≤ N)
    (n : ∀ z, ‖Y z‖ ≤ N) (n' : ∀ z, ‖Y' z‖ ≤ N) : InMean ξ (fun z => |pair (Y z) (Y' z) - b|) (4 * N ^ 2 * γ) := by
  set g := fun z => |pair (F z) (F' z) - b| + (d2 (F z) (Y z) + d2 (F' z) (Y' z))
  have near z (s : g z ≤ 1) : 0 ≤ g z ∧ |pair (Y z) (Y' z) - b| ≤ 2 * N ^ 2 * g z := by
    have ⟨a, c, d⟩ := And.intro (d2_nonneg (F z) (Y z)) (And.intro (d2_nonneg (F' z) (Y' z)) (abs_nonneg (pair (F z) (F' z) - b)))
    simp only [g] at s ⊢
    refine ⟨by positivity, ?_⟩
    grw [abs_sub_le _ (pair (F z) (F' z)), abs_pair_sub_pair, n, n', ← show N ≤ N ^ 2 by nlinarith]; nlinarith
  have far z : |pair (Y z) (Y' z)| ≤ N ^ 2 := by have := Flag.norm_nonneg (Y' z); grw [abs_pair_le, n, n', sq]
  obtain ⟨u, s⟩ := k.exists_le
  have a := (near u (s.trans l)).2.trans (mul_le_of_le_one_right (by positivity) (s.trans l))
  refine (k.mul (4 * N ^ 2)).mono le_rfl fun z => ?_
  obtain s | s := le_total (g z) 1
  · obtain ⟨p, a⟩ := near z s; grw [a]; gcongr; norm_num
  · grw [← s]; have := far z; have := far u; grind

variable [Sheaves L] [Places L] {S : Scene L Z}

namespace Band

structure Takes (B : Band S) (x : ℝ) (V : L.SubspaceFlag) (Y : Z → L.SubspaceFlag) : Prop where
  large : 10 ^ 5 ≤ x
  bddFlags : BddFlags Y
  norm_le (z) : ‖Y z‖ ≤ x
  out : ∃ F, B.Follows (x ^ 70)⁻¹ (x ^ 8) (x ^ 61)⁻¹ V F ∧ InMean B.ξ (fun z => d2 (F z) (Y z)) (x ^ 3)⁻¹

abbrev Coarse (B : Band S) (x : ℝ) := B.Follows (x ^ 40)⁻¹ (x ^ 14) (x ^ 18)⁻¹

variable {B : Band S}

theorem takes {ν} (l : 10 ^ 5 ≤ x) (e : B.θ = (x ^ 70)⁻¹) (s : S.Spreads B.w (x ^ 70)⁻¹ (x ^ 8) ν V) (c : ν ≤ (x ^ 70)⁻¹ * (B.h * exp B.ξ))
    (k : ν ≤ B.h * exp B.ξ → S.Linked B.w (x ^ 70)⁻¹ (x ^ 3)⁻¹ (x ^ 8) B.h B.ξ V Y) (b : BddFlags Y) (n : ∀ z, ‖Y z‖ ≤ x) : B.Takes x V Y := by
  have one : 1 ≤ x := by linarith
  have := B.wide.pos
  obtain ⟨F, cells, sc, near, lies⟩ := k (c.trans (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ one))))
  have t : B.Tight (x ^ 70)⁻¹ (x ^ 8) V := ⟨one_le_pow₀ one, s.lawSupportedSpread, fun τ => ⟨e.le, (s.slim τ).mono le_rfl c⟩⟩
  exact ⟨l, b, n, F, (t.follows s.mean cells sc lies).mono le_rfl le_rfl (by field_simp; linarith), inMean_cells cells.stepwise (fun y z => d2 y (Y z)) near⟩

theorem Follows.coarse (f : B.Follows (x ^ 70)⁻¹ (x ^ 8) (x ^ 61)⁻¹ V F) (l : 10 ^ 5 ≤ x) : B.Coarse x V F := by
  have : 1 ≤ x := by linarith
  apply f.mono <;> gcongr <;> first | assumption | norm_num

variable [S.Spreading]

theorem inMean_coarse (l : 10 ^ 5 ≤ x) (f : B.Coarse x V F) (f' : B.Coarse x V' F') : InMean B.ξ (fun z => |pair (F z) (F' z) - pair V V'|) (x ^ 3)⁻¹ := by
  have : 0 < x := by linarith
  refine ⟨_, integrableOn_stepwise (f.cells.stepwise.map₂ f'.cells.stepwise (|pair · · - pair V V'|)) _, le_rfl, (f.integral_le f').trans ?_⟩
  calc _ = 336 * (x ^ 12)⁻¹ + 2 * (x ^ 4)⁻¹ := by field_simp
    _ ≤ _ := by linarith [pow_gap l 4 12, pow_gap l 3 4]

theorem inMean_const (l : 10 ^ 5 ≤ x) (f : B.Coarse x V F) (s : ∀ z, Upto (2 * x ^ 8) (F z)) (d : InMean B.ξ (fun z => d2 (F z) (Y z)) (2 * (x ^ 3)⁻¹))
    (n : ∀ z, ‖Y z‖ ≤ 2 * x) (c : y.In S.ConstW) (m : ‖y‖ ≤ x) : InMean B.ξ (fun z => |pair (Y z) y - pair V (trunc (x ^ 14) y)|) (64 / x) := by
  have one : 1 ≤ x := by linarith
  have a := inMean_coarse l f (follows_const (c.comp (isLat_constW S) _) (Probes.FlagTruncation.trunc_lawSupportedIn_Icc (by positivity) y) (one_le_pow₀ one) (f.good 0).le (by positivity))
  have t z : |pair (F z) y - pair (F z) (trunc (x ^ 14) y)| ≤ (x ^ 3)⁻¹ := by
    have := Flag.norm_nonneg y
    grw [Probes.abs_pair_sub (s z), Probes.FlagTruncation.dist_trunc_le (by positivity), m]; field_simp; linarith
  refine (inMean_pair (F := F) (F' := fun _ => y) (Y' := fun _ => y) (γ := 4 * (x ^ 3)⁻¹)
    (((a.add d).add (.of_le (G := fun _ => (x ^ 3)⁻¹) (c := (x ^ 3)⁻¹) (by simp [Measure.real]))).mono (by linarith) fun z => ?_)
    (by field_simp; grw [← l]; norm_num) (by linarith) n fun _ => by linarith).mono (by field_simp; norm_num) fun _ => le_rfl
  grw [d2_self, ← t z, abs_sub_le _ (pair (F z) (trunc (x ^ 14) y))]; unfold trunc; linarith

namespace Takes
variable (t : B.Takes x V Y)
include t

theorem pair (t' : B.Takes x V' Y') : InMean B.ξ (fun z => |pair (Y z) (Y' z) - pair V V'|) (12 / x) := by
  obtain ⟨l, -, n, F, f, d⟩ := t
  obtain ⟨-, -, n', F', f', d'⟩ := t'
  have : 0 < x := by linarith
  exact (inMean_pair ((inMean_coarse l (f.coarse l) (f'.coarse l)).add (d.add d')) (by field_simp; grw [← l]; norm_num) (by linarith) n n').mono
    (by field_simp; norm_num) fun _ => le_rfl

theorem const (c : y.In S.ConstW) (m : ‖y‖ ≤ x) : InMean B.ξ (fun z => |Flag.pair (Y z) y - Flag.pair V (trunc (x ^ 14) y)|) (64 / x) := by
  obtain ⟨l, -, n, F, f, d⟩ := t
  exact inMean_const l (f.coarse l) (fun z => upto_mono (f.valuesBounded z) (by linarith [f.one_le])) (d.mono (by linarith [pow_gap l 0 3]) fun _ => le_rfl)
    (fun z => by linarith [n z]) c m

end Takes

theorem exists_pair_sum (l : 10 ^ 5 ≤ x) (V V') (c : y.In S.ConstW) (m : ‖y‖ ≤ x) : ∃ a, ∀ {B : Band S} {Y Y'}, B.Takes x V Y → B.Takes x V' Y' →
    InMean B.ξ (fun z => |pair (Y z + Y' z) y - a|) (64 / x) := by
  have one : 1 ≤ x := by linarith
  obtain ⟨W, k⟩ := exists_sum (S := S) V V' (one_le_pow₀ (n := 8) one) (one_le_pow₀ (n := 19) one)
  refine ⟨_, fun {B Y Y'} ⟨_, _, n, F, f, d⟩ ⟨_, _, n', F', f', d'⟩ => inMean_const (V := W) l ((k f f').mono ?_ ?_ ?_)
    (fun z => two_mul (x ^ 8) ▸ upto_add (f.valuesBounded z) (f'.valuesBounded z)) ((d.add d').mono (by linarith) fun z => ?_)
    (fun z => by grw [Flag.norm_add_le, n, n', two_mul]) c m⟩
  · field_simp; grw [← l]; norm_num
  · field_simp; grw [← l]; norm_num
  · calc _ = 2 * (x ^ 61)⁻¹ + (x ^ 19)⁻¹ + 4000 * (x ^ 35)⁻¹ := by field_simp
      _ ≤ _ := by linarith [pow_gap l 35 61, pow_gap l 19 35, pow_gap l 18 19]
  · grw [d2_triangle _ (Y z + F' z), d2_add_le, add_comm (Y z), add_comm (Y z), d2_add_le]

end Band

variable {m : Z → L.SubspaceFlag} {o r : ℝ} {q : Onto Z Z'} {j : ℕ} {H : Subgroup GalQ}

theorem bddFlags_avg (k : IsMarking b r fun ζ => m (ζ * Z.real o)) (t) : BddFlags (S.T.avg m t) :=
  S.T.bddFlags_avg (by simpa using k.marked.translate (Z.real o)⁻¹) measurable_const measurable_id

theorem norm_avg_le (k : IsMarking b r fun ζ => m (ζ * Z.real o)) (p : 0 ≤ r) (t z) : ‖S.T.avg m t z‖ ≤ √(max b 0 + 1) * (8 * r + 4) := by
  rw [show S.T.avg m t z = S.T.avg (fun ζ => m (ζ * Z.real o)) (t + o) (Z.real o * z) by simp [S.T.avg_translate]]
  exact (S.T.norm_avg_le k.marked ..).trans
    (S.T.total_le (fun ζ => abs_le_sqrt (SlidingFunctions.Averages.sq_norm_le (k.moment ζ))) p (fun _ e => k.support (by simpa using e)) _)

theorem tendsto_log_nat : Tendsto (fun j : ℕ => log j) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

variable (S q) in
theorem eventually_norm : ∀ᶠ j : ℕ in atTop, 10 ^ 5 ≤ (j : ℝ) ∧ ∀ {H o m}, S.Fine q j H o m → ∀ t z, ‖S.T.avg m t z‖ ≤ j := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (10 ^ 5 : ℝ), tendsto_log_nat.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop one_half_pos).bound (show (0 : ℝ) < 24⁻¹ by norm_num))] with j l a b
  rw [← sqrt_eq_rpow, norm_of_nonneg (by linarith), norm_of_nonneg (sqrt_nonneg _)] at b
  refine ⟨l, fun f t z => (norm_avg_le f.marking (by linarith) t z).trans ?_⟩
  have e := sq_sqrt j.cast_nonneg
  grw [max_eq_left j.cast_nonneg, show √(j + 1) ≤ 2 * √j from sqrt_le_iff.2 ⟨by positivity, by linarith⟩, show 8 * log j + 4 ≤ √j / 2 by linarith]
  linarith

theorem fine_translate (f : S.Fine q j H o m) (u : ℝ) : S.Fine q j H (o - u) fun ζ => m (ζ * Z.real u) := by
  obtain ⟨e, i, l, k⟩ := f.steady
  refine ⟨by simpa [mul_assoc, ← Z.real_add] using f.marking, f.tame, fun _ => f.const _, fun ζ => e (ζ * Z.real u), i.comp_mul_right _,
    by rwa [integral_mul_right_eq_self], fun ζ v a b => ?_⟩
  simpa only [mul_assoc, Z.real_comm] using k (ζ * Z.real u) v a b

theorem setIntegral_band_translate (f : Z → ℝ) (ξ u : ℝ) : ∫ z in unitBand Z (ξ + u), f ((Z.real u)⁻¹ * z) = ∫ z in unitBand Z ξ, f z := by
  rw [← integral_indicator (band_measurableSet ..), ← integral_indicator (band_measurableSet ..), ← integral_mul_left_eq_self _ (Z.real u)]
  congr 1; ext z; simp only [unitBand, indicator, mem_preimage, Z.pos_mul, Z.pos_real, inv_mul_cancel_left]; grind

theorem exists_multiple {I : Type} [Fintype I] {n : I → ℕ} (p : ∀ i, 0 < n i) {P : ℕ → Prop} (e : ∀ᶠ w in atTop, P w) : ∃ w, P w ∧ 0 < w ∧ ∀ i, n i ∣ w := by
  obtain ⟨a, k⟩ := eventually_atTop.1 (e.and (eventually_gt_atTop 0))
  obtain ⟨b, c⟩ := k (a * ∏ i, n i) (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => p i))
  exact ⟨_, b, c, fun i => (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).mul_left a⟩

theorem height_le {C : ℕ} {t t₀ : ℝ} (p : 0 < x) (l : 2 * C + 70 ≤ log x) (far : log x ^ 2 ≤ ξ + o + t - t₀) :
    x ^ C * exp (-t - o) ≤ (x ^ 70)⁻¹ * (exp (-t₀) / x ^ C * exp ξ) := by
  rw [← exp_log p]
  simp only [← exp_nat_mul, ← exp_neg, ← exp_sub, ← exp_add, exp_le_exp, Nat.cast_ofNat]
  nlinarith [C.cast_nonneg (α := ℝ)]

variable (S q) in
theorem _root_.FiniteCoverTheory.Converse.Scene.alike [S.Spreading] [Linear Z'] : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ (H) (m : Fin 2 → Z → L.SubspaceFlag) (o t : Fin 2 → ℝ) (y : L.SubspaceFlag),
    (∀ i, S.Fine q j H (o i) (m i)) → y.In S.ConstW → ‖y‖ ≤ j → ∃ a b, ∀ ξ, (∀ i k, log j ^ 2 ≤ ξ + o i + t i - t k) →
      ∫ z in unitBand Z ξ, |pair (S.T.avg (m 0) (t 0) z + S.T.avg (m 1) (t 1) z) y - a| ≤ ε ∧
        ∫ z in unitBand Z ξ, |pair (S.T.avg (m 0) (t 0) z) (S.T.avg (m 1) (t 1) z) - b| ≤ ε := fun ε e => by
  obtain ⟨C, k⟩ := Scene.Spreading.out (S := S) q 70
  filter_upwards [k, eventually_norm S q, tendsto_log_nat.eventually_ge_atTop (2 * C + 70), tendsto_natCast_atTop_atTop.eventually_ge_atTop (64 / ε)]
    with j ⟨t₀, _, k⟩ ⟨l, n⟩ big small H m o t y f c ny
  have p : (0 : ℝ) < j := by linarith
  rw [div_le_comm₀ e p] at small
  obtain ⟨i₀, top⟩ := Finite.exists_max t
  obtain ⟨u, rfl⟩ : ∃ u, t₀ = t i₀ + u := ⟨t₀ - t i₀, by ring⟩
  have f' i := fine_translate (f i) u
  choose w₀ pos k using fun i => k H _ _ (f' i) (t i + u) (by linarith [top i])
  obtain ⟨w, wide, w0, d⟩ := exists_multiple pos (eventually_wide S (θ := ((j : ℝ) ^ 70)⁻¹) (h := exp (-(t i₀ + u)) / j ^ C) (by positivity) (by positivity))
  choose V s _ _ link using fun i => k i w w0 (d i)
  obtain ⟨a, sum⟩ := Band.exists_pair_sum l (V 0) (V 1) c ny
  refine ⟨a, pair (V 0) (V 1), fun ξ far => ?_⟩
  have T i := Band.takes (B := ⟨w, _, _, ξ + u, wide⟩) l rfl (s i) (height_le p big (by linarith [far i i₀]))
    (link i _ _ ((mul_div_cancel₀ _ (pow_pos p C).ne').trans_le (by grw [top i])))
    (bddFlags_avg (f' i).marking _) (n (f' i) _)
  have A := (sum (T 0) (T 1)).integral_le fun _ => abs_nonneg _
  have B := ((T 0).pair (T 1)).integral_le fun _ => abs_nonneg _
  simp only [S.T.avg_translate, Z.pos_real, add_sub_cancel_right] at A B
  constructor <;> rw [← setIntegral_band_translate _ ξ u]
  exacts [A.trans small, B.trans (le_trans (by gcongr; norm_num) small)]

end FiniteCoverTheory.Converse.Thick
