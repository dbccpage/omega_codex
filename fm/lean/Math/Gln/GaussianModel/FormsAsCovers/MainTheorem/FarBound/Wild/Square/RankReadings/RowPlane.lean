import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.ConcreteData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetSides
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.InteriorComparison

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit Filter Topology
open scoped ENNReal NNReal Grand.Volume

variable {P I : Type} [Divisors P] {d n N k r : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {H : (convex P).Convex} {T : ℚ} {𝓣 𝓛 : Finset ℚ} {ε θ : ℝ} {Λ : ℝ≥0}

namespace Covers.Setting

open QuaternionForms Grand.Variety Summit.Model Summit.Model.Over

variable {𝔠 : Blur.ModuleRanks.Setup Ω n} [Consts (Middle.Legs 𝔠) X.self.Fn] {far : Bool} {E : Middle.Scene 𝔠 X N far} {c : Numbers} (A : Setting E H c T k 𝓣 ε) {q : E.I × ℕ} {b b' : E.β}

local instance rowValues (γ q) : Module (A.scene.R q) ((A.input γ).V q) := inferInstanceAs (Module (A.Y' q).flat.Cᵐᵒᵖ (A.V γ q))

abbrev rowDegreeOnOtherHalf (b : E.β) (q : E.I × ℕ) : Deg H := (A.level b - A.y) • (A.r q).Z + A.extra b q

theorem steps_at (t) : ∀ s ∈ X.self.secs ↑(A.rowDegreeOnOtherHalf b' q - A.rowDegreeOnOtherHalf b q), (A.input freeCoverPerm).row t b q ≤ ((A.input freeCoverPerm).row t b' q).comap ((A.input freeCoverPerm).acts q s) := by
  rintro _ ⟨s, m, (rfl : X.self.fn s = _)⟩
  rw [show (A.input freeCoverPerm).acts q (X.self.fn s) = _ from (RingHom.congr_fun (A.acts_eq q) _).trans (reading_fn_eq_siteEnd ..)]
  change A.rowAt t b q ≤ (A.rowAt t b' q).comap ((A.S q).ρ ((A.Y' q).flat.fn (pullRing _ sectionSites s)))
  obtain e | ⟨z, l⟩ := (A.wholeAt b).lat_cases (A.level b) t q
  · exact e.trans_le bot_le
  rw [rowAt, rowAt, (A.wholeAt b).lat_eq z (A.le_level b) l, (A.wholeAt b').lat_eq z (A.le_level b') l]
  exact (A.S q).free.maps ((A.wholeAt b).cvx z (A.le_level b) q) ((A.wholeAt b').cvx z (A.le_level b') q) (pull_mem _ _ (X.self.sec_le (le_of_eq (congrArg Subtype.val (by module))) m))

variable (Λ) in
def HasSlope : Prop := ∀ ⦃b b'⦄, A.extra b' = A.extra b → A.level b ≤ A.level b' → ((A.input freeCoverPerm).rank b' : ℝ) ≤ (A.input freeCoverPerm).rank b + Λ * (A.level b' - A.level b)

theorem rank_at (e : A.extra b' = A.extra b) (le : A.level b ≤ A.level b') : ((A.input freeCoverPerm).rank b' : ℝ) ≤ (A.level b' / A.level b) ^ d * (A.input freeCoverPerm).rank b := by
  have pos := c.mem.1.trans_le (A.le_level b)
  have one := (one_le_div pos).2 le
  have v := 𝔠.M.X.tower.v_pos
  have len (b) := (A.input freeCoverPerm).len_row (b := b) zero_le_one
  simp only [Rat.cast_one, one_pow, mul_one] at len
  rw [← mul_le_mul_iff_left₀ v, mul_assoc, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← len, ENNReal.ofReal_mul (by positivity), ← len]
  refine (Robustness.Bridge.ultralimit_mono (A.eventually_isLargeIndexLevel.mono fun q l => ?_)).trans_eq (Robustness.Bridge.ultralimit_const_mul ENNReal.ofReal_ne_top)
  have cv (b) := (A.wholeAt b).cvx zero_le_one (A.le_level b) q
  have size (b) : Rk ((A.input freeCoverPerm).row 1 b q) ⊥ = _ :=
    ((Rk_site freeCoverPerm (A.rowAt 1 b q) ⊥).trans ((congrArg (Rk · ⊥) ((A.wholeAt b).lat_eq zero_le_one (A.le_level b) l)).trans (((A.S q).free.len (cv b)).2 trivial)))
  refine (size b').trans_le (le_of_le_of_eq ?_ (congrArg _ (size b).symm))
  rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← X.vol_smul (cv b) (zero_le_one.trans one)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (vol_le X (b := (A.level b' / A.level b) • _) (cv b') (((((A.convex_hodge q).add (cvx (A.r q).ample)).add (A.convex_extra_and_sub b q).1).smul (sub_nonneg.2 one)).congr
    (by simp only [whole, e]; match_scalars <;> field_simp <;> ring))) (div_pos c.m0 (vol_pos (A.g q).big (A.g q).ample)).le)

variable (X 𝔠 c k) in
theorem exists_slope : ∃ Λ : ℝ≥0, ∀ {N far T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far} (A : Setting E H c T k 𝓣 ε), A.HasSlope Λ := by
  obtain ⟨T0, K0⟩ := And.intro c.mem.1 c.K0
  refine ⟨(c.thickness d k 𝔠.M.X.tower.v).toNNReal * ⟨d * (c.K / c.T) ^ (d - 1) / c.T, by positivity⟩, fun A b b' e le => (A.rank_at e le).trans ?_⟩
  have pos := T0.trans_le (A.le_level b)
  have one := (one_le_div pos).2 le
  have step : (A.level b' / A.level b) ^ d - 1 ≤ (A.level b' - A.level b) / c.T * d * (c.K / c.T) ^ (d - 1) := by
    have := le_of_abs_le (abs_pow_sub_pow_le (A.level b' / A.level b) 1 d)
    rw [one_pow, abs_one, abs_of_nonneg (sub_nonneg.2 one), abs_of_pos (one_pos.trans_le one), max_eq_left one, div_sub_one pos.ne'] at this
    have _ := sub_nonneg.2 le
    refine this.trans ?_
    gcongr; exacts [A.le_level b, (A.mem b').2, A.le_level b]
  have := mul_le_mul step (NNReal.coe_le_coe.2 ((A.input freeCoverPerm).small b)) (NNReal.coe_nonneg _) ((sub_nonneg.2 (one_le_pow₀ one)).trans step)
  change _ ≤ _ + (_ : ℝ≥0) * (d * (c.K / c.T) ^ (d - 1) / c.T) * _
  linear_combination this

variable {A} (lip : A.HasSlope Λ) {x : ℝ} (one : 1 ≤ x)
include lip one

theorem HasSlope.le {t : ℝ} (e : A.extra b' = A.extra b) (z : 0 ≤ t) (step : A.level b' - A.level b = t / x) : ((A.input freeCoverPerm).rank b' : ℝ) ≤ (A.input freeCoverPerm).rank b + Λ * t :=
  (lip e (sub_nonneg.1 (step ▸ by positivity))).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (step.trans_le (div_le_self z one)) Λ.2))

variable (O : A.scene.Over X₁ H) {𝓑 : Set E.β} {level : E.β → ℚ} (base : ∀ b q, A.scene.base b q = O.deg q (A.rowDegreeOnOtherHalf b q))
include base

theorem HasSlope.isRuled {h : E.I × ℕ → Deg H} (rows : ∀ t ∈ 𝓑, A.extra t = 0 ∧ A.level t - A.y = level t / x) (ray : ∀ q, (A.r q).Z = x • O.ray q) (le : ∀ b ∈ 𝓑, level b ≤ 2 * r + 3)
    (dense : ∀ t ∈ Set.Icc (1 / 16 : ℝ) (2 * r + 5 / 2), ∃ b ∈ 𝓑, (level b : ℝ) ∈ Set.Icc t (t + θ)) (pos : ∀ q, 0 ≤ (O.ray q).1) (wide : 2 * r + d + 3 ≤ N)
    (window : ∀ t ∈ Finset.Icc 1 r, (E.index t).1 ∈ 𝓑) (flat : ∀ q (t : ℝ), IsConvex (t • (O.h q - h q)).1) : (A.input freeCoverPerm).IsRuled r Λ O 𝓑 level θ r h := by
  have eq {b} (m : b ∈ 𝓑) (q) : A.rowDegreeOnOtherHalf b q = (level b : ℝ) • O.ray q := by
    rw [rowDegreeOnOtherHalf, (rows b m).1, (rows b m).2, ray, smul_smul, div_mul_cancel₀ _ (by positivity)]; exact add_zero _
  refine ⟨⟨fun b m q => (base b q).trans (congrArg _ (eq m q)), le, dense, fun a i b j l => lip.le one ((rows b j).1.trans (rows a i).1.symm) (sub_nonneg.2 (Rat.cast_le.2 l)) ?_⟩,
    fun a i b j _ q s m t => A.steps_at t s (by rw [eq i, eq j]; rwa [sub_smul] at m), pos, wide, le_rfl, window, flat⟩
  rw [sub_div]; linarith only [(rows a i).2, (rows b j).2]

theorem HasSlope.isPlanar {U : P → ℝ} {Y : E.I × ℕ → P → ℝ} {place : ℚ × ℚ → E.β} (pos : 0 ≤ U ∧ 0 ≤ Y) (ray : ∀ x ∈ 𝓛, place (x, x) ∈ 𝓑 ∧ level (place (x, x)) = x)
    (le : ∀ a ∈ 𝓛 ×ˢ 𝓛, ∀ b ∈ 𝓛 ×ˢ 𝓛, a ≤ b → ∀ q, (b.1 - a.1 : ℝ) • U + (b.2 - a.2 : ℝ) • Y q ≤ ↑(A.rowDegreeOnOtherHalf (place b) q - A.rowDegreeOnOtherHalf (place a) q))
    (step : ∀ a ∈ 𝓛 ×ˢ 𝓛, ∀ ζ : ℚ, a + (ζ, ζ) ∈ 𝓛 ×ˢ 𝓛 → A.extra (place (a + (ζ, ζ))) = A.extra (place a) ∧ A.level (place (a + (ζ, ζ))) - A.level (place a) = ζ / x) :
    (A.input freeCoverPerm).IsPlanar Λ 𝓑 level U Y 𝓛 place := by
  refine ⟨pos, ray, fun a i b j l q s m => ?_, fun a i ζ z j => lip.le one (step a i ζ j).1 (Rat.cast_nonneg.2 z) (step a i ζ j).2⟩
  replace m := IsCleared.sections_le_of_le (le a i b j l q) m
  exact ⟨fun t => A.steps_at t s m, by rw [base, base, ← map_sub]; exact O.val q m⟩

end Covers.Setting

namespace Whole.SquareSetting

open Covers (freeCoverPerm)

variable [NeZero d] {c : Polytopes.Ready Ω n} {D : Data X c} {b : Covers.Numbers} (B : Heights N D b)

def Heights.level (x : B.𝓑) : ℚ := Function.invFun Rat.cast x.1.1

def Heights.low (r : ℕ) : Set B.𝓑 := {x | x.1 = ((B.level x : ℝ), (B.level x : ℝ)) ∧ B.level x ≤ 2 * r + 3}

omit [NeZero d] in
theorem Heights.mem_low {x : B.𝓑} {t : ℚ} (e : x.1 = ((t : ℝ), (t : ℝ))) (le : t ≤ 2 * r + 3) : x ∈ B.low r ∧ B.level x = t := by
  obtain rfl : B.level x = t := by rw [level, e]; exact Function.leftInverse_invFun Rat.cast_injective t
  exact ⟨⟨e, le⟩, rfl⟩

variable {p : PolarisationChoice D H} {S : Robustness.Scale I H} {scales : Scales} (W : Covering p scales b T k)

theorem Covering.row_eq (U V) (x : B.𝓑) : letI := D.hosts.consts; letI A := W.setting B U V; letI t := min x.1.1 x.1.2
    A.extra x = (p.plane scales).row (x.1.1 - t, x.1.2 - t) ∧ A.level x - A.y = t / (2 * b.K) := ⟨rfl, add_sub_cancel_right ..⟩

theorem Covering.diagonal (U V) : letI := D.hosts.consts; letI A := W.setting B U V; ∀ x ∈ B.low r, A.extra x = 0 ∧ A.level x - A.y = B.level x / (2 * b.K) := fun x m =>
  (W.row_eq B U V x).imp (·.trans (funext fun _ => by simp [m.1, Covers.Plane.row])) (·.trans (by rw [m.1, min_self]))

theorem Covering.rowDegreeOnOtherHalf_eq (U V) (x : B.𝓑) (q) : letI := D.hosts.consts; (W.setting B U V).rowDegreeOnOtherHalf x q = (p.plane scales).row x.1 q := by
  have := two_pos.trans_le W.two
  change (min x.1.1 x.1.2 / (2 * b.K) + 3 * b.T - 3 * b.T) • (2 * b.K) • (p.net scales).ray q + (p.plane scales).row (x.1.1 - min x.1.1 x.1.2, x.1.2 - min x.1.1 x.1.2) q = _
  rw [add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ (by positivity), (p.plane scales).eq]; module

set_option maxHeartbeats 1600000 in
theorem Covering.isRuled (U V s deep eq) (lone : D.other ≠ 0 ∨ D.rest = 0) (wide : 2 * r + d + 3 ≤ N) (range : ∀ x ∈ 𝓛, (x : ℝ) ∈ Set.Icc (1 / 16 : ℝ) (2 * r + 3))
    (dense : ∀ x ∈ Set.Icc (1 / 16 : ℝ) (2 * r + 5 / 2), ∃ y ∈ 𝓛, (y : ℝ) ∈ Set.Icc x (x + θ)) (has : ∀ x ∈ 𝓛, ∀ y ∈ 𝓛, D.other ≠ 0 ∨ x = y → ((x : ℝ), (y : ℝ)) ∈ B.𝓑) :
    letI := D.hosts.consts; letI A := W.setting B U V; letI Γ := W.course (S := S) B U V s deep eq
    A.HasSlope Λ → (A.input freeCoverPerm).IsRuled r Λ Γ.toOver (B.low r) B.level θ r Γ.polar ∧
      ∃ place, (A.input freeCoverPerm).IsPlanar Λ (B.low r) B.level D.rest (fun q => (Γ.level q).Z) 𝓛 place := by
  let := D.hosts.consts
  intro lip
  let Γ := W.course (S := S) B U V s deep eq
  have one : 1 ≤ 2 * b.K := by linarith only [W.two]
  have : Nonempty B.𝓑 := ⟨_, B.mem 1 (Finset.left_mem_Icc.2 B.pos)⟩
  have each (a) (m : a ∈ 𝓛 ×ˢ 𝓛) : ∃ x : B.𝓑, x.1 = (((if D.other = 0 then a.2 else a.1 : ℚ) : ℝ), (a.2 : ℝ)) := by
    rw [Finset.mem_product] at m
    split; exacts [⟨⟨_, has _ m.2 _ m.2 (.inr rfl)⟩, rfl⟩, ⟨⟨_, has _ m.1 _ m.2 (.inl ‹_›)⟩, rfl⟩]
  choose! place val using each
  have ray (x) (m : x ∈ 𝓛) := B.mem_low (r := r) (t := x) ((val (x, x) (Finset.mem_product.2 ⟨m, m⟩)).trans (by rw [ite_self])) (by rify; exact (range x m).2)
  have base (x q) : (W.setting B U V).scene.base x q = Γ.toOver.deg q ((W.setting B U V).rowDegreeOnOtherHalf x q) := (W.rowDegreeOnOtherHalf_eq B U V x q).symm
  have up := Data.nonneg p.base
  refine ⟨lip.isRuled one Γ.toOver base (W.diagonal B U V) (fun _ => rfl) (fun _ => And.right)
    (fun t m => let ⟨x, i, o⟩ := dense t m; ⟨_, (ray x i).1, by rwa [← (ray x i).2] at o⟩) (fun q => add_nonneg p.R0 (smul_nonneg (zero_le_two.trans (scales.two q)) up)) wide
      (fun t m => (B.mem_low (t := (max 1 (min t N) : ℕ)) rfl (mod_cast by clear * - m; grind)).1)
      fun q t => Set.mem_of_eq_of_mem (congrArg Subtype.val ((congrArg (t • ·) (Γ.sub_polar q)).trans (smul_smul ..))) (D.flat_unit _ _),
    place, lip.isPlanar one Γ.toOver base ⟨D.rest_nonneg, fun q => smul_nonneg (Join.height_pos S _).le up⟩ ray (fun x i y j l q => ?_) fun x i ζ j => ?_⟩
  · refine le_of_le_of_eq ?_ (congrArg Subtype.val (congrArg₂ (· - ·) (W.rowDegreeOnOtherHalf_eq B U V (place y) q) (W.rowDegreeOnOtherHalf_eq B U V (place x) q))).symm
    change _ + _ • Join.height S (Γ.s q) • p.Z.1 ≤ _
    rw [val x i, val y j, show Join.height S (Γ.s q) = scales.N q - 1 from Γ.height_eq q]
    intro v
    have first := mul_le_mul_of_nonneg_right (Rat.cast_le (K := ℝ) |>.2 l.1) (up v); have second := mul_le_mul_of_nonneg_right (Rat.cast_le (K := ℝ) |>.2 l.2) (up v)
    simp only [Covers.Plane.row, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, p.rest, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split
    · rw [lone.resolve_left (· ‹_›), Pi.zero_apply]; linarith only [second]
    linarith only [first]
  obtain ⟨⟨e₁, l₁⟩, e₂, l₂⟩ := And.intro (W.row_eq B U V (place x)) (W.row_eq B U V (place (x + (ζ, ζ))))
  have same : (place (x + (ζ, ζ))).1 = ((place x).1.1 + ζ, (place x).1.2 + ζ) := by rw [val x i, val _ j]; split <;> simp
  refine ⟨e₂.trans (.trans (congrArg _ ?_) e₁.symm), (sub_sub_sub_cancel_right ..).symm.trans ((congrArg₂ (· - ·) l₂ l₁).trans ?_)⟩ <;>
    simp only [same, min_add_add_right, add_sub_add_right_eq_sub, add_div, add_sub_cancel_left]

end Whole.SquareSetting

end FormsAsCovers.Summit.Robustness
