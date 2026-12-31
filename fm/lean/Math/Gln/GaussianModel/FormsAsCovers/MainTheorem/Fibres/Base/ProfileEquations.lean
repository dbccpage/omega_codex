import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.BandOrder
import Gln.GaussianModel.FormsAsCovers.Cover.Base.DegreeEqualsMass

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers.Bands FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.Link FormsAsCovers.Cover.GraphMeasures Real Filter Topology MeasureTheory NumberField
open Grand.Limit (Divisors units)
open FormsAsCovers.Period.Fast (incl)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {θ ψ : flow Γ → ℝ} {Θ : ℝ → ℝ} {ε : ℝ} {𝓕 : Set (flow Γ → ℝ)} {𝔼 : Submodule ℝ (Triple L' Z)}

theorem profileDivisor_shift (t) : profileDivisor Γ ((flow Γ).shift ((flow Γ).real t) θ) = exp (-t) • Z.shift (Z.real t) (profileDivisor Γ θ) := by
  refine funext (forall_incl Γ (fun y => ?_) fun u m => (profileDivisor_out m).trans (mul_eq_zero_of_right _
    (profileDivisor_out (mt (mul_mem_cancel_right (incl_mem ((flow Γ).real t)⁻¹)).1 m))).symm)
  change _ = _ * profileDivisor Γ θ (incl Γ (y * ((flow Γ).real t)⁻¹))
  rw [profileDivisor_incl, profileDivisor_incl]; simp [Flow.shift, exp_add, exp_neg]; field_simp

variable (n) in
def back (f : ℝ → ℝ) (t : ℝ) : ℝ := exp t / fdeg n * f (-t)

theorem back_mild {f : ℝ → ℝ} {M} (l : ∀ σ, |f σ| ≤ M * exp (σ / 2 - |σ|)) : back n f ∘ (flow Γ).pos ∈ mild _ ∧ profileDivisor Γ (back n f ∘ (flow Γ).pos) = lift Γ.group f := by
  have d := Link.field_degree_pos (n := n)
  refine ⟨⟨M / fdeg n, fun y => ?_⟩, (profileDivisor_plain _).trans (congrArg _ (funext fun σ => ?_))⟩
  · grw [Function.comp_apply, back, abs_mul, l, abs_of_pos (by positivity), abs_neg, show (flow Γ).pos y / 2 = (flow Γ).pos y + -(flow Γ).pos y / 2 by ring, add_sub_assoc, exp_add]
    exact le_of_eq (by ring)
  · rw [turn, back, neg_neg, exp_neg]; field_simp

theorem fast_mild (h : Graph.Base.Fast Θ) : back n Θ ∘ (flow Γ).pos ∈ mild _ ∧ profileDivisor Γ (back n Θ ∘ (flow Γ).pos) = lift Γ.group Θ :=
  (h.exists_le 1 (1 / 2)).elim fun M l => back_mild (M := M) fun σ => (l σ).trans_eq (by ring_nf)

theorem exists_slack {Y : GaussianFoundations.Flow} {𝓕 : Set (Y → ℝ)} (h : Approximates 𝓕) {K} (p : 2 ≤ K) {g : ℝ → ℝ} (c : Continuous g) (pos : ∀ t, 0 < g t) :
    ∃ 𝒯 slack, Supplies K 𝓕 𝒯 slack ∧ ∀ (j : ℕ) (t : ℝ), -j ≤ t → slack j t ≤ 1 / (j + 1) * g t := by
  obtain ⟨𝒯, _, s⟩ := h.exists_supplies p
  have := s.countable; have p' := zero_le_two.trans p
  obtain ⟨ψ, onto⟩ := exists_surjective_nat 𝒯
  have ex (j i : ℕ) : ∃ W, IsWedge K W ∧ (∀ t, W t ≤ 1 / (j + 1) / (j + 1) * exp (-|t| / 8)) ∧ (∀ t : ℝ, -j ≤ t → W t ≤ 1 / (j + 1) / (j + 1) * g t) ∧
      (∃ θ ∈ 𝓕, ∀ y, |θ y - (ψ i).1 y| ≤ W (Y.pos y)) ∧ ∀ y ∈ tsupport (ψ i).1, 0 < W (Y.pos y) := by
    obtain ⟨r, near, lt⟩ := ((h.near (s.profile (ψ i).2)).and (eventually_pos_lt (s.profile (ψ i).2).3)).exists
    obtain ⟨b, b0, low⟩ := (isCompact_Icc (a := (-j : ℝ)) (b := r + 2)).exists_forall_le' c.continuousOn fun t _ => pos t
    obtain ⟨ε, e, k⟩ := GraphMeasures.exists_wedge p' r (δ := 1 / (j + 1) / (j + 1) * min 1 b) (by positivity)
    obtain ⟨θ, m, M, M0, le⟩ := near (K + 1) (by linarith) ε e
    obtain ⟨W, w, zero, l⟩ := k M M0
    refine ⟨W, w, fun t => by grw [(l t).2, min_le_left, mul_one], fun t a => ?_, ⟨θ, m, fun y => (le y).trans (l _).1⟩, fun y m => (l _).1.trans_lt' ?_⟩
    · have := pos t
      obtain k | k := le_total (r + 2) t
      · rw [zero t k]; positivity
      · grw [(l t).2, min_le_right, low t ⟨a, k⟩, ← abs_nonneg]; simp
    · rw [thetaProfileError, ite_eq_left (lt_of_abs_lt (lt y m)).le]; positivity
  choose V wedge small tiny near pos using ex
  refine ⟨𝒯, fun j => ∑ i ∈ .range (j + 1), V j i, ⟨s.1, s.2, s.le, fun j => sum_mem fun i _ => AddSubmonoid.subset_closure (wedge j i), fun j t => ?_, fun {φ} m => ?_⟩, fun j t l => ?_⟩
  · grw [Finset.sum_apply, Finset.sum_le_card_nsmul _ _ _ fun i _ => small j i t]; simp; field_simp; rfl
  swap; dsimp only; grw [Finset.sum_apply, Finset.sum_le_card_nsmul _ _ _ fun i _ => tiny j i t l]; simp; field_simp; rfl
  obtain ⟨i, e⟩ := onto ⟨φ, m⟩
  obtain rfl := congrArg Subtype.val e
  refine (eventually_ge_atTop i).mono fun j l => ?_
  have k := Finset.single_le_sum (f := V j) (fun i _ => ((wedge j i).late p').2) (Finset.mem_range_succ_iff.2 l)
  exact ⟨(near j i).imp fun _ => .imp_right fun l y => (l y).trans (k _), fun y m => (pos j i y m).trans_le (k _)⟩

section
variable (half : IsHalf Γ.group)
include half

variable (R) in
theorem exists_early (w : Window (3 / 4) 0 ψ) (e : 0 < ε) : ∃ θ A B, Early (-1) θ ∧ (∀ y, |(flow Γ).pos y| ≤ 1 → |θ y - ψ y| ≤ ε) ∧
    IsTheta R.curve.square A ∧ IsTheta R.curve.square B ∧ profileDivisor Γ θ = A - B := by
  have := Zeros.riemann GaussianFoundations.Main.riemann; have := w.continuous
  have sub : tsupport (fun y => exp ((flow Γ).pos y) * ψ y⁻¹) ⊆ {y | |(flow Γ).pos y - 0| ≤ 3 / 4} :=
    closure_minimal (fun y z => by simpa using (w.near (right_ne_zero_of_mul z)).le) (isCompact_abs_pos_sub_le ..).isClosed
  obtain ⟨θ, c, ⟨B, -, -, a, b, -⟩, M, k⟩ := exists_signed (r := 7 / 8) (ε := ε * exp (-1)) (Powers.Bands.exists_spectrum R).choose_spec half
    ⟨fun _ => mul_nonneg (exp_pos _).le (w.nonneg _), by fun_prop, (isCompact_abs_pos_sub_le ..).of_isClosed_subset isClosed_closure sub⟩
    (fun y m => (sub_zero ((flow Γ).pos y) ▸ (sub m).out).trans_lt (by norm_num)) le_rfl (by positivity)
  have zero {y} (l : (flow Γ).pos y ≤ -1) : exp ((flow Γ).pos y) * θ y⁻¹ = 0 := mul_eq_zero_of_right _ ((k _).1 (by rw [Flow.pos_inv]; linarith))
  refine ⟨fun y => exp ((flow Γ).pos y) * θ y⁻¹, _, _, ⟨by fun_prop, ⟨|M| * exp 4, fun y => ?_⟩, zero⟩, fun y l => ?_, isTheta_adj a, isTheta_adj b, ?_⟩
  · obtain l | l := le_total ((flow Γ).pos y) (-1)
    · simp only [zero l, abs_zero]; positivity
    grw [abs_mul, abs_exp, (k _).2.2, mul_left_comm, mul_assoc, ← exp_add, ← exp_add, Flow.pos_inv]
    gcongr ?_ * exp ?_; exacts [le_abs_self M, by clear * - l; grind]
  · rw [show ψ y = exp ((flow Γ).pos y) * (exp ((flow Γ).pos y⁻¹) * ψ y⁻¹⁻¹) by simp [exp_neg]]
    grw [← mul_sub, abs_mul, abs_exp, (k _).2.1, mul_assoc, mul_left_comm, ← exp_add, ← exp_add, Flow.pos_inv]
    exact mul_le_of_le_one_right e.le (exp_le_one_iff.2 (by linarith [le_of_abs_le l]))
  rw [Rules.adj_add, add_sub_cancel_right, show Z.adj (profileDivisor Γ θ) = Fast.extendedProfile Γ θ by simp [profileDivisor_eq]]
  refine funext (forall_incl Γ (fun y => ?_) fun u m => (profileDivisor_out m).trans (inv_inv u ▸ band_inv_eq_zero_of_notMem Γ θ (inv_mem_iff.not.2 m)).symm)
  rw [profileDivisor_incl, ← inv_inv (incl Γ y), ← map_inv, Fast.band_inv_incl_eq_finrank_mul, exp_neg]; field_simp

theorem exists_wide (fast : Graph.Base.Fast Θ) (pos : ∀ σ, 0 < Θ σ) (theta : IsTheta R.curve.square (lift Γ.group Θ)) :
    ∃ Ω ∈ (mild _).map (profileDivisor Γ), IsTheta R.curve.square Ω ∧ ∀ u ∈ Γ.group, slow Z 1 u ≤ Ω u := by
  obtain ⟨⟨M, le⟩, C, top⟩ := And.intro (fast.exists_le 2 (1 / 2)) (fast.2 0)
  obtain ⟨b, b0, low⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_le' fast.1.continuousOn fun σ _ => pos σ
  have := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (le 0)) (exp_pos _)
  have sum {c : ℝ} (l : |c| ≤ 1 / 2) : Summable fun j : ℤ => exp (c * j - |(j : ℝ)|) := (summable_exp_abs (c := -1 / 2) (by norm_num)).of_nonneg_of_le
    (fun _ => by positivity) fun j => exp_le_exp.2 (by grw [le_abs_self (c * j), abs_mul, l]; linarith)
  have t (j : ℤ) := (half.isTheta_move theta j).smul (exp_pos (1 / 2 * j - |(j : ℝ)|)).le
  have bound (σ) (j : ℤ) : ‖exp (1 / 2 * j - |(j : ℝ)|) * Θ (σ - j)‖ ≤ exp (|((j - ⌊σ⌋ : ℤ) : ℝ)| * -1) * (M * exp 1) * exp (σ / 2 - |σ|) := by
    have x := Int.floor_le σ; have y := Int.lt_floor_add_one σ
    grw [norm_eq_abs, abs_mul, abs_exp, le]
    simp only [mul_left_comm _ M, mul_assoc M, ← exp_add]; push_cast; gcongr _ * exp ?_; clear * - x y; grind only [abs, max_def]
  have total (σ : ℝ) := (((Equiv.subRight ⌊σ⌋).hasSum_iff.2 (summable_exp_abs neg_one_lt_zero).hasSum).mul_right (M * exp 1)).mul_right (exp (σ / 2 - |σ|))
  refine ⟨_, Submodule.smul_mem _ (exp 2 / b) ⟨_, back_mild fun σ => tsum_of_norm_bounded (total σ) (bound σ)⟩, .smul ?_ (by positivity), fun u m => ?_⟩
  · convert isTheta_tsum t ((sum (c := 1 / 2) (by norm_num)).mul_right |C|) (fun j z => ?_) ((((sum (c := 1 / 2) (by norm_num)).mul_right (Rules.mass (lift Γ.group Θ))).add
      ((sum (c := -1 / 2) (by norm_num)).mul_right (Rules.comass (lift Γ.group Θ)))).congr fun j => ?_) using 2 with u
    · by_cases m : u ∈ Γ.group <;> simp [lift_apply, m]
    · rw [Pi.smul_apply, norm_smul, norm_of_nonneg (exp_pos _).le, lift_apply]; gcongr; split
      exacts [(top _).trans (by simp [le_abs_self]), by simp]
    have e {A : Z → ℝ} (h : IsTheta R.curve.square A) : Powers.Bands.size A = Rules.mass A + Rules.comass A := by
      simpa only [Powers.Bands.size, integral_both, one_add_mul, abs_of_nonneg (h.nonneg _)] using!
        integral_add (integrable_of_both h.integrable).1 (integrable_of_both h.integrable).2.1
    rw [e (t j), half.lift_move]
    simp only [Rules.mass_smul, Rules.comass_smul, Rules.mass_shift, Rules.comass_shift, Flow.exp, Flow.pos_inv, Z.pos_real, ← mul_assoc, ← exp_add]; ring_nf
  have x := Int.floor_le (-Z.pos u); have y := Int.lt_floor_add_one (-Z.pos u)
  grw [Pi.smul_apply, lift_apply, ite_eq_left m, smul_eq_mul, ← ((total _).summable.of_norm_bounded (bound _)).le_tsum ⌊-Z.pos u⌋ fun _ _ => (mul_pos (exp_pos _) (pos _)).le,
    ← low _ ⟨by linarith, by linarith⟩, mul_comm _ b, ← mul_assoc, div_mul_cancel₀ _ b0.ne', ← exp_add, slow, exp_le_exp]
  clear * - x y; grind only [abs, max_def]

end

variable [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] {P : Type} [Divisors P] {c : P → Chain n} {τ : P → (Z → ℝ) →ₗ[ℝ] ℝ}
  {w : P → Triple L' Z →ₗ[ℝ] ℝ}

variable (R Γ 𝔼 c τ w) in
structure AreOrders : Prop where
  chains : IsChains c
  unit {T} : T ∈ named R n 𝔼 → (fun p => w p T - (T.deg₁ * (c p).z + T.deg₂ * (c p).mirror.z)) ∈ units P
  nonneg (p) {f} : f ∈ trueEquationBands R n 𝔼 → 0 ≤ f → 0 ≤ w p (f, 0, 0)
  zero (p) : (c p).z ≠ 0 → τ p = 0
  spreads (p) : (c p).z = 0 → Spreads Γ.group (trueEquationBands R n 𝔼) (graph (c p)) (τ p) ∧ ∀ f ∈ trueEquationBands R n 𝔼, τ p f = w p (f, 0, 0)

namespace AreOrders
variable (h : AreOrders R Γ 𝔼 c τ w)
include h

theorem lies : Lies c (τ · ∘ₗ profileDivisor Γ) := by
  have le {θ : flow Γ → ℝ} (m : θ ∈ mild _) : ∃ M > 0, ∀ u, |profileDivisor Γ θ u| ≤ M * slow Z 1 u := by
    obtain ⟨M, _, l⟩ := exists_mild m
    have := Link.field_degree_pos (n := n)
    refine ⟨fdeg n * M, by positivity, forall_incl Γ (fun y => ?_) fun u m => by rw [profileDivisor_out m, abs_zero, slow]; positivity⟩
    grw [profileDivisor_incl, abs_mul, l, abs_of_pos (by positivity), mul_mul_mul_comm, ← exp_add, slow, pos_incl]; ring_nf; rfl
  refine ⟨h.1.fixed, fun p θ m pos => ?_, fun p W co m => ?_⟩ <;> by_cases z : (c p).z = 0
  · obtain ⟨⟨Ω, o, big⟩, M, _, l⟩ := And.intro (h.spreads p z).1.slow (le m)
    exact (h.spreads p z).1.nonneg (Submodule.smul_mem _ M o) (by simpa using profileDivisor_mono pos) fun u => (le_of_abs_le (l u)).trans (by
      dsimp; grw [← big u, slow, slow]; gcongr; norm_num)
  · simp [h.zero p z]
  · obtain ⟨M, -, l⟩ := le m
    rw [LinearMap.comp_apply, profileDivisor_plain]
    exact (h.spreads p z).1.lift_eq_band_of_abs_le_exp (M := M) (by unfold turn; fun_prop) fun σ => by simpa [profileDivisor_plain, lift_apply, slow] using l (incl Γ ((flow Γ).real (-σ)))
  · simp [h.zero p z, band_eq_zero_of_not_isFinite (h.1.fixed p) (z ·.1)]

theorem exists_unit {f} (m : f ∈ trueEquationBands R n 𝔼) : ∃ u ∈ units P, ∀ p, w p (f, 0, 0) = u p + (Rules.mass f * (c p).z + Rules.comass f * (c p).mirror.z) :=
  ⟨_, h.unit m, fun p => by simp [Triple.deg₁, Triple.deg₂, Prod.mk_zero_zero]⟩

theorem sized {A B} (a : IsTheta R.curve.square A) (b : IsTheta R.curve.square B) (eq : profileDivisor Γ θ = A - B)
    (mem : ∀ j : ℤ, Z.shift (Z.real j) A ∈ trueEquationBands R n 𝔼 ∧ Z.shift (Z.real j) B ∈ trueEquationBands R n 𝔼) :
    ∃ M > 0, ∀ j : ℤ, ∃ u, IsSized c (M * exp (-j)) M u ∧ ∀ p, IsFinite (c p) → τ p (profileDivisor Γ ((flow Γ).shift ((flow Γ).real j) θ)) = u p := by
  have key {A} (a : IsTheta R.curve.square A) (m : ∀ j : ℤ, Z.shift (Z.real j) A ∈ trueEquationBands R n 𝔼) :
      ∃ M > 0, ∀ j : ℤ, ∃ u, IsSized c (M * exp (-j)) M u ∧ ∀ p, IsFinite (c p) → τ p (exp (-j) • Z.shift (Z.real j) A) = u p := by
    have x : 0 ≤ Rules.mass A := integral_nonneg a.nonneg
    have y : 0 ≤ Rules.comass A := integral_nonneg fun u => mul_nonneg (Z.exp_pos u).le (a.nonneg u)
    refine ⟨2 * (Rules.mass A + Rules.comass A) + 1, by positivity, fun j => ?_⟩
    replace m := Submodule.smul_mem _ (exp (-j)) (m j)
    obtain ⟨u, unit, e⟩ := h.exists_unit m
    refine ⟨u, ⟨unit, u, unit, fun p => ?_⟩, fun p f => by rw [(h.spreads p f.1).2 _ m, e, f.1, f.2]; ring⟩
    have pos := e p ▸ h.nonneg p m fun _ => mul_nonneg (exp_pos _).le (a.nonneg _)
    simp only [Rules.mass_smul, Rules.comass_smul, Rules.mass_shift, Rules.comass_shift, Z.exp_real, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero] at pos
    have z := mul_nonneg (exp_pos (-j)).le (c p).z_nonneg; have z' := (c p).mirror.z_nonneg
    rw [abs_le]; constructor <;> linarith [mul_nonneg x z, mul_nonneg y z, mul_nonneg x z', mul_nonneg y z']
  obtain ⟨⟨M, _, x⟩, M', _, y⟩ := And.intro (key a (mem · |>.1)) (key b (mem · |>.2))
  refine ⟨M + M', by positivity, fun j => ?_⟩
  obtain ⟨⟨u, ⟨m, v, k, l⟩, e⟩, u', ⟨m', v', k', l'⟩, e'⟩ := And.intro (x j) (y j)
  exact ⟨_, ⟨sub_mem m m', _, add_mem k k', fun p => (abs_sub ..).trans (by dsimp; linarith [l p, l' p])⟩, fun p f => by
    rw [Pi.sub_apply, ← e p f, ← e' p f, ← map_sub, ← smul_sub, profileDivisor_shift, eq]; rfl⟩

theorem order_eq_zero (m : θ ∈ mild _) {p} (z : 0 < (c p).mirror.z) : τ p (profileDivisor Γ θ) = 0 := h.lies.eq_zero m (z.ne' ·.2)

theorem exists_max (m : θ ∈ mild _) (pos : 0 ≤ θ) (named : profileDivisor Γ θ ∈ trueEquationBands R n 𝔼) : ∃ u ∈ units P, ∀ p, (c p).z = 0 → τ p (profileDivisor Γ θ) = max (u p) 0 := by
  refine (h.exists_unit named).imp fun u => .imp_right fun e p z => ?_
  replace e := z ▸ ((h.spreads p z).2 _ named).trans (e p)
  obtain z' | z' := (c p).mirror.z_nonneg.eq_or_lt'
  · rw [show u p = τ p (profileDivisor Γ θ) by simp [e, z']]; exact (max_eq_left (h.lies.nonneg p m pos)).symm
  have : 0 ≤ Rules.comass (profileDivisor Γ θ) := integral_nonneg fun u => mul_nonneg (Z.exp_pos u).le (by simpa using profileDivisor_mono pos u)
  rw [h.order_eq_zero m z'] at e ⊢; exact (max_eq_right (by nlinarith)).symm

theorem above (half : IsHalf Γ.group) (r : Ready R (trueEquationBands R n 𝔼) 𝓕 Θ)
    (wide : ∃ Ω ∈ trueEquationBands R n 𝔼 ⊓ (mild _).map (profileDivisor Γ), IsTheta R.curve.square Ω ∧ ∀ u ∈ Γ.group, slow Z 1 u ≤ Ω u) (m : θ ∈ weightDominated _ 2) (co : Continuous θ)
    (e : 0 < ε) : ∃ u ∈ units P, ∃ a, |a - ∫ y, θ y| ≤ ε ∧
      ∀ p, (c p).z = 0 → τ p (profileDivisor Γ θ) ≤ u p + a * (c p).mirror.z ∧ (0 < (c p).mirror.z → u p + a * (c p).mirror.z = 0) := by
  obtain ⟨_, ⟨named, f, k, rfl⟩, le, near⟩ := GraphMeasures.Covers.exists_comass (R := R) (Θ := Θ) (𝓔 := trueEquationBands R n 𝔼 ⊓ (mild _).map (profileDivisor Γ))
    ⟨r.1, fun m => ⟨⟨(r.signed m).1.mem, _, mem_mild_of_weightDominated (r.signed m).2, rfl⟩, (r.signed m).2⟩,
    r.fast, r.pos, fun j => ⟨⟨(r.bump j).1, _, fast_mild (r.fast.move j)⟩, (r.bump j).2⟩, wide⟩
      inf_le_left half m co e
  obtain ⟨u, unit, eq⟩ := h.exists_unit named
  refine ⟨u, unit, _, near, fun p z => ?_⟩
  rw [show u p + _ = τ p (profileDivisor Γ f) by rw [(h.spreads p z).2 _ named, eq, z]; ring]
  exact ⟨(h.spreads p z).1.le m named le, h.order_eq_zero k⟩

end AreOrders
end FormsAsCovers.Summit.Cover
