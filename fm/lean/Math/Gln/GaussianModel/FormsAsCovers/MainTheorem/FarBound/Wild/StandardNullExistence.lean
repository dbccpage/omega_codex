import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.NullRates

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild

open CategoryTheory RamanujanBound Filter Topology NumberField Far.Lift Far.Lift.Worlds
open FormsAsCovers.Language (Rich)
open Fibres (special theories polars up IsNode)
open Grand (Chain Exponent HasField frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (base IsGauss IsFinite)
open FormsAsCovers.Tests (Cox RegularFrom Sheaves)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Tests.Hecke (Good)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Bound.Flat (Values)
open Summit.Hecke (guide guideOn)

attribute [-simp] Grand.Chain.val_apply

variable {Γ B S P κ : Type} [AddCommGroup Γ] [DecidableEq Γ] [Module ℝ Γ] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : Γ → S} [GradedRing 𝒜] {d : ℕ} [NeZero d]
  {𝔸 : Axes 𝒜 d} {A : Rich 𝔸} {K : Cox 𝔸 P} {D : Support A} {Z : P → ℝ}

variable {n M : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] [NeZero M] [IsGauss (Grand.Fld n)] {G : Good n M} {E : AddSubgroup (Exponent (base n))}
  {pr : P → Graph.Pair n} {F : Finset (Option ℝ)} {reg : RegularFrom 𝔸 0}

set_option quotPrecheck false
local notation "𝐒" => special pr G.v

variable (A K Z reg) in
structure PolynomialTestReading : Type 1 where
  {ι : Type}
  D : ι → Support A
  t₀ (i : ι) (V : Values) : 𝔸.Mod V.R → ℝ
  θ : ι → Tests.Poly P
  κ : ℝ
  half (i V) : (D i).IsTest (2 • t₀ i V)
  on (i V Y) : (D i).Has Y → (K.sheaves reg (Values.R V)).LiesOn Z (ob Y)
  le (i V) ⦃a t⦄ : (K.sheaves reg (Values.R V)).IsTest ((K.sheaves reg (Values.R V)).LiesOn Z) a t → (K.sheaves reg (Values.R V)).Additive ((K.sheaves reg (Values.R V)).LiesOn Z) ((K.sheaves reg (Values.R V)).op (θ i) t) ∧
    ∀ Y, (K.sheaves reg (Values.R V)).LiesOn Z (ob Y) → |(K.sheaves reg (Values.R V)).op (θ i) t (ob Y)| ≤ |κ| * a * Transport.size (D i).h Y

namespace PolynomialTestReading
variable (R : PolynomialTestReading A K Z reg) {δ : ∀ V : Values, (K.sheaves reg V.R).Ob → ℝ} {a s : ℝ}

def t (s : ℝ) (δ : ∀ V : Values, (K.sheaves reg V.R).Ob → ℝ) (i : R.ι) (V : Values) (Y : 𝔸.Mod V.R) : ℝ := R.t₀ i V Y + s * (K.sheaves reg (Values.R V)).op (R.θ i) (δ V) (ob Y)

theorem test (i V) : (R.D i).IsTest (R.t₀ i V) := isTest_mean (v := 0) (R.half i V) ⟨by simp, by simp [Transport.size_nonneg]⟩ (by simp)

theorem exists_test (h : ∀ V, (K.sheaves reg (Values.R V)).IsTest ((K.sheaves reg (Values.R V)).LiesOn Z) a (δ V)) (i) : ∃ b, ∀ V, (K.sheaves reg (Values.R V)).IsTest ((K.sheaves reg (Values.R V)).LiesOn Z) b ((K.sheaves reg (Values.R V)).op (R.θ i) (δ V)) := by
  obtain ⟨c, dom⟩ := ((Transport.IsAmple.polar (A := A)).eventually (R.D i).h).exists
  have := Transport.cost_twist_constant_pos d c
  exact ⟨|R.κ| * a * Transport.cost d c, fun V => have := (h V).2; ⟨(R.le i V (h V)).1, by positivity, @fun M => Quotient.inductionOn M fun Y m =>
    ((R.le i V (h V)).2 Y m).trans (by grw [Transport.size_le Transport.IsAmple.polar.nef dom, Transport.size_polar, ← mul_assoc]; exact (congrArg _ Cox.mass_isoClass).ge)⟩⟩

theorem sub_le (l : |s| ≤ 1) (i V Y) : R.t s δ i V Y - R.t₀ i V Y ≤ |(K.sheaves reg (Values.R V)).op (R.θ i) (δ V) (ob Y)| := by
  grw [t, add_sub_cancel_left, le_abs_self (s * _), abs_mul, l, one_mul]

theorem eventually_test (h : ∀ V, (K.sheaves reg (Values.R V)).IsTest ((K.sheaves reg (Values.R V)).LiesOn Z) a (δ V)) : ∀ᶠ s in 𝓝 0, |s| ≤ 1 ∧ ∀ i V, (R.D i).IsTest (R.t s δ i V) := by
  have := huge_pos (r := d)
  filter_upwards [(continuous_abs.tendsto' 0 0 abs_zero).eventually_le_const one_pos,
    ((continuous_abs.mul_const (2 * huge d * (|R.κ| * a))).tendsto' 0 0 (by simp)).eventually_le_const one_pos] with x one tiny
  refine ⟨one, fun i V => isTest_mean (v := fun Y => 2 * x * (K.sheaves reg (Values.R V)).op (R.θ i) (δ V) (ob Y)) (R.half i V) ⟨fun _ _ _ e p q r => ?_, fun Y y => ?_⟩ fun _ => by simp [t]; ring⟩
  · rw [(R.le i V (h V)).1 (Cox.ext_ob_iff_isExt.2 e) (R.on i V _ p) (R.on i V _ q) (R.on i V _ r), mul_add]
  grw [abs_mul, abs_mul, abs_two, (R.le i V (h V)).2 Y (R.on i V Y y)]; linarith [mul_le_mul_of_nonneg_right tiny (Transport.size_nonneg (R.D i).h Y)]

end PolynomialTestReading

variable (G pr F) in
def faint (R : PolynomialTestReading A K Z reg) : Submodule ℝ (∀ V, (K.sheaves reg (Values.R V)).Ob → ℝ) where
  carrier := {δ | ∀ᶠ s : ℝ in 𝓝 0, ∀ i, ∃ h, Vanishes K (R.D i) G pr F (family _ _ (R.test i)) (family (R.D i) (R.t s δ i) h)}
  zero_mem' := .of_forall fun s i => by rw [show R.t s 0 i = R.t₀ i by ext; simp [PolynomialTestReading.t]]; exact ⟨R.test i, fun _ _ _ _ _ _ _ => .refl⟩
  smul_mem' c δ h := (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually h).mono fun s h => by
    rwa [show R.t s (c • δ) = R.t (s * c) δ by ext; simp [PolynomialTestReading.t, mul_assoc]]
  add_mem' {δ ε} h k := (((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).eventually (Eventually.and h k)).mono fun s m i => let ⟨a, h⟩ := m.1 i; let ⟨b, k⟩ := m.2 i
    have e V Y : 2 * R.t s (δ + ε) i V Y = R.t (2 * s) δ i V Y + R.t (2 * s) ε i V Y := by simp [PolynomialTestReading.t]; ring
    have c V := isTest_mean (a V) (b V) (e V)
    ⟨c, fun _ _ x χ Q p q => .mean (h x χ Q p q) (k x χ Q p q) fun V => length_mean (a V) (b V) (e V)⟩

variable [Divisors P] (h : IsFamily pr) (rank : 2 ≤ frank n)

abbrev ModelReadings {X : Model P d} (Y : X.Over) (H : (convex P).Convex) (Z : P → ℝ) := PolynomialTestReading (Y.all.rich H) (Y.all.cox H) Z (Y.all.regular H)

def AreTestsOfNorm {X : Model P d} (Y : X.Over) (H : (convex P).Convex) (Z : P → ℝ) (a : ℝ) (t : ∀ V : Values, ((Y.all.cox H).sheaves (Y.all.regular H) V.R).Ob → ℝ) : Prop :=
  ∀ V, letI T := (Y.all.cox H).sheaves (Y.all.regular H) (Values.R V); T.IsTest (T.LiesOn Z) a (t V)

theorem polars_all {p : Sheaves P → Prop} (k : ∀ᶠ T in theories P d, p T) (X : Model P d) :
    ∀ᶠ H in polars P, ∀ (Y : X.Over) (V : Values), p ((Y.all.cox H).sheaves (Y.all.regular H) V.R) :=
  (polars_above (p := fun _ => p) (zero_mem _) (fun _ => mem_inf_of_left k) X).mono fun _ => Exists.choose_spec

include h rank

theorem eventually_vanishingSubmodule {F₀} (sub : F₀ ⊆ F) {Φ} (m : Φ ∈ vanishingSubmodule d pr G F₀) (X : Model P d) :
    ∀ᶠ H in polars P, ∀ (Y : X.Over) (R : ModelReadings Y H 𝐒) ⦃a χ⦄, AreTestsOfNorm Y H 𝐒 a χ → (fun V => Φ _ (χ V)) ∈ faint G pr F R := by
  induction m using Submodule.span_induction with
  | zero => exact .of_forall fun _ _ _ _ _ _ => zero_mem _
  | add _ _ _ _ a b => exact (a.and b).mono fun _ k Y R _ _ t => add_mem (k.1 Y R t) (k.2 Y R t)
  | smul c _ _ a => exact a.mono fun _ k Y R _ _ t => Submodule.smul_mem _ c (k Y R t)
  | mem Φ m => ?_
  obtain ⟨s, m, ⟨H₀, cv, norm⟩, zero⟩ := m
  obtain ⟨r, zero⟩ := (tendsto_natCast_atTop_atTop.eventually zero).exists
  obtain ⟨𝒮, mem, close⟩ := (witness G s).exists_close (d := d) h rank r
  choose b norm using fun R : ℕ => norm H₀ (by simpa using! Divisors.unit_mem (zero_mem _)) (R + 1) (by simp)
  filter_upwards [polars_above (Tests.Space.mem_div cv) (fun R => Eventually.and (norm R) (mem_inf_of_left (zero.and mem))) X] with H ⟨_, k⟩ Y R a χ t
  have bound V := (k Y V).1 (t V)
  refine (R.eventually_test bound).mono fun x ⟨one, test⟩ i => ⟨test i, fun _ _ x _ Q central names => ?_⟩
  obtain ⟨_, read⟩ := R.exists_test bound i
  obtain none | ⟨⟨V₀⟩⟩ := isEmpty_or_nonempty Values
  · exact .mean .refl .refl none.elim
  obtain ⟨names, good⟩ := names s (sub m)
  simp only [Set.forall_mem_insert, Set.forall_mem_range] at names
  obtain ⟨⟨u, eu, gu⟩, ⟨z, ez, gz⟩, names⟩ := names
  choose w ew gw using names
  have := Fintype.ofFinite (witness G s).κ
  refine .close (AreClose.mono (close (Y.all.regular H) rfl (k Y · |>.2.2) (R.on i) (fun V => ⟨read V, fun M p q => ?_⟩) _ _ (R.sub_le one i) eu ez ew V₀)
    (by rintro _ ⟨f, g, -, rfl⟩; simpa [sub_eq_zero] using (central f _).eq)) (by simpa only [gu, gz, gw])
  exact (((Sheaves.thick_liesOn _).and (Sheaves.thick_liesOn _)).op_congr (χ' := 0) (fun M m => (k Y V).2.1 (t V) M m.1 m.2) _ ⟨p, q⟩).trans (by simp)

theorem exists_faint {Φ} (m : Φ ∈ fading d pr G) : ∀ᶠ F in atTop, ∀ X : Model P d, ∀ᶠ H in polars P, ∀ ε > 0, ∀ (Y : X.Over) ⦃a χ⦄, AreTestsOfNorm Y H 𝐒 a χ →
      ∃ s, AreTestsOfNorm Y H 𝐒 (ε * a) s ∧ ∀ R : ModelReadings Y H 𝐒, (fun V => Φ _ (χ V)) - s ∈ faint G pr F R := by
  obtain ⟨F, H₀, cv, cost⟩ := mem_fading.1 m
  refine (eventually_ge_atTop F).mono fun _ sub X => ?_
  choose Ψ mem norm using fun R k : ℕ => cost H₀ (by simpa using! Divisors.unit_mem (zero_mem _)) (R + 1) (by simp) (1 / (k + 1)) (by positivity)
  filter_upwards [eventually_countable_forall.2 fun k => polars_above (Tests.Space.mem_div cv) (norm · k) X, eventually_countable_forall.2 fun x : ℕ × ℕ =>
    eventually_vanishingSubmodule h rank sub (mem x.1 x.2) X] with H small dies ε p Y a χ t
  obtain ⟨k, lt⟩ := exists_nat_one_div_lt p
  obtain ⟨R, small⟩ := small k
  exact ⟨fun V => Ψ R k _ (χ V), fun V => have s := small Y V (t V); have l := mul_le_mul_of_nonneg_right lt.le (t V).nonneg
    ⟨s.1, s.2.trans l, fun m => (s.3 m).trans (mul_le_mul_of_nonneg_right l (Sheaves.mass_nonneg ..))⟩, fun r => dies (R, k) Y r t⟩

end FormsAsCovers.Summit.Far.Wild
