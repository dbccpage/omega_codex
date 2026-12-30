import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.CornerTestClasses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.StableFamilyPieces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.StepClasses

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open GaussianFoundations GaussianFoundations.Laurent Filter Topology NumberField _root_.FormsAsCovers.Summit.Far.Line
open GaussianFoundations.TestsBoundedBy (even)
open Grand.Limit (Divisors)
open Grand.Variety (ev emb)
open Cone (steps)
open Wild.Base (surface Fn ConstantUltraPower)
open Lift (huge)
open Lift.Worlds (ruleOf weight projections)
open scoped NNReal FormsAsCovers.Summit.Far.Cone

variable {P P' P₀ ι E α : Type} [Divisors P] [Divisors P'] [Graph.Meets 1 P₀] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' o N dim : ℕ} [NeZero d] [NeZero d'] [AddCommGroup E] [Module ℚ E]
  [Countable E] {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} [Algebra ℚ (Fn Y)] {b : Far.Scales.Band P'} {τ : Far.Torus E X₀} {p : Bool → Far.Scales.Point b} [Grand.HasField o]
  [IsPrincipalIdealRing (𝓞 (Grand.Fld o))] [NeZero o] [NeZero N] [Graph.IsGauss (Grand.Fld o)] {G : Tests.Hecke.Good o N} {pr : P' → Graph.Pair o} {guides : Finset (Option ℝ)}
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Line.Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {U : Line.Widths ι d d'} {L : Levels f.lines H H'}
  [Fintype α] [DecidableEq α] {list : Option α → Subquotient₃.Terms X X'} {𝓑 : Diagonal.Base X'} {wide β F₀} {K : Diagonal.Kernel 𝓑 wide β F₀}
  {π : Far.Lined ι X X'} {Λ₀ Λ Λ' : Degrees (ConstantUltraPower Y) (Fn Y)} {δ : π.link.Lowering K.S Λ₀} {t : ℝ} {V : P' → ℝ}
  {s : Subquotient₃.Script list δ U.N (t • L.fits.mid L.h) V} {fl : Subquotient₃.Flow X Λ t} {u : ∀ c, ∃ (d : ℕ) (s : (Fn Y)ˣ), ∀ x ∈ Λ₀.sec c, s.1 * x ∈ Λ.sec d}
  {u' : ∀ c, ∃ (d : ℕ) (s : (Fn Y)ˣ), ∀ x ∈ Λ.sec c, s.1 * x ∈ Λ'.sec d} {σ : Scalars f E (s.frame u fl u').act} {r : PrimeToPointPath Y σ.Ω σ.ord τ.ord p} (c : r.Classes U L σ)
  (ρ : Ray U.N (centred U.N (L.fits.mid L.h)) (L.fits.mid L.h) (s.frame u fl u')) (ν : r.Node G pr guides) {lineTestList : List (Far.Scales.LinePolynomialData d' b)} (W : Global.Walls f lineTestList)
  {T : Far.Steady.Strip σ.Ω} (st : Stairs T τ Y dim) (μ : Far.Torus E X) (γ : X.k →ₒ ConstantUltraPower Y) (κ : ℝ≥0) (a tilt : ℝ)

local notation "𝐀" => X'.self.all.rich H'

variable {c ρ ν W st μ γ κ a tilt} {i₀ k₁ k₂ N' depth : ℕ} {R B B' C C₁ C₂ ε : ℝ} {G' size : ℝ≥0} {D₀ : (surface Y ⊤).Excess} {I : Type} {l : Filter I} {n w wall width : I → ℕ}

theorem eventually_topClassFitsWindow (tops : Far.Steady.HasTopClasses W T σ.ord H' C R B) (C0 : 0 ≤ C) (big : huge d' ≤ U.N) (above : Grand.Limit.IsConvex ((R / 2) • L.h.1 - W.U.1))
    (levels : ∀ᶠ n in atTop, st.j n = W.depth n ∧ L.Late U.z n)
    (light : ∀ n : ℕ, huge d' * (|tilt * (4 ^ n) ^ lineTestList.length| * (B / (4 ^ n) ^ Fintype.card ι * Transport.cost d' 1) + |huge d' * (|tilt| * a)| * huge d') ≤ 1)
    (late : Tendsto (fun i => (n i, wall i)) l (atTop.curry atTop)) {part : ℝ} (pos : 0 < part) {power : ℕ} {k : I → ℕ}
    (side : ∀ᶠ i in l, letI a : ℕ := steps (n i) ^ 6 * (w i + 1); (a : ℝ) ∈ Set.Icc (part * wall i) (n i ^ power * wall i) ∧ k i ≤ a) :
    ∀ᶠ i in l, ∃ height, ∃ e ≥ 0, ⌈e⌉₊ ≤ w i ∧ ∃ top : Far.Steady.Top U.N (n i) (wall i) height e R B W σ T L, TopClassFitsWindow st a tilt (w i) (k i) top := by
  have first := tendsto_fst.comp (late.mono_right curry_le_prod)
  filter_upwards [eventually_of_tendsto_curry late (tops.eventually σ L C0 big above pos power), side, first.eventually levels,
    first.eventually ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (relativeErrorConstant ι (Fin 3 × Bool) d' U.N U.M (Lift.coefficient d')))] with i tops side level deep
  obtain ⟨⟨top⟩, window⟩ := tops _ side.1
  exact ⟨_, _, by positivity, ((Nat.le_mul_of_pos_left _ (by have := U.far; omega)).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))).trans window, top,
    level.1, level.2, deep, ⟨window, le_rfl⟩, Nat.cast_le.2 side.2, light _⟩

theorem gap_le (z : Sizes d d' (Fintype.card ι)) (n : ℕ) {x y : ℝ} (pos : 0 ≤ x) (le : x ≤ y) : 12 * 2 ^ n / (z.period n : ℕ) * x ≤ y / 2 ^ n := by
  have one : (1 : ℝ) ≤ (z.M : ℕ) := Nat.one_le_cast.2 z.M.pos
  rw [z.cast_period, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  field_simp; nlinarith only [one, pos, le]

variable [RamanujanBound.IsHard (lin (ConstantUltraPower Y))]

theorem Setting.eventually_exceeds (h : Setting (lineTestList := lineTestList) c ρ ν st μ γ κ a tilt)
    (accurate : IsAccurate τ dim H' (projections (B := Fin 3 × Bool)) fl.back γ U.M (PrimeToPointPath.bound d') s Lift.first (ρ.const (Fin 3 × Bool) U.M U.z (Lift.coefficient d')) size ε)
    {x : ∀ i, st.StableSubquotientData (Subquotient₃.WildSymbols X X' α) (n i) (w i) D₀ (even '' s.Q)} (steady : Stairs.IsScaleLevelFamily l x size)
    (consts : ∀ i a, Laurent.Lies s.Q a → ((x i).wild (.inr a)).1 = (x i).B.φ (fl.back (ev (emb _ _ (γ a))))) : ∀ᶠ i in l, ∀ ⦃height e⦄ ⦃top : Far.Steady.Top U.N (n i) (wall i) height e R B W σ T L⦄
      (crowns : TopClassFitsWindow st a tilt (w i) (x i).k top), (x i).Exceeds (h.letters crowns D₀) (top.parts (tilt * (4 ^ n i) ^ lineTestList.length) (huge d' * (|tilt| * a)))
        (fun k => weight projections (some ∘ Lift.first) k 0 - weight projections (some ∘ Lift.first) k 1) (Subquotient₃.polyOf list) ε := by
  let J := Σ i height e, {top : Far.Steady.Top U.N (n i) (wall i) height e R B W σ T L // TopClassFitsWindow st a tilt (w i) (x i).k top}
  have le : Tendsto (fun j : J => j.1) (l.comap (·.1)) l := tendsto_comap
  have key := h.exceeds accurate (I := J) (x := (x ·.1)) (top := (·.2.2.2.1)) ⟨steady.1.comp le, steady.2, steady.3, le.eventually steady.4, steady.5.comp le⟩ (consts ·.1) (·.2.2.2.2)
  exact (eventually_comap.1 key).mono fun i k height e top crowns => k ⟨i, height, e, top, crowns⟩ rfl

structure IsLower (z : Sizes d d' (Fintype.card ι)) (L : Levels f.lines H H') (W : Global.Walls f lineTestList) {Ω : Submodule ℚ E} (T : Far.Steady.Strip Ω) (ord : E →+ P' → ℝ) (i₀ : ℕ) (B : ℝ)
    (L₀ : Levels f.lines H H') (depth wall width : ℕ) : Prop where
  mem : (T.core ord depth)⁻ ∈ Deg H'
  late : L₀.Late z i₀
  narrow : ∀ y ∈ L₀.kill, Transport.Dom 𝐀 (((2 * (z.N + z.L) : ℕ) : ℝ)⁻¹ • L₀.h) y.g
  ray (p : P') : L₀.h.1 (Global.middle f p) - L.h.1 (Global.middle f p) ∈ Set.Icc 0 (width * (b.z p + (T.core ord depth)⁻ p))
  normed (big : huge d' ≤ z.N) : W.Normed wall (lowClass late big) (L.norm B i₀)
  inner (j : ℕ) ⦃𝒱 : FormsAsCovers.Bound.Flat.Values⦄ ⦃Q : (X'.self.all.axes H').Mod 𝒱.R⦄ : Wide.IsKilled L₀ Q → Far.Scales.Lies (T.core ord j) Q → Far.Scales.Lies (T.inner lineTestList ord j wall) Q

theorem isLower {J : Type} {Ω₀ : Submodule ℚ E} {T : Far.Steady.Strip Ω₀} {ord : E →+ P' → ℝ} {D : P' → ℝ} {kill : J → P' → ℝ} {g L₀ : Levels f.lines H H'} {m j c : ℕ} (low : W.IsLow D kill R U.z g i₀ m L₀)
    (fixed : L.h.1 ∘ Global.middle f = (g.h.1 + R⁻¹ • W.S) ∘ Global.middle f) (mem : (T.core ord j)⁻ ∈ Deg H')
    (tame : ∀ p, (R⁻¹ • W.Z + D) (Global.middle f p) ∈ Set.Icc 0 (c * (b.z p + (T.core ord j)⁻ p)))
    {Ω : P' → ℝ} (killer : ∃ i, ∃ t > (0 : ℝ), kill i = t • Ω⁺) (inner : ∀ j, ∀ w > (0 : ℕ), ∀ ⦃𝒱 : FormsAsCovers.Bound.Flat.Values⦄ ⦃Q : (X'.self.all.axes H').Mod 𝒱.R⦄,
      Far.Scales.Lies (T.core ord j) Q → Far.Scales.Lies (Ω ∘ f.stretch (w : ℚ)⁻¹) Q → Far.Scales.Lies (T.inner lineTestList ord j w) Q)
    (norm : ∀ ⦃V : FormsAsCovers.Bound.Flat.Values⦄ ⦃Q : (X'.self.all.axes H').Mod V.R⦄, Wide.IsKilled L₀ Q → |W.value (2 ^ m) Q| ≤ L₀.norm B i₀ * Transport.size (L₀.pol i₀) Q) :
    IsLower U.z L W T ord i₀ B L₀ j (2 ^ m) (2 ^ m * c) := by
  refine ⟨mem, low.late, low.narrow, fun p => ?_, fun _ _ _ has => norm has.3, fun j _ _ dead core => inner j _ (by simp) core ?_⟩
  swap
  · obtain ⟨⟨y, eq, kills⟩, i, t, pos, same⟩ := And.intro low.kill killer
    exact Short.lies_of_kills (g := y i) (Far.Line.sec_eq_zero_iff.1 (dead _ (kills ▸ ⟨i, rfl⟩))) pos (by rw [eq, same]; simp; rfl)
  rw [show L₀.h.1 (Global.middle f p) - L.h.1 (Global.middle f p) = 2 ^ m * (R⁻¹ • W.Z + D) (Global.middle f p) from
    (congrArg₂ (· - ·) ((congrFun low.ray p).trans (add_assoc ..).symm) (congrFun fixed p)).trans (add_sub_cancel_left ..)]
  exact ⟨mul_nonneg (by positivity) (tame p).1, by grw [(tame p).2]; push_cast; rw [mul_assoc]⟩

variable (ρ W i₀ k₂) in
def OnCorners {cone} (𝓢 : K.S.Scene (B := 𝓑) cone) [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R] (blocks : Subquotient₃.Block α → Submodule 𝓢.R 𝓢.N) (Z' : Submodule 𝓢.R 𝓢.N) (L₀ : Levels f.lines H H') (wall : ℕ)
    (good : ℝ → ℝ≥0 → ℝ≥0 → Prop) : Prop := ∀ ⦃rule Z M₀ M⦄ ⦃ζ η m θ : ℝ≥0⦄
  ⦃N₀ N₁ : Type⦄ [AddCommGroup N₀] [Module 𝓢.R N₀] [AddCommGroup N₁] [Module 𝓢.R N₁] ⦃S₀ : Subquotient₃.Sheet N₀ X H (Subquotient₃.valuesOf 𝓢)⦄ ⦃S₁ : Subquotient₃.Sheet N₁ X H (Subquotient₃.valuesOf 𝓢)⦄,
  (∀ a, blocks (.rel a) = Z) → s.Finds 𝓢 rule (blocks .main) Z ζ →
  Wide.IsMeasured s fl blocks Z' rule ζ M₀ ρ.row (L.fits.mid L.h) (-(Wide.radius U.z + 2)) (2 * Wide.radius U.z + d + 4) →
  (∀ (𝔹) [Transport.Same (X.self.all.axes H) 𝔹], 𝔹.h = L.fits.mid L.h → ∀ j ∈ Finset.Icc 2 (2 * Wide.radius U.z + 2 : ℤ), Robustness.Ranks.koszulHomologyLength₃ 𝔹 S₀.mod.ground (j • L.fits.mid L.h) ≤ η ∧
    RamanujanBound.len (S₀.mod.obj (j • L.fits.mid L.h)) ≤ m) → Wide.IsMeasured s fl blocks Z' rule ζ M ρ.row (L.fits.mid L₀.h) 0 k₂ →
  (∀ ⦃a b⦄ (s : a ⟶ b), M₀.rank s = S₀.rank s ∧ M.rank s = S₁.rank s) →
  ∀ ⦃𝒲 : FormsAsCovers.Bound.Flat.Values⦄ (J : CategoryTheory.Functor (GenericFibreTheory.Rational.Spaces (Subquotient₃.valuesOf 𝓢).R) (GenericFibreTheory.Rational.Spaces 𝒲.R)) [J.Additive],
  (∀ {U V} (s : U ⟶ V), RamanujanBound.rank (J.map s) = RamanujanBound.rank s) → ∀ ⦃Q error⦄ (late : L₀.Late U.z i₀) (big), Subquotient₃.Rounded (lowClass late big) (k₂ + 1) error ((S₁.mod.free L.fits (U.z.period i₀)).map J) Q →
  Robustness.ExactTestTheory.IsAlong Q → letI κ := Wide.share s; κ * ζ ≤ θ ∧ κ * η ≤ θ ∧ κ * error ≤ θ ∧ κ * m / 2 ^ i₀ ≤ θ → good (κ * ((4 ^ i₀) ^ Fintype.card ι * W.test wall H' Q.obj.chi)) (κ * m) θ

variable {st : Stairs T τ Y d'} {flow : Subquotient₃.ScaledKernel K t} {link : Boxes.Link (surface Y ⊤) X'} {A : I → Diagonal.Native X'} {M : ∀ i, (A i).Limit} {x : Long.Supply st s flow link D₀ l M}
  (rest : x.Rest) (L₀ : I → Levels f.lines H H')

variable (fl u size) in
structure IsServed : Prop where
  based : Subquotient₃.IsWide δ flow
  spans : 𝓑.deep.NeBot ∧ ∃ 𝔅, 𝓑.Spans 𝔅 wide
  fits : ∃ O, s.Fits O
  hom : ∃ j : Fn Y →ₒ X'.self.flat.Fn, ∀ y, j y = link.j y
  acts (i y) : (M i).w (link.j (QuaternionForms.move (s.b.g⁻¹ : Site ≃ Site).toEmbedding (fl.back y))) = s.b.base (flow.scene (M i).host) y
  slow : Cone.AreSlow (st.stage D₀) ∧ Tendsto st.Λ atTop atTop ∧ Tendsto st.G atTop atTop
  bounded : ∀ᶠ i in l, ∑ k, Grand.ParametrisedFamilies.gauge _ (x.Y i k) ⊥ ≤ size
  scalar (i : I) {Λ₁ : Degrees (ConstantUltraPower Y) (Fn Y)} (v) (ψ : σ.Ω) : ∃ z ∈ Subring.center X.self.Fn,
    Wide.IsScalar (Λ' := Λ₁) (𝓢 := flow.scene (M i).host) s fl u v (((M i).w.comp link.j).comp (QuaternionForms.moveHom (s.b.g⁻¹ : Site ≃ Site).toEmbedding)) z (σ.χ ψ)
  low : ∀ᶠ i in l, ∀ y ∈ (L₀ i).kill, ∃ (g : Deg H') (ψ : σ.Ω), (X'.self.all.cox H').form g = y ∧ 0 ≤ g.1 ∧ σ.ord ψ ∘ f.lines.zero ≤ g.1 ∘ f.lines.zero ∧
    (σ.χ ψ).1 ∈ (surface Y ⊤).sec ((x.stock i).g • (st.foot.R (st.j (x.n i)))⁺) ∧ ∀ j, letI z := rest.tower i
      z.hull j (z.gen j z.m) 0 ≤ (z.hull j (z.rel z.m) 0).comap ((M i).w (link.j (σ.χ ψ)))

variable {rest L₀}

set_option maxHeartbeats 3200000 in
theorem Setting.eventually_corner (h : Setting (lineTestList := lineTestList) c ρ ν st μ γ κ a tilt) (counts : Counts U k₁ k₂ N' C₁ C₂ G') (card : lineTestList.length = Fintype.card ι) (B0 : 0 < B')
    (norm : B * Transport.cost d' 1 * Transport.cost d' 2 = B' ∧ huge d' * (|tilt| * B' + |huge d' * (|tilt| * a)| * huge d') ≤ 1)
    (accurate : IsAccurate τ d' H' (projections (B := Fin 3 × Bool)) fl.back γ U.M (PrimeToPointPath.bound d') s Lift.first (ρ.const (Fin 3 × Bool) U.M U.z (Lift.coefficient d')) (1 + size) ε)
    (served : IsServed (fl := fl) (u := u) (size := size) rest L₀) (slope : ∀ e, f.slope L.h e ≤ 2 ^ i₀)
    (central : ∀ (q : Lift.Frac 𝐀) (ψ : σ.Ω), q.IsPencil (σ.ord ψ) (σ.x ψ) → f.low H' q.1.u.x = 1 ∧ f.low H' (q.1.s q.2).x ∈ Subring.center _)
    (lower : ∀ᶠ i in l, IsLower U.z L W T σ.ord i₀ B' (L₀ i) depth (wall i) (width i) ∧ depth ≤ W.depth (x.n i) ∧ width i ≤ steps (x.n i) ^ 6 * (x.w i + 1) ∧
      times (((M i).w.comp link.j).comp (QuaternionForms.moveHom (s.b.g⁻¹ : Site ≃ Site).toEmbedding)) ((widths (width i) (width i) depth μ h.leads.cuts).of (4 * U.N)) (x.Y i .main) ≤ x.M i)
    (tops : ∀ᶠ i in l, ∃ height, ∃ e ≥ 0, ⌈e⌉₊ ≤ x.w i ∧ ∃ top : Far.Steady.Top U.N (x.n i) (wall i) height e R B W σ T L, TopClassFitsWindow st a tilt (x.w i) (x.stock i).depth top) {least : ℝ≥0}
    (pos : 0 < least) : ∀ᶠ i in l, OnCorners ρ W i₀ k₂ (flow.scene (M i).host) (rest.blocks i) (x.Z' i) (L₀ i) (wall i) fun v m θ => least ≤ θ → letI θ := Wide.cornerTestConstant U.z k₂ G' * θ
      tilt * v ≤ ε + oneSidedCornerConstant k₁ k₂ U.z C₁ C₂ * θ + |huge d' * (|tilt| * a)| * (huge d' * (Transport.cost d' 1 * ((d' + 1) * (↑(m + θ) + (Wide.growth U.z + fee U.z) * θ)))) := by
  obtain ⟨⟨j, eq⟩, ⟨_, _, spans⟩, _, fits⟩ := And.intro served.hom (And.intro served.spans served.fits)
  have steady := rest.areSteady j eq γ served.acts served.slow.1 served.slow.2 served.bounded
  have first := tendsto_fst.comp (x.late.1.mono_right curry_le_prod)
  filter_upwards [lower, tops, served.low, h.eventually_exceeds (W := W) (R := R) (B := B) (wall := wall) accurate steady (rest.consts j eq γ served.acts),
    rest.eventually_plain served.based spans fits (add_pos pos pos), rest.eventually_piece (u := u) served.based j eq γ served.acts h.chart steady (Set.disjoint_left.2 fun _ a ⟨_, _, b⟩ =>
      ((s.frame u fl (h.chart 0)).isRing.subset a).elim fun _ x => TestsBoundedBy.even_ne_odd _ _ (b.trans x.symm)) pos, steady.size, first.eventually_gt_atTop (i₀ + d'),
    (served.slow.2.1.comp first).eventually_ge_atTop (8 * U.N),
    first.eventually (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop ((1 + size : ℝ≥0) : ℝ)).eventually_le_const (NNReal.coe_pos.2 pos))]
  rintro i ⟨lower, shallow, short, twist⟩ ⟨height, e, e0, narrow, top, crowns⟩ low exceeds plain pieces bounded lt (long : _ ≤ st.Λ (x.n i)) (gap : _ / 2 ^ x.n i ≤ _)
  intro rule Z M₀ M₁ ζ η m θ _ _ _ _ _ _ S₀ S₁ rel finds one fair two twins 𝒲 J _ ranks Q error late big round thick small le
  have corner := h.corner (𝓢 := flow.scene (M i).host) (φ := ((M i).w.comp link.j).comp (QuaternionForms.moveHom (s.b.g⁻¹ : Site ≃ Site).toEmbedding)) (χ := (rest.stableTowerFamily j eq γ served.acts i).B.φ)
    (blocks := rest.blocks i) (Y' := x.Y' i) (Z := Z) (Z' := x.Z' i) (ε := least) (ζ := ζ) (m := m) (η := η) (θ := θ) (rule := rule) counts crowns card late big lt ⟨e0, B0⟩ norm (lower.inner _)
    lower.narrow ⟨shallow, lower.mem⟩ lower.ray slope (lower.normed big) fun ⟨_, r⟩ m c => by
    obtain ⟨j, (rfl : (top.cls.frac j).1 = _)⟩ := top.cls.charts.le m
    have pencil : (top.cls.frac j).IsPencil (σ.ord (top.root j)) (σ.x (top.root j)) := by
      rw [show σ.ord (top.root j) = _ from map_ratCast_smul σ.ord ℚ ℝ (top.cls.k : ℚ)⁻¹ _, Rat.cast_inv, Rat.cast_natCast]; exact top.cls.pencil j
    obtain ⟨one, mem⟩ := central _ _ pencil
    refine ⟨one ▸ .one_left c, ?_⟩
    obtain rfl | is := pencil.other r; · exact (Subring.mem_center_iff.1 mem c).symm
    rw [show f.low H' ((top.cls.frac j).1.s r).x = 1 from (congrArg _ (is.2.2.2.trans ((congrArg (·.x) is.2.1).trans (ite_eq_left is.1)).symm)).trans one]; exact .one_left c
  obtain ⟨o, corner, large⟩ := (corner.and (eventually_ge_atTop (width i + top.exists_le.choose))).exists
  have fast {e m} : st.IsFast (x.n i) e (widths e m (W.depth (x.n i)) μ h.leads.cuts) := crowns.depth ▸ isFast h.grounded h.leads.onto h.suits.sec h.same
  have widen := h.widen (e' := 2 * (width i + ⌈e⌉₊)) (m' := o) (C := 0) crowns ⟨le_rfl, top.mem.2⟩
      ⟨le_rfl, fun _ => add_nonneg (nsmul_nonneg (h.leads.cuts.nonneg _) _) (nsmul_nonneg (le_max_right ..) _)⟩
  choose piece base hi lo using fun k : Fin (steps (x.n i) ^ 6) => pieces (h.moves _) widen
    (And.intro (widths_mono (e := width i) (m := width i) μ h.leads.cuts (by omega) (by omega) shallow) (widths_mono (e := ⌈e⌉₊) (m := top.exists_le.choose) μ h.leads.cuts (by omega) (by omega) le_rfl))
    fast fast (by
      grw [max_eq_left (by omega), narrow.trans ((x.w i).le_succ.trans (Nat.le_mul_of_pos_left _ (NeZero.pos (steps (x.n i) ^ 6)))), short, ← long]
      exact le_of_eq_of_le (by rw [Nat.succ_eq_add_one]; ring) (Nat.mul_le_mul_right _ (x.numbers i).2.1)) twist k k.2
  obtain ⟨k, y, excess, value⟩ := exceeds crowns (piece · |>.top) fun k => by rw [h.ring_eq, ← hi, ← lo]; exact ⟨rfl, rfl⟩
  rw [sum_weights] at excess
  refine (corner (piece k) ⟨served.scalar i _, ?_, ?_, fun y m => ?_⟩ (Slow.same_gauge flow _) plain rel finds one fair two twins J ranks round thick
    ⟨le, small.1, small.2.1, small.2.2.1, small.2.2.2, ?_⟩ (D₀ := D₀) (y := y) fun q => ?_).trans (by gcongr)
  · rw [hi, lo]; exact fun _ m => (rest.stableTowerFamily j eq γ served.acts i).contracted m k
  · rw [hi, lo]; exact fun _ _ m => (rest.stableTowerFamily j eq γ served.acts i).kills m k
  · obtain ⟨g, ψ, form, pos, le, mem, dead⟩ := low y m
    rw [hi, lo]
    exact ⟨g, ψ, form, pos, le, ⟨_, mem⟩, (rest.pieceCondition i).kills _ _ _ (st.foot.crosses Y).fast ((Nat.le_mul_of_pos_left _ two_pos).trans ((rest.stableTowerFamily j eq γ served.acts i).twist_le k.2.le))
      mem le_rfl (by rwa [Wide.move_central (σ.χ ψ).2])⟩
  · refine (gap_le U.z _ ENNReal.toReal_nonneg (ENNReal.toReal_le_coe_of_le_coe (b := 1 + size) ?_)).trans (gap.trans (NNReal.coe_le_coe.2 le))
    exact (QuaternionForms.Gauge.mono_left _ ((base k).trans_le (Submodule.pi_mono fun j _ => (rest.tower i).hull_mono j (((rest.tower i).mono j).1 (Nat.zero_le _)) le_rfl))).trans bounded
  have poly := s.lift_poly (flow.scene (M i).host) (flow.contracts _) γ
  have letters e : (rest.stableTowerFamily j eq γ served.acts i).B.φ ((h.letters crowns D₀).letter e) = (s.b.base (flow.scene (M i).host) (s.letter e)).compLeft _ :=
    (congrArg _ (h.letter_eq _ e)).trans (congrArg (LinearMap.compLeft · (Subquotient₃.Block α)) (served.acts i _))
  specialize value q
  simp only [letters, show (h.letters crowns D₀).J = _ from h.move_eq _] at value
  exact funext poly ▸ value

theorem le_bound : 3 * (Fintype.card (Fin 3 × Bool) * huge d') ≤ PrimeToPointPath.bound d' := by
  have := Lift.huge_pos (r := d')
  refine le_trans ?_ (Real.le_coe_toNNReal _); norm_num; nlinarith only [this]

theorem exists_abs_le (pos : 0 < tilt) (a0 : 0 ≤ a) : ∃ A, ∀ ⦃v ε : ℝ⦄ ⦃m θ : ℝ≥0⦄, (∀ s ∈ [tilt, -tilt], letI θ := Wide.cornerTestConstant U.z k₂ G' * θ
    s * v ≤ ε + oneSidedCornerConstant k₁ k₂ U.z C₁ C₂ * θ + |huge d' * (|s| * a)| * (huge d' * (Transport.cost d' 1 * ((d' + 1) * (↑(m + θ) + (Wide.growth U.z + fee U.z) * θ))))) →
      |v| ≤ huge d' ^ 2 * Transport.cost d' 1 * (d' + 1) * a * m + A * θ + ε / tilt := by
  refine ⟨(oneSidedCornerConstant k₁ k₂ U.z C₁ C₂ / tilt + huge d' ^ 2 * Transport.cost d' 1 * (d' + 1) * a * (1 + Wide.growth U.z + fee U.z)) * Wide.cornerTestConstant U.z k₂ G', fun v ε m θ h => ?_⟩
  simp only [List.forall_mem_cons, abs_neg, abs_of_pos pos, abs_of_nonneg (mul_nonneg (Lift.huge_pos (r := d')).le (mul_nonneg pos.le a0)), neg_mul] at h
  refine le_of_mul_le_mul_left (le_of_eq_of_le (by rw [abs_mul, abs_of_pos pos]) ((abs_le'.2 ⟨h.1, h.2.1⟩).trans_eq ?_)) pos
  push_cast; field_simp; ring

end FormsAsCovers.Summit.Far.End
