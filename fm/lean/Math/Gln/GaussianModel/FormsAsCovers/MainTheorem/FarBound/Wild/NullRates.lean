import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Gauges
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LayeredBoxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.LongModuleLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.HeckeRecurrence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.ClassesOnModel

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

variable (D) in
abbrev family (t : ∀ V : Values, 𝔸.Mod V.R → ℝ) (h : ∀ V, D.IsTest (t V)) : Family (Lift.Sym A) ⟨huge d, huge_pos.le⟩ :=
  ⟨fun V => D.length (t V), fun V => (h V).isSylvester, fun V => (h V).length_le⟩

def Monomial.poly : Monomial K D →* FreeRing (Lift.Sym A) := ⟨⟨fun u => (u.l.map (.of <| .frac ·)).reverse.prod, rfl⟩, fun a b => by simp [show (a * b).l = _ ++ _ from rfl]⟩

theorem Monomial.act_poly {C : Type*} [Category C] [Abelian C] (T : Ops (Lift.Sym A) C) (u : Monomial K D) :
    Hall.act (Worlds.poly T.e) u.poly = op (T.e <| .frac ·) u := by
  simp only [poly, op, MonoidHom.coe_mk, OneHom.coe_mk]
  induction u.l <;> simp [← Hall.act_comp, Hall.act_one, *]

variable (D) in
def commutators : Set (FreeRing (Lift.Sym A)) := {p | ∃ f g, f.1 ∈ D.charts ∧ .of (.frac f) * .of g - .of g * .of (.frac f) = p}

variable {n M : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] [NeZero M] [IsGauss (Grand.Fld n)] {G : Good n M} {E : AddSubgroup (Exponent (base n))}
  {pr : P → Graph.Pair n}

variable (G) in
def witnessed : AddSubgroup (Exponent (base n)) := (Submodule.span ℤ (guideUnits G)).toAddSubgroup

theorem countable_witnessed : (witnessed G : Set (Exponent (base n))).Countable := by
  have := (countable_guideUnits (G := G)).to_subtype
  rw [witnessed, ← Subtype.range_coe (s := guideUnits G), ← Finsupp.range_linearCombination]; exact Set.countable_range _

variable (G) in
def witness (s : Option ℝ) : Witness G ⊤ s :=
  letI W := (exists_layered (E := witnessed G) G s Submodule.subset_span).choose; letI i (φ : regular (witnessed G)) : regular ⊤ := ⟨φ, trivial, φ.2.2⟩
  ⟨W.κ, i W.u, i W.z, (i <| W.w ·), W.ε, W.pos, W.C, W.le, W.leg⟩

theorem witness_mem (s) : letI W := witness G s; ∀ φ ∈ insert W.u (insert W.z (Set.range W.w)), φ.1 ∈ witnessed G := by
  rintro _ (rfl | rfl | ⟨_, rfl⟩) <;> exact (Subtype.property (p := (· ∈ regular (witnessed G))) _).1

theorem isLayered_witness (s) : (witness G s).IsLayered := fun _ _ _ c => ((exists_layered (E := witnessed G) G s Submodule.subset_span).choose_spec c).imp fun _ =>
  .imp_right <| .imp_left fun h => by simp only [Set.forall_mem_insert, Set.forall_mem_range] at h ⊢; exact h

variable (K D pr) in
def HasOrderAndValue {Φ : Type} [Ring Φ] (x : Lift.Sym A → Φ) (φ : Exponent (base n)) (y : Φ) : Prop :=
  ∃ u : Monomial K D, K.ord u.V = orders (pr · |>.det) φ ⊔ 0 ∧ FreeRing.lift x u.poly = y

variable (K D G pr) in
def Vanishes (F : Finset (Option ℝ)) {C} (f₀ f : Family (Lift.Sym A) C) : Prop := ∀ ⦃Φ : Type⦄ [Ring Φ] (x : Lift.Sym A → Φ) (χ : Exponent (base n) → Φ)
  (Q : ∀ ⦃κ : Type⦄, Φ → Φ → (κ → Φ) → Prop), (∀ f y, Commute (x (.frac f)) y) → (∀ s ∈ F, letI W := witness G s; (∀ φ ∈ insert W.u (insert W.z (Set.range W.w)), HasOrderAndValue K D pr x φ (χ φ)) ∧
    Q (χ W.u) (χ W.z) (χ <| W.w ·)) → letI v := FreeRing.lift x; Faint {p | v p = 0} f₀ (fun _ u z w => Q (v u) (v z) (v <| w ·)) f

theorem isTest_mean {V : Values} {t u v : 𝔸.Mod V.R → ℝ} (h : D.IsTest u) (k : D.IsTest v) (e : ∀ Y, 2 * t Y = u Y + v Y) : D.IsTest t :=
  ⟨fun X Y Z t a b c => by linarith [h.1 t a b c, k.1 t a b c, e X, e Y, e Z], fun X x => by
    have := mul_le_mul_of_nonneg_left (abs_add_le (u X) (v X)) (huge_pos (r := d)).le
    rw [← e, abs_mul, abs_two] at this; linarith [h.2 x, k.2 x]⟩

theorem length_mean {V : Values} {t u v : 𝔸.Mod V.R → ℝ} (h : D.IsTest u) (k : D.IsTest v) (e : ∀ Y, 2 * t Y = u Y + v Y) (T) :
    2 * D.length t T ≤ D.length u T + D.length v T := by
  simpa using! Lift.Rule.size_mean (s := D.rule V.R) (t := t) (X := (pencil D.charts).obj T) (τ := (cond · u v)) (Bool.rec k.cls h.cls) fun Y _ => by simp [e]

theorem inf_legs : (orders (pr · |>.det) (fast G) ⊔ 0) ⊓ (orders (pr · |>.det) (fast G).exponentFieldMirror ⊔ 0) = special pr G.v := funext fun p => congrArg₂ min
  ((congrArg (max · 0) (Graph.val_anomalyExponent ..)).trans (Period.Local.zeros_fieldAnomaly G (pr p).det_fixed).1.symm)
  ((congrArg (max · 0) (Graph.val_fmirror_anomalyExponent ..)).trans (Period.Local.zeros_fieldAnomaly G (pr p).det_fixed.isFixed_fieldMirror).1.symm)

variable [Divisors P] (h : IsFamily pr) (rank : 2 ≤ frank n)
include h rank

set_option quotPrecheck false
local notation "𝐒" => special pr G.v

theorem on_special {p} (q : 0 < 𝐒 p) : IsFinite (pr p).det ∧ ∀ s, up (guideOn pr G s) p = guide G s (pr p).det ∧ 0 ≤ guide G s (pr p).det := by
  have pl := Fibres.places h rank
  have m := (Fibres.isNode_special h G.v).mem p q
  have f : IsFinite (pr p).det := ⟨Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left (lt_min_iff.1 q).1 Graph.GraphBandOrders.step_pos.le),
    (pr p).det.fieldMirror_z.symm.trans (Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left (lt_min_iff.1 q).2 Graph.GraphBandOrders.step_pos.le))⟩
  refine ⟨f, ?_⟩
  rintro (_ | x)
  · exact ⟨congrFun (Fibres.on_up (Summit.Hecke.guide_none (pr := pr) G ▸ Tests.Space.mem_div (G.flat pl).1.1)) ⟨p, m⟩, (Period.Local.zeros_fieldAnomaly G (pr p).det_fixed).2.1 f.1⟩
  exact ⟨congrFun (Fibres.on_up (Submodule.smul_mem _ _ (G.linked_div pl h.dets x))) ⟨p, m⟩,
    mul_nonneg (by positivity) (Graph.band_nonneg _ fun _ => Tests.Hecke.link_nonneg G.le_step)⟩

set_option maxHeartbeats 1600000 in
theorem Witness.exists_close {s} (W : Witness G E s) (r : ℕ) : ∃ 𝒮 ∈ theories P d, ∀ ⦃Γ B S : Type⦄ [AddCommGroup Γ] [DecidableEq Γ] [Module ℝ Γ] [Ring B] [SetLike S B]
    [AddSubgroupClass S B] ⦃𝒜 : Γ → S⦄ [GradedRing 𝒜] ⦃𝔸 : Axes 𝒜 d⦄ ⦃A : Rich 𝔸⦄ ⦃K : Cox 𝔸 P⦄ (reg : RegularFrom 𝔸 0) ⦃D : Support A⦄, A.nef = K.nef →
    letI T (V : Values) := K.sheaves reg V.R; (∀ V, T V ∈ 𝒮) → (∀ V Y, D.Has Y → (T V).LiesOn 𝐒 (ob Y)) → ∀ ⦃a⦄ ⦃δ : ∀ V, (T V).Ob → ℝ⦄,
    (∀ V, (T V).IsTest ((T V).LiesOn 𝐒) a (δ V) ∧ ∀ M, (T V).LiesOn 𝐒 M → (T V).LiesOn (up (guideOn pr G s) - (r : ℝ) • 𝐒) M → δ V M = 0) →
    ∀ ⦃t t₀⦄ k k₀, (∀ V Y, t V Y - t₀ V Y ≤ |δ V (ob Y)|) → ∀ ⦃u z : Monomial K D⦄ ⦃w : _ → Monomial K D⦄, letI V (φ : regular E) := orders (pr · |>.det) φ ⊔ 0
    K.ord u.V = V W.u → K.ord z.V = V W.z → (∀ i, K.ord (w i).V = V (W.w i)) → Values →
      AreClose (family D t k) (family D t₀ k₀) (commutators D) u.poly z.poly (w · |>.poly) := by
  have := Fintype.ofFinite W.κ
  set val := orders fun p => (pr p).det
  have cv φ : val φ ∈ (whole P).Convex := Divisors.unit_mem (h.dets.unit φ)
  have pos {u} (m : u ∈ (whole P).Div) := Tests.Space.sup_div m (zero_mem _)
  have dv φ := pos (Tests.Space.mem_div (cv φ))
  have node := (Fibres.isNode_special h G.v).div
  have eq : (val (fast G) ⊔ 0) ⊓ (val (fast G).exponentFieldMirror ⊔ 0) = 𝐒 := inf_legs
  let g := W.C • (up (guideOn pr G s) ⊔ 0); let far := W.C • ((up (guideOn pr G s) - r • (val W.z ⊔ 0)) ⊔ 0)
  let junk i := ((1 + W.ε) • (val W.u ⊔ 0) - val (W.w i) ⊔ 0 - g) ⊔ 0
  have flat (φ : regular E) := Sheaves.Flat.eventually node (dv φ) <| have e p (q : 0 < 𝐒 p) := max_eq_left (φ.2.2 ⟨(pr p).det_fixed, (on_special h rank q).1⟩)
    ⟨⟨_, cv φ, e⟩, _, cv (-φ), fun p q => (congrArg _ (e p q)).trans (map_neg ..).symm⟩
  have band := Sheaves.Flat.eventually node (pos (Fibres.up_div (guideOn pr G s))) <| by
    suffices ∃ a ∈ (whole P).Convex, ∃ b ∈ (whole P).Convex, ∀ p, IsFinite (pr p).det → guide G s (pr p).det = a p ∧ guide G s (pr p).det = -b p by
      obtain ⟨a, x, b, y, e⟩ := this
      refine ⟨⟨a, x, fun p q => ?_⟩, b, y, fun p q => ?_⟩ <;> obtain ⟨f, k⟩ := on_special h rank q <;> simp [k s] <;> linarith [e p f]
    obtain _ | σ := s
    · exact ⟨_, cv (fast G), _, cv (-fast G), by simp [guide, val, Graph.val_anomalyExponent]⟩
    obtain ⟨a, b, x, y, e⟩ := h.dets.flatOn_finite_band Tests.Hecke.contDiff_link (Tests.Hecke.hasCompactSupport_link (σ := σ) G.le_step)
    have c : 0 ≤ 1 + (Real.exp (σ - Graph.step G.v / 2))⁻¹ := by positivity
    exact ⟨_, Divisors.smul_mem c x, _, Divisors.smul_mem c y, fun p f => ⟨congrArg _ (e p f).1, (congrArg _ (e p f).2).trans (mul_neg ..)⟩⟩
  have leg φ := ((whole P).eventually_nef (map_neg val φ ▸ cv (-φ))).and (((whole P).eventually_nef ((whole P).sup_mem (map_neg val φ ▸ cv (-φ)) (zero_mem _))).and
    ((whole P).eventually_nef (cv φ)))
  have dg : g ∈ (whole P).Div := nsmul_mem (pos (Fibres.up_div _)) _
  have div := (Tests.Space.eventually_div node).and ((Tests.Space.eventually_div (u := far) (nsmul_mem (pos (sub_mem (Fibres.up_div _) (nsmul_mem (dv _) _))) _)).and
    (Tests.Space.eventually_div (u := ∑ i, junk i) (sum_mem fun i _ => pos (sub_mem (sub_mem (Submodule.smul_mem _ _ (dv _)) (dv _)) dg))))
  refine ⟨_, mem_inf_of_left (((flat W.u).and ((flat W.z).and band)).and (((leg (fast G)).and (leg (fast G).exponentFieldMirror)).and div)),
    fun Γ B S _ _ _ _ _ _ 𝒜 _ 𝔸 A K reg D same mem on a δ test t t₀ k k₀ le u z w eu ez ew V₀ => ?_⟩
  obtain ⟨fl, legs, dS, df, dj⟩ := mem V₀
  obtain ⟨⟨g', eg⟩, ⟨f', ef⟩, j', ej⟩ := And.intro (K.mem_div.1 (fl.2.2.nsmul W.C).1) (And.intro (K.mem_div.1 df) (K.mem_div.1 dj))
  have j0 i p : 0 ≤ junk i p := le_max_right ..
  have C0 : (0 : ℝ) ≤ W.C := by positivity
  let C : Certificate W.κ 𝐒 K D := ⟨u, z, w, g', f', j', W.C * r, W.ε, W.pos, by rw [eg, ef]; constructor <;> exact fun _ => nsmul_nonneg (le_max_right ..) _,
    funext fun p => by
      rw [ej, Pi.inf_apply, Finset.sum_apply]
      obtain o | q := ((le_inf le_sup_right le_sup_right).trans eq.le p).eq_or_lt
      · exact o ▸ min_eq_right (Finset.sum_nonneg fun i _ => j0 i p)
      obtain ⟨f, k⟩ := on_special h rank q
      have f := And.intro (pr p).det_fixed f
      rw [Finset.sum_eq_zero (f := (junk · p)) fun i _ => max_eq_right (by simp [val, g, k s, W.u.2.2 f, (W.w i).2.2 f]; linarith [W.le f i])]; exact min_eq_left q.le,
    fun i p => by
      have := (le_max_left ..).trans (Finset.single_le_sum (fun i _ => j0 i p) (Finset.mem_univ i))
      simp [eu, ew, eg, ej, g] at this ⊢; linarith,
    fun p => by
      simp [eg, ez, ef, far, mul_assoc, ← mul_add]; gcongr
      exact max_le (le_add_of_sub_left_le (le_max_left ..)) (by positivity)⟩
  obtain ⟨b, b0, long⟩ := C.exists_length_le reg same legs.1 legs.2 eq (K.mem_div.1 dS)
  have a0 := (test V₀).1.nonneg
  refine ⟨a * b, by positivity, C.r + 1, fun m => (long m).elim fun c ⟨c0, long⟩ => ⟨a * c, by positivity, fun j V T rel zero dvd => ?_⟩⟩
  simp only [Divides, ← map_mul Monomial.poly, ← map_pow Monomial.poly, Monomial.act_poly] at zero dvd
  rw [len_cokernel, len_cokernel, ← map_pow, ← map_pow, Monomial.act_poly, Monomial.act_poly, ← len_cokernel, ← len_cokernel, add_assoc, mul_assoc a, mul_assoc a,
    mul_assoc a, ← mul_add]
  refine long j V.R (on V) ⟨eu ▸ (mem V).1.1, ez ▸ (mem V).1.2.1, eg ▸ (mem V).1.2.2.nsmul _⟩ (test V).1 (fun M x ⟨j, y⟩ => (test V).2 M x ⟨j * W.C, Sheaves.kills_mono _ y fun p => ?_⟩)
    (k V).cls (k₀ V).cls (fun Y _ => le V Y) (fun f g m => by simpa [← Hall.act_comp, sub_eq_zero] using rel _ ⟨f, g, m, rfl⟩) ⟨zero, dvd⟩
  have l : 𝐒 p ≤ max (val W.z p) 0 := by rw [← eq]; obtain e | e := W.leg <;> rw [e]; exacts [min_le_left .., min_le_right ..]
  obtain o | o := le_total (up (guideOn pr G s) p - r * max (val W.z p) 0) 0
  · simp [C, ef, far, max_eq_right o]
  · intro _; simp [C, ef, far, max_eq_left o, mul_assoc]; gcongr

omit h rank in
theorem polars_above {H₀} (m : H₀ ∈ (convex P).Div) {p : ℕ → Sheaves P → Prop} (k : ∀ R : ℕ, ∀ᶠ T in above d H₀ (R + 1), p R T) (X : Model P d) :
    ∀ᶠ H in polars P, ∃ R, ∀ (Y : X.Over) (V : Values), p R ((Y.all.cox H).sheaves (Y.all.regular H) V.R) := by
  filter_upwards [Fibres.polars_mem m, eventually_countable_forall.2 fun R => FormsAsCovers.Summit.Hecke.eventually_polars_of_eventually_rich (Fibres.eventually_theories.1 (eventually_inf_principal.1 (k R)))] with H ⟨c, dom⟩ k
  obtain ⟨R, l⟩ := exists_nat_ge c
  refine ⟨R, fun Y V => k R _ (fun g c => ⟨g, c, rfl⟩) ⟨_, _, _, _, _, _, _, _, _, rfl⟩ ⟨Submodule.span_le.2 (by rintro _ ⟨g, c, rfl⟩; exact Tests.Space.mem_div c),
    (R + 1 : ℝ) • (Y.all.axes H).h - ⟨H₀, c, dom⟩, ?_, rfl⟩⟩
  change (R + 1 : ℝ) • H.1 - H₀ ∈ (convex P).Convex
  convert add_mem dom.2 ((convex P).Convex.smul_mem (show 0 ≤ R + 1 - c by linarith) H.2) using 1; module

end FormsAsCovers.Summit.Far.Wild
