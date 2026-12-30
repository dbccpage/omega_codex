import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.GraphValue
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FactorTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.UnboundedLegDegree

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Period FormsAsCovers.Close Filter Topology NumberField MeasureTheory Real
open Grand (HasField Fld frank fdeg Arith thetaCode)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (Pair IsGauss IsFinite)
open FormsAsCovers.Near.Copy (whole)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)

variable {n N d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero d] {P : Type} [Divisors P] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

theorem exists_fits {u : P → ℝ} (h : u ∈ (whole P).Div) : ∀ᶠ G in atTop, Fits G u :=
  let ⟨H, dom⟩ := Space.exists_dominates h; ((eventually_ge_atTop |H|).and (eventually_ge_atTop |u|)).mono fun _ l => ⟨H, dom, fun p => ⟨l.1 p, l.2 p⟩⟩

theorem blend_div {V W u : P → ℝ} (a : V ∈ (whole P).Div) (b : W ∈ (whole P).Div) (m : u ∈ units P) (v : 0 ≤ V) (l : V ≤ W) : blend V W u ∈ (whole P).Div :=
  let ⟨_, a, b, c⟩ := ((exists_fits a).and ((exists_fits b).and (exists_fits (Space.mem_div (unit_convex m))))).exists; (a.blend b c v l).div

def fibreOf {H : (convex P).Convex} (T : Sheaves P) (f : P → ℝ) (χ : T.Ob → ℝ) (M : T.Ob) (g : Deg H) : ℝ := χ (T.twist g M) - χ (T.twist (-f) (T.twist g M))

variable (P) in
abbrev PolarisedTester : Type := ∀ H : (convex P).Convex, (Deg H → ℝ) →ₗ[ℝ] ℝ

section
variable {ι : Type} {Z : Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} {D : Base B (total P) 𝒯} {l : List ((P → Pair n) × ℂ)} {lines : List (P → ℝ)}

variable (N d φ D l lines) in
def integrals : Submodule ℝ (PolarisedTester P × (Z → ℝ)) where
  carrier := {x | (Continuous x.2 ∧ HasCompactSupport x.2) ∧ ∀ᶠ T in theories P d, ∀ ⦃H a χ V g⦄, T.Div = Deg H → T.IsTest (fun _ => True) a χ → IsThick D T V →
    IsDensity N D φ l T (T.op (points lines) χ) V g → x.1 H (fibreOf T D.fast χ V) = ∫ z, x.2 z * g z}
  zero_mem' := ⟨⟨continuous_const, .zero⟩, by simp⟩
  add_mem' a b := ⟨⟨a.1.1.add b.1.1, a.1.2.add b.1.2⟩, (a.2.and b.2).mono fun _ h _ _ _ _ _ e t k g => by
    simpa [h.1 e t k g, h.2 e t k g, add_mul] using (integral_add ((a.1.1.mul g.1).integrable_of_hasCompactSupport (μ := volume) a.1.2.mul_right)
      ((b.1.1.mul g.1).integrable_of_hasCompactSupport b.1.2.mul_right)).symm⟩
  smul_mem' c _ a := ⟨⟨a.1.1.const_smul c, compact_smul a.1.2 c⟩, a.2.mono fun _ h _ _ _ _ _ e t k g => by simp [h e t k g, mul_assoc, integral_const_mul]⟩

theorem integrals_congr {x Ψ} (h : x ∈ integrals N d φ D l lines) (e : ∀ z, Ψ z = x.2 z) : (x.1, Ψ) ∈ integrals N d φ D l lines := funext e ▸ h

theorem filtered_mem {t : ℕ → PolarisedTester P} {Ψ} (h : ∀ j : ℕ, (t j, Z.shift (Z.real j) Ψ) ∈ integrals N d φ D l lines) (w : Weights) (L : ℕ) :
    (filtered w t L, w.far L Ψ) ∈ integrals N d φ D l lines :=
  Set.mem_of_eq_of_mem (by simp [filtered, Weights.far, prod_mk_sum]) (sum_mem (t := .univ) fun j _ => Submodule.smul_mem _ (w.c L j) (h ((j.1 + 1) * L)))

end

variable [IsGauss (Fld n)] {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Y : Flow} {M : GaussianFoundations.Integers.Cover (thetaCode L) Y}
  {C : GaussianFoundations.Integers.Realisation M L'} {Γ : LanglandsGroupTheory.Labels M (Fld n)} {Fr : DegOne (Fld n) → flow Γ} {S : Finset (Place (Fld n))} {pr : P → Pair n} {ρ : ℝ → ℝ}
  (X : Cover.Bands (n := Graph.base n) C Γ S Fr fun p => (pr p).det) (R : NestedBandPair (n := Graph.base n) (fun p => (pr p).det) S) (J : X.legs) {K : FactorListData P n}

theorem NestedBandPair.hasProfile {θ : flow Γ → ℝ} {u s} (cont : Continuous θ) (mild : θ ∈ Cover.mild _) (eq : ∀ p, IsFinite (pr p).det → X.order p θ = u p)
    (small : ∀ y, |s - (flow Γ).pos y| ≤ 1 / 5 → |θ y| ≤ exp ((flow Γ).pos y) / fdeg n) : HasProfile X.base J (blend (R.V s) (R.W s) u) (R.profile θ s) := by
  have w := (R.le s).1.trans (R.le s).2
  have lies := X.lies (pr · |>.det_fixed)
  obtain ⟨k, near⟩ := R.blend_near cont small lies mild eq
  refine ⟨0, .zero, fun ε _ => ⟨|k|, fun p q => ?_⟩⟩
  replace q := (X.base.z_pos q).trans_eq (congrFun₂ X.orders.legs.1 _ p)
  have := Cover.special_nonneg (pr · |>.det) J.1.prime p
  erw [X.orders.order, map_zero, mul_zero, zero_add, show X.base.special J.1.prime = Cover.special _ J.1.prime from congr($(X.orders.legs.1) _ ⊓ $(X.orders.legs.2) _)]
  by_cases f : IsFinite (pr p).det
  · exact (near _ (X.good J J.2) p q f).trans (mul_le_mul_of_nonneg_right (le_abs_self k) this)
  erw [le_antisymm ((blend_le (R.le s).1 w p).trans (not_lt.1 (mt (R.finite s (Cover.sharp_of_leg (c := (pr · |>.det)) q)) f))) (blend_nonneg (R.le s).1 w p),
    order_zero lies R.smooth.1.continuous (by have := (flow Γ).continuous_pos; fun_prop) (fun _ => R.narrow) fun t g => (f (Graph.isFinite_of_graph (pr p).det_fixed g)).elim,
    sub_self, abs_zero]
  positivity

variable (N φ K) in
structure NestedBandPair.Suits (ρ : ℝ → ℝ) : Prop extends K.IsTrue N φ pr ρ where
  good : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal
  le (s) : R.V s ≤ K.V s ⊔ 0
  one {t} : R.ψ t ≠ 0 → ρ t = 1

namespace NestedBandPair.Suits
variable {R} (h : R.Suits N φ K ρ)
include h

theorem factors : ∀ x ∈ K.forms, IsFactor (n := n) N X.base S x.1 :=
  List.forall_mem_map.2 fun x i => X.isFactor (h.each x i).1.snd (h.each x i).1.det (Nat.le_of_succ_le h.rank) h.good

theorem test_mem {D ψ s} (k : HasProfile X.base J D fun y => R.ψ (s - (flow Γ).pos y) * ψ y) (w : Window (1 / 16) s fun y => R.ψ (s - (flow Γ).pos y) * ψ y)
    (cont : Continuous ψ) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (le : D ≤ R.V s) :
    (K.test d s D, fun y => ψ y * R.window (K.forms.length * ((frank n - 1) / 2)) ((flow Γ).pos y - s)) ∈ integrals (n := n) N d φ X.base K.forms K.lines := by
  have := X.countable.2; have := (flow Γ).continuous_pos
  have deg := X.hasDegrees h.family.dets
  have eq : X.base.special J.1.prime = special pr J.1.prime := congr($(X.orders.legs.1) _ ⊓ $(X.orders.legs.2) _)
  obtain ⟨c, pc, below⟩ := deg.below k w.1 pos
  have meet : Near.Meet (X.base.fibre J) D c pr {J.1.prime} := ⟨h.family, X.base.fibre_div J, div, pos, pc, fun p => by
    rw [Finset.sum_singleton, ← eq]; exact le_of_abs_le (below p)⟩
  refine ⟨⟨cont.mul ((R.continuous_window _).comp (by fun_prop)), R.compact_window ..⟩, ?_⟩
  filter_upwards [res_eq (n := n) (d := d) h.tame deg (h.factors X) (J := J) (X.good J J.2) (h.cutoff.cutoffAt (n := n) s) k w div pos,
    h.test_eq (d := d) meet (le.trans (h.le s)) (by simpa using h.good _ (X.good J J.2)), (h.lifts (d := d) (h.good _ (X.good J J.2)) s).1.bound,
    eventually_theories_of_rich (X.base.same_degree J), eventually_theories_of_rich (Space.eventually_div (X.base.fibre_div J))] with T res value ⟨_, bound⟩ deg j H a χ V g all test thick dens
  have e : T.Eff (X.base.fibre J) := ⟨j, X.base.fibre_nonneg J⟩
  obtain ⟨_, t⟩ := thick_top.exists_op test (points K.lines)
  rw [show fibreOf T X.base.fast χ V = Near.hilbertOf H χ (T.cone (X.base.fibre J) V) from funext fun g =>
    (deg thick_top test trivial).symm.trans (congrArg χ (T.cone_twist e (all.ge g.2) V)),
    value all test (liesOn_cone e V) ⟨by simpa using (bound (t.mono (by simp))).1, fun i _ => by rw [Finset.mem_singleton.1 i]⟩, ← eq]
  refine (res (t.mono (by simp)) thick dens).trans (congrArg _ (funext fun y => ?_))
  change R.ψ (s - (flow Γ).pos y) * ψ y * (cutoffAt n ρ s ((flow Γ).pos y) ^ _ * _) = _
  rw [NestedBandPair.window, neg_sub]
  obtain z | z := eq_or_ne (R.ψ (s - (flow Γ).pos y)) 0
  · simp [z]
  · rw [cutoffAt, h.one z, mul_assoc (K.forms.length : ℝ), exp_nat_mul]; ring

include J

theorem plain_mem (s) : (R.plain (K.test d) s, fun y => (fdeg n : ℝ)⁻¹ * R.window (K.forms.length * ((frank n - 1) / 2) + 1) ((flow Γ).pos y - s)) ∈
    integrals (n := n) N d φ X.base K.forms K.lines := by
  have small (y : flow Γ) (_ : |s - (flow Γ).pos y| ≤ 1 / 5) : |(0 : flow Γ → ℝ) y| ≤ exp ((flow Γ).pos y) / fdeg n := abs_zero.trans_le (by positivity)
  have e : (2 : ℝ) • R.profile 0 s = fun y => R.ψ (s - (flow Γ).pos y) * (exp ((flow Γ).pos y) / fdeg n) := funext fun y => by
    change 2 * (R.ψ _ * ((0 + exp ((flow Γ).pos y) / fdeg n) / 2)) = _; ring
  have k := (R.hasProfile X J (u := 0) continuous_zero (zero_mem _) (fun _ _ => map_zero _) small).smul zero_le_two
  erw [blend_zero (R.le s).1 (R.le s).2, smul_inv_smul₀ two_ne_zero, e] at k
  refine integrals_congr (Submodule.smul_mem _ (exp (-s)) (h.test_mem (d := d) X J k
    (e ▸ (R.window_profile continuous_zero small).mul continuous_const fun _ => zero_le_two) (by have := (flow Γ).continuous_pos; fun_prop) (R.div s).1 (R.le s).1 le_rfl)) fun y => ?_
  change _ * R.window _ _ = exp (-s) * (_ * R.window _ _)
  simp only [NestedBandPair.window, add_mul, one_mul, sub_eq_add_neg, exp_add]; ring

theorem signed_mem {x : (flow Γ → ℝ) × (ℤ → P → ℝ)} (early : Cover.Early (-1) x.1)
    (unit : ∀ j : ℤ, x.2 j ∈ units P ∧ ∀ p, IsFinite (pr p).det → X.order p ((flow Γ).shift ((flow Γ).real j) x.1) = x.2 j p) (y) {ε : ℝ} (pos : 0 < ε)
    (small : ∀ z, ε * |x.1 z| ≤ exp (-1) / fdeg n) (j : ℕ) : (R.signed y x.2 (K.test d) ε j,
    (flow Γ).shift ((flow Γ).real j) fun z => x.1 z * R.window (K.forms.length * ((frank n - 1) / 2)) ((flow Γ).pos z - y)) ∈ integrals (n := n) N d φ X.base K.forms K.lines := by
  have : (0 : ℝ) < fdeg n := mod_cast Module.finrank_pos
  let θ := exp (y + j) • ε • (flow Γ).shift ((flow Γ).real j) x.1
  have cont : Continuous θ := ((early.shift j).1.const_smul ε).const_smul _
  replace small (z) (near : |y + j - (flow Γ).pos z| ≤ 1 / 5) : |θ z| ≤ exp ((flow Γ).pos z) / fdeg n := by
    change |_ * (_ * x.1 _)| ≤ _
    grw [abs_mul, abs_mul, abs_exp, abs_of_pos pos, small, ← show y + j + -1 ≤ (flow Γ).pos z by linarith [abs_le.1 near], exp_add _ (-1)]
    exact le_of_eq (by field_simp)
  obtain ⟨v, l⟩ := R.le (y + j)
  have k := h.test_mem (d := d) X J (R.hasProfile X J (u := exp (y + j) • ε • x.2 j) cont (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (early.shift j).2))
    (fun p f => by erw [map_smul, map_smul, (unit j).2 p f]; rfl) small) (R.window_profile cont small) ((cont.add (((flow Γ).continuous_pos.rexp).div_const _)).div_const _)
    (blend_div (R.div _).1 (R.div _).2 (Submodule.smul_mem _ _ (Submodule.smul_mem _ ε (unit j).1)) v l) (blend_nonneg v (v.trans l)) (blend_le v (v.trans l))
  refine integrals_congr (Submodule.smul_mem _ ε⁻¹ (sub_mem (Submodule.smul_mem _ (2 * exp (-(y + j))) k) (h.plain_mem X J (y + j)))) fun (z : flow Γ) => ?_
  change x.1 _ * R.window _ ((flow Γ).pos (z * _) - y) = ε⁻¹ * (2 * exp _ * ((exp _ * (ε * x.1 _) + exp ((flow Γ).pos z) / fdeg n) / 2 * R.window _ _) - _ * R.window _ _)
  rw [show (flow Γ).pos (z * ((flow Γ).real j)⁻¹) - y = (flow Γ).pos z - (y + j) by simp; ring, NestedBandPair.window, NestedBandPair.window, add_one_mul, exp_add (_ * _), exp_sub, exp_neg]
  field_simp; ring

end NestedBandPair.Suits
end FormsAsCovers.Summit.Fibres
