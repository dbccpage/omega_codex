import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.PointTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.ComplexTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.DirectImage

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Scales Fibres GenericFibreTheory.Rational
open Grand.Limit (Divisors IsConvex)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Robustness.ExactTestTheory (IsAlong)
open Lift.Worlds (limitTest Copy)
open FormsAsCovers.Bound.Flat (Values)

variable {P P₀ ι R : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀}
  [Ring R] [Algebra ℚ R] [BigLength R] {H h : (convex P).Convex} {b : Band P} {k : List (LinePolynomialData d b)} {x : Point b} {C : P → ℝ}

open Topology Tests.Filtration Robustness.Ranks Diagonal.LatticeTranslates in
theorem along_of_has {f : Line.Product ι X₀ X} {H₀} {L : Line.Levels f.lines H₀ H} {E : (X.self.all.axes H).Mod R} (has : L.Has E) : IsAlong E := fun h g _ pos => by
  let p := L.h
  obtain ⟨K, pK, le⟩ : ∃ K > (0 : ℝ), g.1 ≤ K • p.1 := let ⟨c, le⟩ := L.large g; ⟨c ⊔ 1, by simp, le.trans (smul_le_smul_of_nonneg_right le_sup_left L.nonneg)⟩
  have thick := (Line.thickOn_iff_loss L.ample L.nonneg).2.1 ((Line.thickOn_iff_loss L.ample L.nonneg).1.1 has.thick)
  have lim := thick.comp (by simpa using Filter.TendstoNhdsWithinIoi.const_mul pK (tendsto_id (x := 𝓝[>] 0)) : Tendsto (K * ·) (𝓝[>] 0) (𝓝[>] 0))
  simp only [loss_eq_sum]
  refine Finset.sum_const_zero (s := .range (d + 1)) (M := ℝ) |>.subst (motive := fun x => Tendsto _ (𝓝[>] 0) (𝓝 x)) (tendsto_finsetSum _ fun n _ => ?_)
  have ample := L.ample
  obtain ⟨k, x, y⟩ := (tendsto_natCast_atTop_atTop.eventually ((ample.eventually (n • h)).and (ample.eventually (K • p - g)))).exists
  refine squeeze_zero' (.of_forall fun _ => (isSize_lossAt ..).nonneg _) ?_ (by simpa only [mul_zero, add_zero] using (lim.const_mul (cost d k)).add (lim.const_mul (cost d (k + k))))
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨pt, small⟩
  have u : 1 ∈ X.self.all.sec ↑(t • g) := X.self.all.one (smul_nonneg pt.le pos)
  have v : 1 ∈ X.self.all.sec ↑(t • (K • p - g)) := X.self.all.one (smul_nonneg pt.le (sub_nonneg.2 le))
  refine (lossAt_factor (t := X.self.all.of (t • (K • p - g)) 1) (a' := n • h - t • (K • p - g)) (b' := n • h + (K * t) • p)
    (by rw [add_sub_cancel_left]; exact of_mem ..) (by rw [sub_sub_cancel]; exact of_mem ..)).trans ?_
  rw [← of_mul v u (g'' := (K * t) • p) (by module), ← of_mul u v (g'' := (K * t) • p) (by module), one_mul, show n • h + t • g = n • h - t • (K • p - g) + (K * t) • p by module]
  exact add_le_add (cost_lossAt_le_const_mul_loss ample.nef x ..) (cost_lossAt_le_const_mul_loss ample.nef ((x.sub ((y.smul pt.le).of_le y.nef small)).congr (by module) rfl) ..)

variable (H h) in
structure Alike : Prop where
  left : H.1 ∈ Deg h
  right : h.1 ∈ Deg H

namespace Alike
variable (e : Alike H h)

theorem isPull_id : IsPull (P := P) id := ⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩

abbrev deg : Deg H →ₗ[ℝ] Deg h := isPull_id.deg e.left

include e in
theorem mem_iff {u} : u ∈ Deg H ↔ u ∈ Deg h := ⟨fun m => (e.deg ⟨u, m⟩).2, fun m => (isPull_id.deg e.right ⟨u, m⟩).2⟩

theorem derive_eq (n θ F) : derive H n θ (F ∘ e.deg) = derive h n θ F ∘ e.deg := by
  let φ := AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ e.deg.toAddMonoidHom
  have one (x) : translate H x (F ∘ e.deg) = translate h (φ x) F ∘ e.deg := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]; rfl
    | single g c => ext; simp [Fibres.translate, φ]
  refine (one _).trans (congrArg (Fibres.translate h · F ∘ e.deg) ?_)
  change φ (MvPolynomial.aeval _ θ) = MvPolynomial.aeval _ θ
  rw [MvPolynomial.comp_aeval_apply]
  refine MvPolynomial.eval₂Hom_congr' rfl (fun u _ _ => (Polynomial.aeval_algHom_apply ..).symm.trans (congrArg (Polynomial.aeval · _) ?_)) rfl
  by_cases a : -u ∈ Deg H
  · rw [difference, difference, dite_eq_left a, dite_eq_left (e.mem_iff.1 a), map_sub, map_one]; simp [φ]; rfl
  simp only [difference, a, mt e.mem_iff.2 a, dite_false, map_sub, map_one]

theorem limit_eq (n θ F) : Layers.limit H n θ (F ∘ e.deg) = Layers.limit h n θ F ∘ e.deg := funext fun g => congrArg exists_linearLimit.choose (funext fun j => by
  first | exact congrFun (e.derive_eq n (θ j) (F <| · + e.deg g)) 0 | exact congrFun (e.derive_eq n (θ j) (F <| e.deg g + ·)) 0)

theorem test_eq (χ) : x.test k H (χ ∘ e.deg) = x.test k h χ := by
  have key (θ : LinePolynomialData d b → _) : (k.map fun i => Layers.limit H (Tests.Cox.const d 0) (θ i)).prod (χ ∘ e.deg) = (k.map fun i => Layers.limit h (Tests.Cox.const d 0) (θ i)).prod χ ∘ e.deg := by
    induction k with
    | nil => rfl
    | cons _ _ i => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, i, e.limit_eq]
  cases x <;> exact congrFun (key _) 0

variable (X) in
abbrev axes := (X.self.again.isProper (H := H) e.left).axes

theorem ample : IsAmple (X.self.all.rich h) ((e.axes X).deg (X.self.all.axes H).h) := by
  obtain ⟨t, (pos : 0 < t), -, (le : IsConvex (t • H.1 - h.1))⟩ := ((eventually_gt_atTop 0).and ((IsAmple.polar (A := X.self.all.rich H)).eventually ⟨_, e.right⟩)).exists
  exact ⟨t⁻¹, by positivity, (le.const_mul (inv_pos.2 pos).le).congr fun p => by change t⁻¹ * (t * H.1 p - h.1 p) = H.1 p - t⁻¹ * h.1 p; field_simp⟩

theorem ring_of {g : Deg H} {s} (m : s ∈ X.self.all.sec g) : (e.axes X).ring (X.self.all.of g s) = X.self.all.of (e.deg g) s :=
  ((X.self.again.map (H := H) e.left).alg_of m).trans <| congrArg _ <| funext fun n => by
    obtain ⟨t, rep⟩ := GaussianFoundations.Laurent.UltraPower.mk_surjective _ (s n)
    change GaussianFoundations.Laurent.UltraPower.map _ _ (s n) = _
    rw [← rep]; exact GaussianFoundations.Laurent.UltraPower.map_mk ..

def cx : (X.self.all.axes h).Mod R ⥤ (X.self.all.axes H).Mod R := Robustness.direct (e.axes X) e.ample

variable {E F G : (X.self.all.axes h).Mod R}

theorem homologyLength_changeOfRing (a) : (e.cx.obj E).obj.hl a = E.obj.hl (e.deg a) := Robustness.hl_directImage ..

theorem chi_eq : (e.cx.obj E).obj.chi = E.obj.chi ∘ e.deg := funext fun a => by simp only [Function.comp_apply, Large.chi, e.homologyLength_changeOfRing]

theorem size_eq (a) : size a (e.cx.obj E) = size (e.deg a) E := Robustness.size_direct ..

theorem isExt (t : IsExt E F G) : IsExt (e.cx.obj E) (e.cx.obj F) (e.cx.obj G) := t.map (Robustness.direct (e.axes X) e.ample)

theorem form_eq {g : Deg H} (pos : 0 ≤ g.1) : (e.axes X).ring ((X.self.all.cox H).form g).x = ((X.self.all.cox h).form (e.deg g)).x :=
  (congrArg _ (ite_eq_left pos)).trans ((e.ring_of (X.self.all.one pos)).trans (ite_eq_left pos).symm)

theorem kills {g : Deg H} (pos : 0 ≤ g.1) (z : Kills ((X.self.all.cox h).form (e.deg g)) (𝟙 E.obj)) : Kills ((X.self.all.cox H).form g) (𝟙 (e.cx.obj E).obj) :=
  Robustness.kills_direct _ _ (by rfl) (e.form_eq pos) z

theorem lies (m : C ⊔ 0 ∈ Deg H) (l : Scales.Lies C E) : Scales.Lies C (e.cx.obj E) :=
  (lies_iff_nil m).2 (Robustness.nil_direct _ _ (by rfl) (e.form_eq (g := ⟨_, m⟩) le_sup_right) ((lies_iff_nil (e.mem_iff.1 m)).1 l))

theorem along (a : IsAlong E) : IsAlong (e.cx.obj E) := fun p g c pos => (a (h := e.deg p) (g := e.deg g) c pos).congr' <| eventually_mem_nhdsWithin.mono fun δ (z : 0 < δ) => by
  simp only [loss_eq_sum]
  refine Finset.sum_congr rfl fun n _ => (hasSum_lossAt ..).unique ((hasSum_lossAt ..).congr_fun fun j => Eq.symm ?_)
  refine (Polytope.isoError_iso (Robustness.coh_direct (e.axes X) e.ample E j).some ..).trans (congrArg isoError ((GrMod.restrict_act _ _ _ _ ?_).trans
    (congrArg _ (e.ring_of (g := δ • g) (X.self.all.one (smul_nonneg z.le pos))))))
  rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..

theorem free_act {S : Type} [Ring S] [BigLength S] {f : Line.Product ι X₀ X} {H₀} (N : Line.SecMod S X₀ H₀) (p : f.lines.Fits H₀ H) (T) {a c y} (m : y ∈ X.self.all.deg H (c - a)) :
    (N.free p T).act a c y = Limits.image.ι _ ≫ N.act (p.mid a) (p.mid c) (f.low H y) ≫ Limits.factorThruImage _ := by
  rw [← N.lowered_act p m]; rfl

set_option maxHeartbeats 1000000 in
theorem exists_span {S : Type} [Ring S] [BigLength S] {f : Line.Product ι X₀ X} {H₀} (N : Line.SecMod S X₀ H₀) (p : f.lines.Fits H₀ h) (q : f.lines.Fits H₀ H) {T}
    {J : Spaces S ⥤ Spaces R} [J.Additive] {Z} (u : Z ⟶ (N.free p T).map J) (v : Z ⟶ coh 0 E) : ∃ (W : _) (u' : W ⟶ (N.free q T).map J) (v' : W ⟶ coh 0 (e.cx.obj E)),
      ∀ a, (IsIso (u.app (e.deg a)) → IsIso (u'.app a)) ∧ isoError (v'.app a) + Frame.irreg (e.cx.obj E) a ≤ isoError (v.app (e.deg a)) + Frame.irreg E (e.deg a) := by
  have act {a c y} (m : y ∈ X.self.all.deg H (c - a)) : (N.free p T).act (e.deg a) (e.deg c) ((e.axes X).ring y) = (N.free q T).act a c y := by
    have low : f.low h ((e.axes X).ring y) = f.low H y := by
      obtain ⟨s, i, rfl⟩ := Tests.Filtration.exists_of m
      simp only [e.ring_of i, Line.Product.low, RingHom.comp_apply, Tests.Filtration.value_of i, Tests.Filtration.value_of (g := e.deg (c - a)) i]
    rw [free_act N q T m, free_act N p T (a := e.deg a) (c := e.deg c) ((e.axes X).mem _ _ m), low]; rfl
  let r := GrMod.restrictF (C := Spaces R) (e.axes X).deg (e.axes X).ring (e.axes X).mem
  let same : r.obj ((N.free p T).map J) ⟶ (N.free q T).map J := GrMod.homMk (fun _ => 𝟙 _) fun a c y m =>
    (Category.comp_id _).trans ((GrMod.restrict_act _ _ (e.axes X).mem _ m).trans ((congrArg J.map (act m)).trans (Category.id_comp _).symm))
  obtain ⟨i⟩ := Robustness.coh_direct (e.axes X) e.ample E 0
  refine ⟨_, r.map u ≫ same, r.map v ≫ i.inv, fun a => ⟨fun k => IsIso.comp_isIso' k (IsIso.id _), add_le_add ((isoError_comp_le ..).trans_eq ?_) (by
    simp only [Frame.irreg, Tests.Mods.row, Language.Thick.len_coh, e.homologyLength_changeOfRing, le_rfl])⟩⟩
  rw [isoError_of_isIso (i.inv.app a), add_zero]; rfl

end Alike

section
variable {V : Values} {E F G : (X.self.all.axes H).Mod V.R}

variable (k x) in
def lastValue (V : Values) (E : (X.self.all.axes H).Mod V.R) : ℝ := limitTest (fun _ => x.value k) V E

theorem lies_copy {U J F} (c : Copy (V := V) (U := U) J 1 E F) (m : C ⊔ 0 ∈ Deg H) (l : Scales.Lies C E) : Scales.Lies C F := (lies_iff_nil m).2 (c.nil ((lies_iff_nil m).1 l))

variable (X H k x) in
structure Serves : Prop where
  works (V : Values) : x.Works V.R X.self.all H k
  core : x.core ⊔ 0 ∈ Deg H
  inner : x.inner k ⊔ 0 ∈ Deg H
  broad : ∃ K p, IsBroad (H := H) k X.self.all K p

namespace Serves
variable (s : Serves X H k x)
include s

theorem tendsto (l : Scales.Lies x.core E) : Tendsto (fun W : Lift.Worlds.LimitModel => x.value k (W.cx 1 E)) Lift.Worlds.valueSystemUltrafilter (𝓝 (lastValue k x V E)) :=
  let ⟨_, _, broad⟩ := s.broad
  Lift.Worlds.tendsto_valueSystemUltrafilter ((Lift.Worlds.eventually_copy E).mono fun _ c => (le_div_iff₀' (pow_pos (one_pos.trans_le broad.one_le) _)).2
    (((s.works _).le broad (lies_copy c s.core l)).trans_eq (congrArg _ (c.size _))))

theorem add (t : IsExt E F G) (p : Scales.Lies x.core E) (q : Scales.Lies x.core F) (r : Scales.Lies x.core G) : lastValue k x V F = lastValue k x V E + lastValue k x V G :=
  tendsto_nhds_unique_of_eventuallyEq (s.tendsto q) ((s.tendsto p).add (s.tendsto r)) <| by
    filter_upwards [Lift.Worlds.eventually_ext t, Lift.Worlds.eventually_copy E, Lift.Worlds.eventually_copy F, Lift.Worlds.eventually_copy G] with W t a b c
    exact (s.works _).add t (lies_copy a s.core p) (lies_copy b s.core q) (lies_copy c s.core r)

theorem le {K p} (broad : IsBroad k X.self.all K p) (l : Scales.Lies x.core E) : K ^ k.length * |lastValue k x V E| ≤ localNorm k * size p E :=
  le_of_tendsto ((s.tendsto l).abs.const_mul _) ((Lift.Worlds.eventually_copy E).mono fun _ c => by simpa [c.size] using (s.works _).le broad (lies_copy c s.core l))

theorem eq_test (a : IsAlong E) (core : Scales.Lies x.core E) (inner : Scales.Lies (x.inner k) E) : lastValue k x V E = x.test k H E.obj.chi := Lift.Worlds.limitTest_eq fun _ _ F c => by
  obtain ⟨i⟩ := Lift.ripe_iso_of_isThickOnMajorant (thick_on_majorant_of_along (E := F) fun p g u v => (a u v).congr fun δ => by simp [loss_eq_sum, c.lossAt])
  exact ((s.works _).inner (lies_copy c s.core core) (lies_copy c s.inner inner)).trans (congrArg _ (funext fun a => Eq.trans (by
    simp only [Large.chi, show (Lift.partAlongDirection F).obj.hl a = F.obj.hl a from funext fun _ => Large.cohomologyLength_congr₂ ((ObjectProperty.ι _).mapIso i) ..]) ((c.chi a).trans (one_mul _))))

theorem limit_tilt (l : Scales.Lies x.core E) (t K μ : ℝ) (p) :
    limitTest (fun _ F => t * (K * x.value k F) - μ * Lift.lean p F) V E = t * (K * lastValue k x V E) - μ * Lift.lean p E :=
  ((((s.tendsto l).const_mul K).const_mul t).sub (tendsto_nhds_of_eventually_eq ((Lift.Worlds.eventually_copy E).mono fun _ c => by
    simp [Lift.lean, Lift.charge, c.chi]))).limUnder_eq

end Serves
end

end FormsAsCovers.Summit.Far.Short
