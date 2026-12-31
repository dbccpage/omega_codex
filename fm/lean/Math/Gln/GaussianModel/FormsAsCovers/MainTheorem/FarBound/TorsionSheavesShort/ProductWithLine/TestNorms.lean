import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.NormComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.PolynomialTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageCommutes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LinePushforward

section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

theorem IsSoft.thick_on_majorant [NeZero d] {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {p : Deg H} {E : (Y.all.axes H).Mod R} (thick : IsSoft p E) (ample : IsAmple (Y.all.rich H) p)
    (large : ∀ g : Deg H, ∃ K > (0 : ℝ), g.1 ≤ K • p.1) : Scales.IsThickOnMajorant E := Summit.Far.Scales.thick_on_majorant_of_along fun h g _ pos => by
  obtain ⟨K, pK, le⟩ := large g
  have lim := Tendsto.comp thick (by simpa using Filter.TendstoNhdsWithinIoi.const_mul pK (tendsto_id (x := 𝓝[>] 0)) : Tendsto (K * ·) (𝓝[>] 0) (𝓝[>] 0))
  simp only [loss_eq_sum]
  refine Finset.sum_const_zero (s := .range (d + 1)) (M := ℝ) |>.subst (motive := fun x => Tendsto _ (𝓝[>] 0) (𝓝 x)) (tendsto_finsetSum _ fun n _ => ?_)
  obtain ⟨k, x, y⟩ := (tendsto_natCast_atTop_atTop.eventually ((ample.eventually (n • h)).and (ample.eventually (K • p - g)))).exists
  refine squeeze_zero' (.of_forall fun _ => (isSize_lossAt ..).nonneg _) ?_ (by simpa only [mul_zero, add_zero] using (lim.const_mul (cost d k)).add (lim.const_mul (cost d (k + k))))
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨pt, small⟩
  have u : 1 ∈ Y.all.sec ↑(t • g) := Y.all.one (smul_nonneg pt.le pos)
  have v : 1 ∈ Y.all.sec ↑(t • (K • p - g)) := Y.all.one (smul_nonneg pt.le (sub_nonneg.2 le))
  refine (lossAt_factor (t := Y.all.of (t • (K • p - g)) 1) (a' := n • h - t • (K • p - g)) (b' := n • h + (K * t) • p)
    (by rw [add_sub_cancel_left]; exact of_mem ..) (by rw [sub_sub_cancel]; exact of_mem ..)).trans ?_
  rw [← of_mul v u (g'' := (K * t) • p) (by module), ← of_mul u v (g'' := (K * t) • p) (by module), one_mul, show n • h + t • g = n • h - t • (K • p - g) + (K * t) • p by module]
  exact add_le_add (cost_lossAt_le_const_mul_loss ample.nef x ..) (cost_lossAt_le_const_mul_loss ample.nef ((x.sub ((y.smul pt.le).of_le y.nef small)).congr (by module) rfl) ..)

end FormsAsCovers.Summit.Far.Spare
end

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Link
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Fibres Grand.GradedComplexes Generic NumberField
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso isoClass_out outIso)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Shear (tw)
open Period.Local (euler euler_ob_eq_chi)
open MvPolynomial (supported rename)
open Infinity.True.Finite (isClosed_thick)
variable {P P' R : Type} [Divisors P] [Divisors P'] {d d' : ℕ} [NeZero d] [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {Y' : X'.Over} {ρ : P' → P}
  {H : (convex P).Convex} {H' : (convex P').Convex} [Ring R] [Algebra ℚ R] [BigLength R] {z g : Deg H} {Z W V : P → ℝ} {ξ : Tests.Poly P}

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {υ : P → ℝ}

theorem eventually_point (unit : υ ∈ Grand.Limit.units P) : ∀ᶠ T in (whole P).rich, ∀ ⦃a t⦄, T.IsTest (fun _ => True) a t →
    ∀ (M) (c : ℝ), t (T.twist (c • (υ ⊔ 0)) M) = t M + c * T.op (.X (υ ⊔ 0)) t M := by
  have du := Tests.Space.mem_div (Y := whole P) (IsConvex.of_unit unit)
  have dU := Tests.Space.sup_div du (zero_mem _)
  have null : (whole P).cls (υ ⊔ 0) (υ ⊔ 0) = 0 := (Tests.Space.cls_congr (u := υ ⊔ 0) (v := υ) (fun p (l : 0 < max (υ p) 0) => show max (υ p) 0 = _ by grind) dU du).trans
    (Tests.Space.cls_flat ⟨⟨υ, IsConvex.of_unit unit, fun _ _ => rfl⟩, -υ, IsConvex.of_unit (neg_mem unit), fun _ _ => rfl⟩ du)
  filter_upwards [Tests.Space.eventually_null (Tests.Space.cls_eq_zero.1 null) dU, Tests.Space.eventually_div dU] with T null div a t test M
  have eff : T.Eff (υ ⊔ 0) := ⟨div, le_sup_right⟩
  exact twist_eq_add Tests.Sheaves.thick_top test trivial div (Tests.Sheaves.thick_top.mem_null.2 fun c χ k M m => by
    rw [sq]; exact Tests.Sheaves.thick_top.op_X_mul eff k m fun _ _ k => null (k.mono fun _ _ => trivial) (Tests.Sheaves.liesOn_cone eff M))

variable (d) in
theorem eventually_spare (unit : υ ∈ Grand.Limit.units P) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} (E : Y.Cx H) {c : ℝ} {v : Deg H}, v.1 = c • (υ ⊔ 0) → ∀ V k,
    Far.Prime.exact d V k [] H (E.obj.chi <| · + v) - Far.Prime.exact d V k [] H E.obj.chi = c * Far.Prime.exact d V k [υ] H E.obj.chi := by
  filter_upwards [polars_values (eventually_theories_of_rich (d := d) (eventually_point unit))] with H rich X Y E c v eq V k
  have div : (theoryOf H Y.Cᵐᵒᵖ Y).Div = Deg H := Submodule.ext fun _ => (Y.all.cox H).mem_div.trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨_, m⟩, rfl⟩⟩
  have zero (E : Y.Cx H) : E.obj.chi v = E.obj.chi 0 + c * Fibres.derive H (Tests.Cox.const d 0) (.X (υ ⊔ 0)) E.obj.chi 0 := by
    have chi : E.obj.chi = fun g : Deg H => euler ((theoryOf H Y.Cᵐᵒᵖ Y).twist g (ob E)) := funext fun g => by erw [twist_object, euler_ob_eq_chi, chi_twist, zero_add]; rfl
    rw [chi]; erw [derive_eq div]
    simpa only [eq, ZeroMemClass.coe_zero, Tests.Sheaves.twist_zero] using rich Y Y.Cᵐᵒᵖ (isTest_euler H Y.Cᵐᵒᵖ Y _) (ob E) c
  have move (a : Deg H) (χ : Deg H → ℝ) : Fibres.translate H (.single a 1) χ = (χ <| · + a) := by ext; simp [Fibres.translate, add_comm]
  have all : (E.obj.chi <| · + v) = E.obj.chi + c • Fibres.derive H (Tests.Cox.const d 0) (.X (υ ⊔ 0)) E.obj.chi := funext fun a => by
    have := zero ((tw _ _ a).obj E)
    rw [show ((tw _ _ a).obj E).obj.chi = Fibres.translate H (.single a 1) E.obj.chi by ext; simp [move, RamanujanBound.Axes.Large.chi],
      ← Module.End.mul_apply, ← Layers.derive_mem _ _ ⟨_, rfl⟩, Module.End.mul_apply] at this
    simpa only [move, zero_add, add_comm v] using! this
  have steady (x χ) : Fibres.translate H x (Fibres.lifts V d H k χ) = Fibres.lifts V d H k (Fibres.translate H x χ) :=
    congr($((list_prod_mem (List.forall_mem_map.2 fun _ _ => Layers.lifted_mem _) : Fibres.lifts V d H k ∈ Layers.steady H) _ ⟨x, rfl⟩) χ)
  rw [all, map_add, map_smul, add_sub_cancel_left]
  simp only [Far.Prime.exact, Fibres.points, List.map_nil, List.map_cons, List.prod_nil, List.prod_singleton, map_one]
  exact congr(c * $((steady _ _).symm) 0)

end FormsAsCovers.Summit.Robustness.Link
