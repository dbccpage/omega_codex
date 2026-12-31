import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.KernelLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.RootOfUnityMultipliers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.RationalLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open MulAut (conj)
open scoped MvPowerSeries.WithPiTopology Classical
theorem exists_eq_conj_mul_of_mem_sup {Q : Type} [Group Q] {U : Subgroup Q} {D : Subgroup (MulAut Q)} (h : ∀ k ∈ D, ∀ y ∈ U, k y ∈ U) {k} (m : k ∈ D ⊔ U.map conj) : ∃ k₁ ∈ D, ∃ v ∈ U, k = conj v * k₁ := by
  rw [Subgroup.sup_eq_closure] at m
  induction m using Subgroup.closure_induction with
  | mem k o => exact o.elim (fun o => ⟨k, o, 1, one_mem _, by simp⟩) fun ⟨v, a, b⟩ => ⟨1, one_mem _, v, a, b.symm⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
  | mul _ _ _ _ a b =>
    obtain ⟨k, a, v, a', rfl⟩ := a
    obtain ⟨l, b, w, b', rfl⟩ := b
    exact ⟨k * l, mul_mem a b, v * k w, mul_mem a' (h k a w b'), MulEquiv.ext fun y => by simp [mul_assoc]⟩
  | inv _ _ a =>
    obtain ⟨k, a, v, a', rfl⟩ := a
    exact ⟨k⁻¹, inv_mem a, k⁻¹ v⁻¹, h _ (inv_mem a) _ (inv_mem a'), inv_eq_of_mul_eq_one_right (MulEquiv.ext fun y => by simp [mul_assoc])⟩
theorem On_of_conj {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {ψ : V →* ℂ_[p]} {κ κ₁ : V →* V} {v : V} (e : ∀ y, κ y = v * κ₁ y * v⁻¹) (c : Continuous κ₁) (k : ∀ y, ψ (κ₁ y) = ψ y) {A} (o : IsActionOnCohomology ψ κ A) :
    IsActionOnCohomology ψ κ₁ (ψ v⁻¹ • A) := fun b => by
  obtain ⟨b', b1, b2⟩ := o b
  refine ⟨⟨_, cocycle_comp_mem c k b.2⟩, rfl, ?_⟩
  rw [LinearMap.smul_apply, b2, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  refine Submodule.mem_span_singleton.2 ⟨b.1 v⁻¹, funext fun y => ?_⟩
  have l := (continuous_and_cocycle_of_mem_Zc₂ b.2).2
  have i : ψ v⁻¹ * ψ v = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have j := l v⁻¹ v
  rw [inv_mul_cancel, twistedCocycle_one l] at j
  show b.1 v⁻¹ * (ψ y - 1) = ψ v⁻¹ * b'.1 y - b.1 (κ₁ y)
  rw [b1, Function.comp_apply, e, l, l, map_mul, k]
  linear_combination j - (b.1 (κ₁ y) + ψ y * b.1 v⁻¹) * i
theorem genericPointWeights_of_parts (gn : GNl) (gl : GLg) (gs : GSg) (li : GLi) (gw : GWn) (tr : GTr) (ul : OneRootOnLine) : GOl := by
  intro p _ Y S s e φ U D x x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 G g1 g2 g3 g4 d sd wn
  replace ul := ul p Y S s e φ U D x x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have ag := (((cg_holds p Y).2.2 G g1).2.1 fun k m => Subgroup.subset_closure (g2 k m)).1
  have H : AdK p G := ag _ (ad_k nodalCurveReduction_holds₇)
  have lG : ∀ k ∈ G, leG p k := ag _ (leafAction_condition_of_nodalCurveReduction nodalCurveReduction_holds₇)
  have hQ := C.proP_surfaceGroup Y
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p _ _ _ _ (In Y) Y.odd hQ Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩) U h3.1
  have kU : ∀ k ∈ G, ∀ y, k y ∈ U ↔ y ∈ U := fun k m y => ⟨fun o => by simpa using h3.2 _ (g2 _ (inv_mem m)).1 _ o, h3.2 k (g2 k m).1 y⟩
  have le : D ⊔ U.map conj ≤ G := sup_le g4 ((Subgroup.map_le_range _ _).trans g1.1)
  choose κ c1 c2 using fun (k : G) => show ∃ κ : U →* U, Continuous κ ∧ ∀ y, (κ y : Y.Q) = k.1 y from
    ⟨(k.1.toMonoidHom.comp U.subtype).codRestrict U fun y => (kU k k.2 y).2 y.2, ((g2 k k.2).1.comp continuous_subtype_val).subtype_mk _, fun _ => rfl⟩
  have xD : ∀ k ∈ D, ∀ y, x' (k y) = x' y := fun k m y => by rw [h8]; exact congrArg (algebraMap _ _) (congrFun (h12 k m) y)
  have de := fun k => exists_eq_conj_mul_of_mem_sup (k := k) fun k m y => (kU k (g4 m) y).2
  have xk : ∀ k ∈ D ⊔ U.map conj, ∀ y, x' (k y) = x' y := fun k m y => by
    by_cases o : y ∈ U
    · obtain ⟨l, a, v, b, rfl⟩ := de k m
      have w := (kU l (g4 a) y).2 o
      have := h9.2.2 _ (mul_mem (mul_mem b w) (inv_mem b)) _ b
      rw [inv_mul_cancel_right, h9.2.2 _ b _ w, xD l a, add_comm] at this
      exact (add_right_cancel this).symm
    · rw [h9.2.1 _ o, h9.2.1 _ (mt (kU k (le m) y).1 o)]
  have dx : lw d x' = 0 := Finset.sum_eq_zero fun k m => smul_eq_zero_of_right _ (funext fun y => by
    simp only [lg, xk _ (pow_mem (sd k m) _), sub_self, mul_zero]
    exact tendsto_const_nhds.limUnder_eq)
  have e0 : e ≠ 0 := fun o => by simp [o] at h2
  have tx : lw (.single s e⁻¹) x' = -x' := by
    rw [lw, Finsupp.sum_single_index (by exact zero_smul _ _), h11, smul_smul, mul_neg, inv_mul_cancel₀ e0, neg_one_smul]
  choose t ht using fun a : d.support => show ∃ t : U, ∀ (ψ' : U →* ℂ_[p]) A, Continuous ψ' → (∀ y : U, x' y = 0 → ψ' y = 1) → IsActionOnCohomology ψ' (κ ⟨a, le (sd a a.2)⟩) A → ψ' = 1 ∨ IsNilpotent (A - ψ' t • 1) by
    obtain ⟨l, m, v, b, o⟩ := de a (sd a a.2)
    obtain ⟨t, ht⟩ := ul l m
    refine ⟨⟨v, b⟩ * t, fun ψ A c n w => (ht (κ ⟨l, g4 m⟩) ψ _ (c2 _) c n (On_of_conj (v := ⟨v, b⟩) (fun y => Subtype.ext (by simp [c2, o])) (c1 _) (fun y => character_eq_of_hom_eq h9 n ((congrArg x' (c2 _ y)).trans (xD l m y))) w)).imp_right fun i => ?_⟩
    have := i.smul (ψ ⟨v, b⟩)
    rwa [smul_sub, smul_smul, smul_smul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, one_smul] at this
  choose F hF using fun y : U => show ∃ α, IsSurfaceFoxVector z χ y α from ((t_conj_range_of_uv foxVectorStatement_holds Y.odd hQ u).1 ⟨y, trivial⟩).imp fun α o R _ _ _ _ ev c d m => o.1 R ev c (fun y => d y.1) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp continuous_subtype_val, fun a b => (continuous_and_cocycle_of_mem_Zc₂ m).2 a.1 b.1⟩)
  obtain ⟨J, hJ⟩ : ∃ J : d.support → Matrix _ _ (SurfacePowerSeriesRing p h), ∀ (a : d.support) i, IsSurfaceFoxVector z χ (κ ⟨a, le (sd a a.2)⟩ (z i)) (J a i) := ⟨fun a => .of fun i => F _, fun a i => hF _⟩
  obtain ⟨π, cπ, li⟩ := li p Y.Q U h z χ x x' Y.odd hQ u h8 h9 h10
  obtain ⟨η, ce, n1, rk⟩ := exists_point_bordered_system_lifts (fun a : d.support × Fin (2 * h) => d a.1.1 * ((-1) ^ a.2.1 / (a.2.1 + 1) : ℂ_[p])) (fun a => ((χ (t a.1)⁻¹ • J a.1 - 1) ^ (a.2.1 + 1)).map π) (fun e => π (MvPowerSeries.X e)) (π ∘ leD p h)
  obtain ⟨ψ, ε, ch, l, n2, cε, q0, q⟩ := li η ce
  obtain ⟨m, gw⟩ := gw p Y.Q U _ d x' wn
  refine ⟨ψ, ch, n2 n1, l, fun c mc o => ?_⟩
  obtain ⟨b, mb, f, b1, b2⟩ := exists_kernel_lift (ev := ε.comp π) Y.odd hQ u (cε.comp cπ) (le_c0 (Ψ := (ε.comp π).toMonoidHom.comp χ) q) (n2 n1)
    (fun v e => ∑ a : d.support × Fin (2 * h), (d a.1.1 * ((-1) ^ a.2.1 / (a.2.1 + 1) : ℂ_[p])) • (((χ (t a.1)⁻¹ • J a.1 - 1) ^ (a.2.1 + 1)).map (ε.comp π) *ᵥ v) e)
    (curve_bounded_matrix_mod_boundaries gn gl gs Y.odd hQ u (exists_characteristic_le_of_isProPSurfaceGroup hQ Y.sf) (cε.comp cπ) q ch h9 h10 l (n2 n1) H lG kU (fun k w => (Finset.mem_union.1 w).elim (fun w => Finset.mem_singleton.1 (Finsupp.support_single_subset w) ▸ g3) fun w => le (sd k w)) tx dx
      (gw ψ ch l _ q) _ t J (fun _ => c1 _) (fun _ => c2 _) (fun a y => (congrArg x' (c2 _ y)).trans (xk _ (sd a a.2) y)) ht hJ) (by simpa only [Matrix.map_map, RingHom.coe_comp, Function.comp_assoc, Function.comp_apply] using rk ε cε q0) mc o
  obtain ⟨b', m', f', r1, r2⟩ := tr p Y.Q U d x' ψ _ q b mb f b2
  exact ⟨b', m', f', funext fun y => (r1 y).trans (b1 y), r2⟩
theorem group_exists_of (g : GO') : ExistsGoodGeneratorPoint := by
  intro p _ Y S s e φ U D x x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨G, g1, g2, g3, g4, -⟩ := (((cg_holds p Y).2.2 _ h5.1).2.1 (sup_le (fun k m => Subgroup.subset_closure (h6 k m)) (by
    rintro _ ⟨q, rfl⟩
    refine cg_cl.2 ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun f a => funext fun y => ?_⟩
    have := a.2.2 (q * y * q⁻¹) trivial q trivial
    rw [inv_mul_cancel_right, a.2.2 q trivial y trivial, add_comm] at this
    exact (add_right_cancel this).symm))).2 s (cg_nz (· ∈ Subgroup.normalizer (D : Set (MulAut Y.Q))) h5.2.1 (inv_mem h5.2.1) fun σ o => sup_le (fun k m => Subgroup.mem_sup_left ((o k).1 m)) (by
      rintro _ ⟨q, rfl⟩
      exact Subgroup.mem_sup_right ⟨σ q, MulEquiv.ext fun y => by simp⟩)) h1
  exact g p Y S s e φ U D x x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 G g1 (fun k m => automorphism_condition_top_iff.2 (cg_cl.1 (g4 m).1)) g3 (le_sup_left.trans g2)
theorem go_of' (ul : OneRootOnLine) : GO' := go_join (weight_mem_or_coboundary ul) (genericPointWeights_of_parts genericNilpotence_holds genericLogarithm_holds genericSpecialisation_holds genericIndependence_holds genericWeightsOnRationalLine_holds genericTransferOnRationalLine_holds ul)
theorem go_of (ul : OneRootOnLine) : ExistsGoodGeneratorPoint := group_exists_of (go_of' ul)
end ProPGrothendieck.SO.F
