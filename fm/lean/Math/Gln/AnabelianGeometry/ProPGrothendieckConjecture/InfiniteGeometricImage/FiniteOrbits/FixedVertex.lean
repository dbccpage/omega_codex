import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.TreePrimitive
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GluingToPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part04

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.M
theorem fixes_vertex_of_orthogonal_edges : OrthogonalToEdgesFixesVertex := by
  intro p _ Y k G _ hG _ x hx
  by_contra H
  replace H : ∀ v f, f * x * f⁻¹ ∉ G.D v := fun v f a => H ⟨v, f, a⟩
  have x1 : x ≠ 1 := fun e => H 0 1 (by simp [e])
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup Y.Q, ∀ v f, ∀ n ∈ N.toSubgroup, f * x * f⁻¹ * n ∉ G.D v := by
    have cK : IsCompact (Set.range fun f : Y.Q => f * x * f⁻¹) := isCompact_range (by fun_prop)
    choose V hV hV' using fun v => compact_open_separated_mul_right cK (hG.1.1 v).1.isOpen_compl (by rintro _ ⟨f, rfl⟩; exact H v f)
    obtain ⟨W, hW, o, m⟩ := mem_nhds_iff.1 (Filter.iInter_mem.2 hV)
    obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
    exact ⟨N, fun v f y a => hV' v (Set.mul_mem_mul ⟨f, rfl⟩ (Set.mem_iInter.1 (hW (n a)) v))⟩
  have nN : N.toSubgroup.Normal := N.isNormal'
  have pg : IsPGroup p (Y.Q ⧸ N.toSubgroup) := by
    obtain ⟨e, he⟩ := Y.pro N.toOpenSubgroup
    exact IsPGroup.of_card (n := e) he
  obtain ⟨W, χ, NW, xW, aχ, χN, χx, χz⟩ := exists_character_span_over_normal N.toSubgroup pg fun h => hN 0 1 x⁻¹ (inv_mem h) (by simp)
  have o : IsOpen (W : Set Y.Q) := Subgroup.isOpen_mono NW N.isOpen
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  have ho := u_ho hI o xW
  let m : Y.Q → ZMod p := fun u => PadicInt.toZMod (I W x u)
  have am : ∀ u ∈ W, ∀ v ∈ W, m (u * v) = m u + m v := fun u a v b => by simp only [m, ho.2.2 u a v b, map_add]
  have m1 : m 1 = 0 := by simpa using am 1 W.one_mem 1 W.one_mem
  have lm : ∀ᶠ u in 𝓝 (1 : Y.Q), u ∈ W ∧ m u = 0 := (eventually_of_mem (o.mem_nhds W.one_mem) fun _ a => a).and
    ((continuous_padicInt_toZMod₄.comp ho.1).continuousAt.preimage_mem_nhds ((isOpen_discrete {(0 : ZMod p)}).mem_nhds m1))
  have lχ : ∀ᶠ u in 𝓝 (1 : Y.Q), u ∈ W ∧ χ u = 0 := eventually_of_mem N.toOpenSubgroup.mem_nhds_one fun u a => ⟨NW a, χN u a⟩
  have me : ∀ e g, ∀ u ∈ W, g⁻¹ * u * g ∈ Cyc (G.c e) → m u = 0 := fun e g u a h => by
    obtain ⟨α, α1, α2, og⟩ := hx e
    have := kf_z hI o og x1 (UniformWeights₂.self_mem_cyc₃ x) α2 α1 (t := 1) (t' := g) (y := x) (y' := u) ⟨by simpa using UniformWeights₂.self_mem_cyc₃ x, xW⟩ ⟨by simpa [mul_assoc] using conj_mem_cyclicClosure_conj h g, a⟩
    simp only [m, (hI W o).2.1 x u, this, neg_zero, map_zero]
  have χv : ∀ v g, ∀ u ∈ W, g⁻¹ * u * g ∈ G.D v → χ u = 0 := fun v g u a h => by_contra fun c => by
    obtain ⟨z, hz⟩ := χz u a c
    refine hN v g⁻¹ (g⁻¹ * ((u ^ z)⁻¹ * x)⁻¹ * g) (by simpa using nN.conj_mem _ (inv_mem hz) g⁻¹) ?_
    rw [show g⁻¹ * x * g⁻¹⁻¹ * (g⁻¹ * ((u ^ z)⁻¹ * x)⁻¹ * g) = g⁻¹ * u ^ z * g⁻¹⁻¹ by group, ← conj_zpow]
    simpa using zpow_mem h z
  choose F F1 F2 using fun v => exists_locallyConstant_left_additive_right_invariant W (G.D v) χ aχ lχ (χv v)
  choose μ μ1 μ2 using fun e => exists_locallyConstant_left_additive_right_invariant W (Cyc (G.c e)) m am lm (me e)
  obtain ⟨κ, hκ⟩ := exists_primitive_mul_forms_on_tree G hG W χ m am F F1 F2 μ μ1 μ2
  obtain ⟨h, xs, L, s, B⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨e, he⟩ := pairing_dual_to_system_form hI o s
  have z := pairing_eq_zero_of_primitive (U := W) (fun u => m u) (fun u => χ u) (fun u => κ u) (fun u v => am _ u.2 _ v.2) (fun u v => hκ _ u.2 _ v.2) _ _ s.2.1
  let l : Y.Q → ℤ_[p] := fun y => ∑ j, ((χ (xs j)).val : ℤ_[p]) * L j y
  have hl : SecondMomentDistributions.IsHom p W l := ⟨(continuous_finsetSum _ fun j _ => continuous_const.mul (B.1 j).1.1).continuousOn, fun a u b v => by simp only [l, (B.1 _).1.2.2 a u b v, mul_add, Finset.sum_add_distrib]⟩
  have cχ : Continuous fun y : W => χ y := by
    rw [show (fun y : W => χ y) = fun y => F 0 y.1 - F 0 1 from funext fun y => by simpa using (eq_sub_of_add_eq (F2 0 y.1 y.2 1 1 (one_mem _)).symm)]
    exact (((F1 0).comp_continuous continuous_subtype_val).sub (IsLocallyConstant.const _)).continuous
  have el : ∀ y : W, PadicInt.toZMod (l y) = χ y := fun y => mem_closed_subgroup_of_generators_mem₃ o s ((MonoidHom.mk' (fun y : W => Multiplicative.ofAdd (PadicInt.toZMod (l y))) fun a b => by
      rw [Subgroup.coe_mul, hl.2 _ a.2 _ b.2, map_add]; rfl).eqLocus (.mk' (fun y : W => Multiplicative.ofAdd (χ y)) fun a b => congrArg Multiplicative.ofAdd (aχ _ a.2 _ b.2)))
    (isClosed_eq (f := fun y : W => PadicInt.toZMod (l y)) (g := fun y : W => χ y) (continuous_padicInt_toZMod₄.comp (continuousOn_iff_continuous_domRestrict.1 hl.1)) cχ)
    (fun i => congrArg Multiplicative.ofAdd (by
      rw [show l (xs i) = ((χ (xs i)).val : ℤ_[p]) by simp only [l, show ∀ j, L j (xs i) = _ from fun j => (B.1 j).2.2 i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true], map_natCast, ZMod.natCast_zmod_val])) y
  have f := congrArg PadicInt.toZMod (he x xW l hl)
  simp only [familySymplecticForm, map_mul, map_sum, map_sub, map_neg, el] at f
  rw [show PadicInt.toZMod (l x) = χ x from el ⟨x, xW⟩, χx, show _ = (0 : ZMod p) from z, mul_zero] at f
  exact one_ne_zero (α := ZMod p) (neg_eq_zero.1 f.symm)
end ProPGrothendieck.SO.FiniteOrbits₃
