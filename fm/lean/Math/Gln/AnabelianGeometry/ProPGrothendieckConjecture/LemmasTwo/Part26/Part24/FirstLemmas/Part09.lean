import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N : Subfield X.T.KK} {θ : RingAut X.T.KK} {c : MulAut X.P} {V : OpenNormalSubgroup X.P}
theorem continuous_hom_eq_one_of_mem_Kn {P : Type} [Group P] [TopologicalSpace P] {U : Subgroup P} (e : U →* Multiplicative ℤ_[p]) (k : Continuous e) {d : U} (h : d.1 ∈ B.ProPQuotientKernel p U) : e d = 1 := by
  obtain ⟨u, m, q⟩ := h
  obtain rfl : u = d := Subtype.ext q
  refine toAdd.injective (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  let f := (PadicInt.toZModPow (p := p) n).toAddMonoidHom.toMultiplicative.comp e
  obtain ⟨O, o, j⟩ := g2_op k n
  have : O = f.ker := Subgroup.ext fun x => (j x).trans (by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl)
  have : u ∈ f.ker := Subgroup.mem_sInf.1 m _ ⟨this ▸ o, inferInstance, ((Nat.dvd_prime_pow hp.out).1 (show _ ∣ p ^ n by simpa [Subgroup.index_ker] using f.range.card_subgroup_dvd_card)).imp fun _ o => o.2⟩
  exact (congrArg toAdd this).trans (map_zero (PadicInt.toZModPow (p := p) n)).symm
theorem valuation_map_eq_of_map_integers (h : ∀ a, X.v a ≤ 1 → X.v (θ a) ≤ 1) (a) : X.v (θ a) = X.v a := by
  obtain ⟨q0, q1⟩ := T1.H.val_prime_pos_and_lt_one (Gs_v_x X).1
  have S := abv_apply_le_of_maps_unit_ball X.v θ (map_natCast θ p) q0 q1 h
  refine le_antisymm (S a) ?_
  by_cases a0 : a = 0
  · simp [a0]
  have := S a⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀] at this
  exact (inv_le_inv₀ (X.v.pos ((map_ne_zero _).2 a0)) (X.v.pos a0)).1 this
theorem exists_mul_mem_decomposition_of_inertia_subset (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (ug : CurvesPositiveChar.UnramifiedCoveringsAreGood) {U O : OpenSubgroup X.P} (gd : Gd X.v X.D (fx (Qb p) X.T.af U) X.x) (le : O ≤ U) (nm : ∀ d ∈ U, ∀ u ∈ O, d⁻¹ * u * d ∈ O) (i : X.TowerInertiaSet X.v ⊆ O) {y} (m : y ∈ U) :
    ∃ u ∈ O, y * u ∈ X.DecompositionSet₂ X.v := by
  obtain ⟨-, -, a1, a2, a3, -⟩ := km p X U _ rfl
  have fe := (ug p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x a1 a2 X.gd.2.2.1 gd (fx (Qb p) X.T.af O) _ (adjoin.mono _ _ _ fun _ m d k => m d (le k)) (km p X O _ rfl).2.2.1 (by
    rw [(ly p X U 1 _ one_ne_zero rfl).2.2.2.2.2 O le, ← Subgroup.relIndex_mul_index (show O.toSubgroup ≤ U.toSubgroup from le)]
    push_cast; ring) fun σ => by
      obtain ⟨d, q, e⟩ := a3 σ
      simp only [e]
      refine ⟨fun a m => (tower_mem_fixedField_iff X.T _ _).2 fun u o => ?_, fun h a m => (tower_mem_fixedField_iff X.T _ _).1 m d ?_⟩
      · rw [← M.towerAction_mul_apply, ← mul_inv_cancel_left d (u * d), M.towerAction_mul_apply, ← mul_assoc, (tower_mem_fixedField_iff X.T _ _).1 m _ (nm d q u o)]
      · obtain ⟨c, a, b⟩ := T.L.section12_lemma10 (T1.H.pullbackTower₂ X (.id _) continuous_id Function.injective_id) X.v X.gd.1 O O.isOpen d h
        exact mul_inv_cancel_left c d ▸ mul_mem (i a) b).2.2 (AlgEquiv.ofRingEquiv (f := X.T.af y) fun a => (tower_mem_fixedField_iff X.T _ _).1 a.2 y m)
  obtain ⟨R, r, -⟩ := exists_valuationSubring_of_isNonarchimedean X.v X.gd.1
  obtain ⟨u, q, h⟩ := T.L.section12_lemma4 (T1.H.pullbackTower₂ X (.id _) continuous_id Function.injective_id) O R (R.comap (X.T.af y : X.T.KK →+* X.T.KK)) fun z m =>
    (r z).trans (by rw [← (fe.1 z m).2]; exact (r _).symm)
  exact ⟨u, q, valuation_map_eq_of_map_integers fun z k => by rw [map_mul]; exact (r _).1 ((h z).2 ((r z).2 k))⟩
section
variable (h : ∀ d, θ * X.T.af d = X.T.af (c d) * θ) (j : ∀ a, X.v a ≤ 1 → X.v (θ a - a) < 1)
include h j
theorem twist_mul_inv_mem_inertia_of_mem_decomposition {d} (m : d ∈ X.DecompositionSet₂ X.v) : c d * d⁻¹ ∈ X.TowerInertiaSet X.v := fun a o => by
  obtain ⟨b, e⟩ := θ.surjective (X.T.af d⁻¹ a)
  have k : X.v b ≤ 1 := by rwa [← valuation_map_eq_of_map_integers (θ := θ) fun a o => by simpa using (X.gd.1 (θ a - a) a).trans (max_le (j a o).le o), e, X.towerDecompositionSubgroup.inv_mem m]
  rw [M.towerAction_mul_apply, ← e, B.b1_ap h, ← X.af_apply_af_inv d a, ← e, ← sub_add_sub_cancel _ (X.T.af d b), ← map_sub]
  exact (X.gd.1 _ _).trans_lt (max_lt (j _ ((m b).trans_le k)) (by rw [m, X.v.map_sub]; exact j _ k))
variable (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (ug : CurvesPositiveChar.UnramifiedCoveringsAreGood) (k : Continuous c) (o : ¬ p ∣ V.toSubgroup.index)
include km ly ug k o
theorem map_mem_openSubgroup_iff (y) : c y ∈ V.toSubgroup ↔ y ∈ V.toSubgroup := by
  obtain ⟨u, ⟨a, b⟩, m⟩ := exists_mul_mem_decomposition_of_inertia_subset km ly ug (U := ⊤) (O := V.toOpenSubgroup ⊓ V.toOpenSubgroup.comap c.toMonoidHom k) X.gd.2.2.2 le_top
    (fun d _ u q => ⟨V.isNormal'.conj_mem' u q.1 d, show c _ ∈ V.toSubgroup by simpa using V.isNormal'.conj_mem' _ q.2 (c d)⟩)
    (fun d q => ⟨mem_tame_subgroup_of_mem_inertia o q, show c d ∈ V.toSubgroup by simpa using mul_mem (mem_tame_subgroup_of_mem_inertia o (twist_mul_inv_mem_inertia_of_mem_decomposition h j (X.mem_decompositionSet_of_mem_inertia q))) (mem_tame_subgroup_of_mem_inertia o q)⟩) (y := y) trivial
  rw [← mul_mem_cancel_right (show c u ∈ V.toSubgroup from b), ← map_mul, ← mul_mem_cancel_right (y := y) (show u ∈ V.toSubgroup from a), ← mul_mem_cancel_left (y := y * u) (mem_tame_subgroup_of_mem_inertia o (twist_mul_inv_mem_inertia_of_mem_decomposition h j m)), inv_mul_cancel_right]
theorem inertial_map_fixes_unramified_class {E} (hE : E ∈ HomClassModule (P := V.toSubgroup) p) (i : ∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0) (d d' : V.toSubgroup) (e : d'.1 = c d) : E d' = E d := by
  let f : V.toSubgroup →* V.toSubgroup := (c.toMonoidHom.comp V.toSubgroup.subtype).codRestrict _ fun d => (map_mem_openSubgroup_iff h j km ly ug k o _).2 d.2
  have cf : Continuous f := (k.comp continuous_subtype_val).subtype_mk _
  obtain ⟨cE, aE⟩ := mem_homClassModule_iff.1 hE
  have i' : ∀ d, d.1 ∈ X.DecompositionSet₂ X.v → E (f d) = E d := fun d m => by rw [← inv_mul_cancel_right (f d) d, aE, i _ (twist_mul_inv_mem_inertia_of_mem_decomposition h j m), zero_add]
  rw [show d' = f d from Subtype.ext e]
  refine PadicInt.ext_of_toZModPow.1 fun n => (RingHom.sub_mem_ker_iff _).1 ?_
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  obtain ⟨U, u, q⟩ := g2_op (e := MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd (aE a b)) cE n
  replace q : ∀ d, d ∈ U ↔ (p : ℤ_[p]) ^ n ∣ E d := q
  have cj : ∀ d, ∀ u ∈ U, d⁻¹ * u * d ∈ U := fun d u w => (q _).2 (by rw [aE, aE, v4_neg hE, neg_add_cancel_comm]; exact (q u).1 w)
  obtain ⟨_, ⟨w, ⟨a, b⟩, rfl⟩, m⟩ := exists_mul_mem_decomposition_of_inertia_subset km ly ug (U := V.toOpenSubgroup) (O := ⟨(U ⊓ U.comap f).map V.toSubgroup.subtype, V.isOpen.isOpenMap_subtype_val _ (u.inter (u.preimage cf))⟩)
    (Gd_and_Fe_of_KM_LY_UG o km ly ug).1 (Subgroup.map_subtype_le _) (by
      rintro d m _ ⟨w, ⟨a, b⟩, rfl⟩
      exact ⟨(⟨d, m⟩ : V.toSubgroup)⁻¹ * w * ⟨d, m⟩, ⟨cj _ _ a, show f _ ∈ U by rw [map_mul, map_mul, map_inv]; exact cj _ _ b⟩, rfl⟩)
    (fun d m => ⟨⟨d, mem_tame_subgroup_of_mem_inertia o m⟩, ⟨(q _).2 (by rw [i _ m]; exact dvd_zero _), (q _).2 (by rw [i' _ (X.mem_decompositionSet_of_mem_inertia m), i _ m]; exact dvd_zero _)⟩, rfl⟩) d.2
  have := i' (d * w) m
  rw [map_mul, aE, aE] at this
  rw [show E (f d) - E d = E w - E (f w) by linear_combination this]
  exact dvd_sub ((q _).1 a) ((q _).1 b)
end
theorem auxiliaryStatement_of_hypotheses (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (_ : CurvesPositiveChar.U0) (ug : CurvesPositiveChar.UnramifiedCoveringsAreGood) (om : ClassesAndPairing) (st : B.ST) (_ : PadicModelStatement) (_ : LayersOverTameLayer) : IZ := by
  intro p hp X ζ V _ o E hE i
  refine ⟨fun N₁ θ c ⟨⟨_, _, _, t⟩, _, j⟩ => inertial_map_fixes_unramified_class t.2.2.1 j km ly ug t.2.1 o hE i, fun N md E' hE' i' => ?_⟩
  obtain ⟨θ, t, j, m, z, z1, z2⟩ := exists_inertial_aut_moving_rootOfUnity md
  obtain ⟨c, k, h⟩ := B.exists_continuous_mulAut_intertwining md t
  obtain ⟨g, eg⟩ := B.b1_g fun c => t _ (B.b1_q md c)
  obtain ⟨s⟩ := (st p X V.toOpenSubgroup).1
  obtain ⟨s0, s1, s2, s3, s4, s5, -, a, b, sf⟩ := s.ok
  have ct := map_mem_openSubgroup_iff h j km ly ug k o
  obtain ⟨γ, e⟩ := B.b1_res s.ι θ (by rw [s3]; exact B.map_mem_fixedField_iff_of_map_mem_iff h (B.map_mem_proPQuotientKernel_iff k ct))
  have inj : Function.Injective s.ι := s.ι.injective
  have fV : ∀ y, (∀ q, s.T.af q y = y) ↔ s.ι y ∈ fx (Qb p) X.T.af V.toSubgroup := fun y =>
    ⟨fun u => (tower_mem_fixedField_iff X.T _ _).2 fun d m => (s4 ⟨d, m⟩ y).symm.trans (congrArg _ (u _)), fun u => s1.forall.2 fun d => inj ((s4 d y).trans ((tower_mem_fixedField_iff X.T _ _).1 u _ d.2))⟩
  obtain ⟨κ, w⟩ := exists_mulAut_of_preserves_fixedField s.T.inj s.T.lin.2 γ fun y => by rw [fV, fV, e, B.map_mem_fixedField_iff_of_map_mem_iff h ct]
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have L : ∀ E ∈ HomClassModule (P := V.toSubgroup) p, (∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0) → ∃ l : s.Y.Q →* Multiplicative ℤ_[p], Continuous l ∧ (∀ q, l (κ q) = l q) ∧ toAdd ∘ l ∈ HomClassModule p ∧ E = (toAdd ∘ l) ∘ s.r := fun E hE i => by
    obtain ⟨cE, aE⟩ := mem_homClassModule_iff.1 hE
    obtain ⟨l, u⟩ : ∃ l : s.Y.Q →* Multiplicative ℤ_[p], ∀ d, l (s.r d) = ofAdd (E d) := ⟨s.r.liftOfSurjective s1 ⟨MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd (aE a b), fun d q => continuous_hom_eq_one_of_mem_Kn _ cE (s2.le ⟨d, q, rfl⟩)⟩,
      fun d => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ d⟩
    have cl : Continuous l := (s0.isClosedMap.isQuotientMap s0 s1).continuous_iff.2 (cE.congr fun d => (u d).symm)
    refine ⟨l, cl, s1.forall.2 fun d => ?_, mem_homClassModule_iff.2 ⟨cl, fun x y => congrArg toAdd (map_mul l x y)⟩, funext fun d => congrArg toAdd (u d).symm⟩
    rw [show κ (s.r d) = s.r ⟨_, (ct _).2 d.2⟩ from s.T.inj (RingEquiv.ext (γ.surjective.forall.2 fun y => inj (by rw [← w, e, s4, s4, e, B.b1_ap h]))), u, u, inertial_map_fixes_unramified_class h j km ly ug k o hE i d _ rfl]
  obtain ⟨l, l1, l2, l3, rfl⟩ := L E hE i
  obtain ⟨l', m1, m2, m3, rfl⟩ := L E' hE' i'
  obtain ⟨ε, hε⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p (Qb p)
  have q := (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul a b _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov (Y := ⟨s.Y.Q, s.Y.g, a, b, s.Y.odd, s.Y.pro, sf⟩) ⟨RingHom.id _⟩ s.T s5 hε (σ := g.toRingEquiv) (τ := γ) (κ := κ)
    ⟨fun x => inj (by rw [e, s.ι.commutes, s.ι.commutes]; exact eg x), w, by simp⟩) l l' l1 m1
  rw [show ProPGrothendieck.om p (κ ∘ a) (κ ∘ b) l l' = ProPGrothendieck.om p a b l l' by simp only [ProPGrothendieck.om, Function.comp, l2, m2]] at q
  refine cupProductVanishes_comp s.r s0 (((om p s.Y.Q _ a b X.odd sf).2 _ l3 _ m3).2 (by_contra fun n => z2 ?_))
  have : NeZero (p : Qb p) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  rw [eg, show g z = _ from cyclotomicCharacter.spec p g.toRingEquiv z z1, (mul_eq_right₀ n).1 q.symm, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 z1, pow_one]
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
