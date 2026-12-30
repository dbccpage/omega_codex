import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.CommonKernel

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.U Module Submodule Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {U O : Subgroup Y.Q}
theorem apply_eq_zero_of_isVertexCommutatorSet {τ : Finset (Subgroup Y.Q × U)} (a : IsVertexCommutatorSet G τ) {ψ : Pt p U} {c} (m : c ∈ VertexKilledCocycles G U ψ) : ∀ t ∈ τ, c t.2 = 0 := fun t i => by
  obtain ⟨s, e⟩ := (e1_kf.1 ((mem_vertexKilledCocycles_iff.1 m).2 _ (a t i).1)).2
  rw [e _ (a t i).2.1, show ψ t.2 = 1 from congrArg Units.val (Abelianization.commutator_subset_ker ψ.toHomUnits (a t i).2.2), sub_self, mul_zero]
theorem relator_pairing_smul_left (L : RelatorLayer U) (χ : Pt p U) (r : ℂ_[p]) (g c) : pi L.x L.δ χ (r • g) c = r * pi L.x L.δ χ g c := by
  simp only [pi, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
set_option maxHeartbeats 600000 in
attribute [local irreducible] ContinuousTwistedCocycles sat CocycleSectionsAlongFamily pp in
theorem exists_relations_isDualToCycle_along_section (pn : PairingAndRestriction) (L : RelatorLayer O) (o : IsOpen (O : Set Y.Q)) {τ : Finset (Subgroup Y.Q × O)} (a : IsVertexCommutatorSet G τ) (Ψ : ContinuousCharacterPoint p O) (n : Ψ.1 ≠ 1) (kt : ∀ c ∈ ContinuousTwistedCocycles (inverseCharacterHom Ψ.1), (∀ t ∈ τ, c t.2 = 0) → c ∈ sat (VertexKilledCocycles G O) (inverseCharacterHom Ψ.1))
    {g : O → Br p O} (gz : HoldsOffThinSet fun ψ => ∀ c, vl ⟨ψ, c⟩ ∘ g ∈ VertexKilledPerp G O ψ) : ∃ K : Submodule (Br p O) (Option τ → Br p O), (∀ s ∈ K, ∀ Φ : ContinuousCharacterPoint p O, Φ.1 ≠ 1 → ∀ (r : ℂ_[p]) (y : _ → ℂ_[p]), (∀ t : τ, y t.1 = r * vl Φ (s (some t))) →
      IsDualToCycle L τ Φ.1 ((r * vl Φ (s none)) • vl Φ ∘ g) y) ∧ (∀ y, IsDualToCycle L τ Ψ.1 (vl Ψ ∘ g) y → (fun o : Option τ => o.elim 1 fun t => y t.1) ∈ vs (vl Ψ) K) ∧ ∃ s ∈ K, vl Ψ (s none) ≠ 0 := by
  obtain ⟨fv, _, ⟨d, E⟩, z, -⟩ := goodPointExtension_env o
  have := E.dom
  obtain ⟨_, -⟩ := z _ (.inl rfl)
  obtain ⟨_, z⟩ := z _ (.inr rfl)
  obtain ⟨Γ, -, g1, g2⟩ := exists_point_ker_vl_eq_bot fv
  obtain ⟨b, hb⟩ : ∃ b : _ → Br p O, ∀ (Φ : ContinuousCharacterPoint p O) c, pi L.x L.δ (inverseCharacterHom Φ.1) (vl Φ ∘ g) c = ∑ i, (vl Φ ∘ b) i * c (L.x i) :=
    ⟨fun j => (L.δ j).sum fun u n => n • (uc p O u⁻¹ * g u), fun Φ c => Finset.sum_congr rfl fun j _ => by simp only [Function.comp_apply, Finsupp.sum, map_sum, map_zsmul, map_mul, vl_uc_apply]; rfl⟩
  have iv (ψ : Pt p O) (n : ψ ≠ 1) : inverseCharacterHom ψ ≠ 1 := fun e => n (by simpa [e] using inverseChar_mul_self ψ)
  have w (Φ : ContinuousCharacterPoint p O) (n : Φ.1 ≠ 1) : vs (vl Φ) ((CocycleSectionsAlongFamily (inverseCharacterHom (uc p O))).map (valuesAndFormMap b L.x fun t : τ => t.1.2)) = (ContinuousTwistedCocycles (inverseCharacterHom Φ.1)).map (valuesAndFormMap (vl Φ ∘ b) L.x fun t : τ => t.1.2) := by
    rw [z Φ (inverseCharacterHom Φ.1) rfl (iv _ n), vs, vs, map_span, map_coe, Set.image_image, Set.image_image, Set.image_congr fun s _ => valuesAndFormMap_comp_ringHom b L.x _ (vl Φ) s]
  have sy : sat (sat (VertexKilledCocycles G O)) = sat (VertexKilledCocycles G O) := sat_sat₂ fun _ => e1_by
  obtain ⟨-, -, q, r, -, t, -, u⟩ := E.st _ sy
  have n1 : Γ.1 ≠ 1 := (E.nt 1 one_ne_zero).elim fun _ t z => g2 _ t (z ▸ rfl)
  have fz (Φ : ContinuousCharacterPoint p O) (n : Φ.1 ≠ 1) := E.dz _ (continuous_of_mul_eq_one (inverseChar_mul_self _) Φ.2) (iv _ n)
  obtain ⟨K, k1, k2, k3⟩ := exists_relation_lift_of_rank_eq (vl Ψ) (vl Γ) ((CocycleSectionsAlongFamily (inverseCharacterHom (uc p O))).map (valuesAndFormMap b L.x fun t : τ => t.1.2)) g1 (by
    have c := continuous_of_mul_eq_one (inverseChar_mul_self _) Γ.2
    have c' := continuous_of_mul_eq_one (inverseChar_mul_self _) Ψ.2
    have fd := fun ψ => ((h3_fd fv).choose_spec ψ).1
    have := finiteDimensional_of_le (coboundaries_le_and_le_cocycles_of_sat_eq sy c').2
    have i := finrank_map_add_finrank_inf_ker₂ (ContinuousTwistedCocycles (inverseCharacterHom Γ.1)) (valuesAndFormMap (vl Γ ∘ b) L.x fun t : τ => t.1.2)
    have j := finrank_map_add_finrank_inf_ker₂ (ContinuousTwistedCocycles (inverseCharacterHom Ψ.1)) (LinearMap.funLeft ℂ_[p] ℂ_[p] some ∘ₗ valuesAndFormMap (vl Ψ ∘ b) L.x fun t : τ => t.1.2)
    have i' := finrank_mono (show sat (VertexKilledCocycles G O) (inverseCharacterHom Γ.1) ≤ ContinuousTwistedCocycles (inverseCharacterHom Γ.1) ⊓ LinearMap.ker (valuesAndFormMap (vl Γ ∘ b) L.x fun t : τ => t.1.2) from fun v m => ⟨(coboundaries_le_and_le_cocycles_of_sat_eq sy c).2 m, funext fun o => by
      obtain _ | t := o
      · obtain ⟨l, k⟩ := (mem_pq_iff (inverseChar_mul_self Γ.1)).1 ((g2 _ q _ (inverseChar_mul_self _)).le (g2 _ gz Γ.2))
        simpa [valuesAndFormMap, hb, -Fintype.sum_sum_type] using ((((pn p Y O L).1 _ _ Γ.2 (inverseChar_mul_self _) _ l).1 v ((coboundaries_le_and_le_cocycles_of_sat_eq sy c).2 m)).2 ((k v m).elim fun _ k => ⟨_, pr_swap₂ ((coboundaries_le_and_le_cocycles_of_sat_eq sy c).2 m) l k⟩))
      · exact apply_eq_zero_of_isVertexCommutatorSet a (g2 _ (th_inverseChar E.bf (holdsOffThinSet_saturation_le fun _ => e1_by)) m) _ t.2⟩)
    have j' := (finrank_mono (show ContinuousTwistedCocycles (inverseCharacterHom Ψ.1) ⊓ LinearMap.ker (LinearMap.funLeft ℂ_[p] ℂ_[p] some ∘ₗ valuesAndFormMap (vl Ψ ∘ b) L.x fun t : τ => t.1.2) ≤ _ from fun v m => kt v m.1 fun t i => congrFun m.2 ⟨t, i⟩)).trans (u _ c' (iv _ n)).1
    rw [w _ n1, w _ n, ← map_comp]
    exact Nat.le_of_add_le_add_right ((i.trans (fz Γ n1)).trans_le ((j.trans (fz Ψ n)).ge.trans (Nat.add_le_add_left (j'.trans ((g2 _ (th_inverseChar E.bf t)).ge.trans i')) _))))
  refine ⟨K, fun s m Φ n r y e χ h c l => ?_, fun y h => k2 _ ?_, k3⟩
  · obtain rfl := eq_inverseChar_of_mul_eq_one h
    have := k1 s m (vl Φ) _ ((w Φ n).ge (mem_map_of_mem l))
    rw [valuesAndFormMap_dotProduct, ← hb, sub_eq_zero] at this
    rw [relator_pairing_smul_left, mul_assoc, show vl Φ (s none) * _ = _ from this.symm, Finset.mul_sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun t _ => by rw [e, mul_assoc]; rfl
  · rw [w _ n]
    rintro _ ⟨c, l, rfl⟩
    rw [valuesAndFormMap_dotProduct, ← hb, ← h _ (inverseChar_mul_self _) c l, ← Finset.sum_coe_sort τ]
    exact sub_eq_zero.2 (one_mul _).symm
theorem exists_isDualBoundaryFamily_at_good_point (pn : PairingAndRestriction) (av : AV') (L : RelatorLayer O) (o : IsOpen (O : Set Y.Q)) {τ : Finset (Subgroup Y.Q × O)} (a : IsVertexCommutatorSet G τ) (Ψ : ContinuousCharacterPoint p O) (ch : Ψ.1 ∈ FiniteOrderCharacters₂ p O) (n : isNontrivialOnVertices G Ψ.1)
    (kt : ∀ c ∈ ContinuousTwistedCocycles (inverseCharacterHom Ψ.1), (∀ t ∈ τ, c t.2 = 0) → c ∈ sat (VertexKilledCocycles G O) (inverseCharacterHom Ψ.1)) {M : Fa p O} (sm : sat M = M) (le : M ≤ VertexKilledPerp G O ⊓ pp (VertexKilledPerp G O)) {g} (m : g ∈ M Ψ.1) (nb : g ∉ TwistedCoboundaries Ψ.1) (ag : IsAlgebraicValued g) :
    (∃ y, IsAlgebraicValued y ∧ IsDualToCycle L τ Ψ.1 g y) ∧ ∀ y, IsAlgebraicValued y → IsDualToCycle L τ Ψ.1 g y → ∃ g' y' s', IsDualBoundaryFamily G L τ g' y' s' ∧ vl Ψ ∘ g' = g ∧ ∀ t ∈ τ, vl Ψ (y' t) = y t := by
  obtain ⟨fv, _, ⟨d, E⟩, z, -⟩ := goodPointExtension_env o
  have := E.dom
  obtain ⟨_, -⟩ := z _ (.inl rfl)
  obtain ⟨v1, v2⟩ := av p O fv Ψ ch
  obtain ⟨g, mg, rfl⟩ := v2 _ (sc M) g ((sat_eq_vs_sc (fun ψ c => (coboundaries_le_and_le_cocycles_of_sat_eq sm c).1) Ψ).le (sm.ge _ m)) ag
  obtain ⟨gz, gm⟩ := mem_sc_iff.1 mg
  obtain ⟨K, k1, k2, s, sk, s0⟩ := exists_relations_isDualToCycle_along_section pn L o a Ψ n.1 kt (holdsOffThinSubset_mono gm fun ψ _ _ k c => (le ψ (k c)).1)
  let ex (s : Option τ → Br p O) (t : Subgroup Y.Q × O) := if h : t ∈ τ then s (some ⟨t, h⟩) else 0
  have xe (s) (t : τ) : ex s t.1 = s (some t) := dif_pos t.2
  refine ⟨⟨fun t => (vl Ψ (s none))⁻¹ * vl Ψ (ex s t), fun t => ?_, ?_⟩, fun y ay ry => ?_⟩
  · obtain ⟨u, e⟩ := v1 (s none)
    obtain ⟨v, f⟩ := v1 (ex s t)
    exact ⟨u⁻¹ * v, by rw [map_mul, map_inv₀, e, f]⟩
  · have := k1 s sk Ψ n.1 (vl Ψ (s none))⁻¹ (fun t => (vl Ψ (s none))⁻¹ * vl Ψ (ex s t)) fun t => by rw [xe]
    rwa [inv_mul_cancel₀ s0, one_smul] at this
  clear sk s0 s
  obtain ⟨s, sk, e⟩ := v2 _ K _ (k2 y ry) (by rintro (_ | t); exacts [⟨1, map_one _⟩, ay _])
  have s1 : vl Ψ (s none) = 1 := congrFun e none
  obtain ⟨a₀, n₀⟩ := exists_apply_sub_one_ne_zero_of_ne_one n.1
  choose! b b1 b2 using fun F v => SetLike.not_le_iff_exists.1 (n.2 F v)
  obtain ⟨f, f1, f2, f3⟩ : ∃ f : Br p O, vl Ψ f = 1 ∧ (∀ Φ : ContinuousCharacterPoint p O, Φ.1 = 1 → vl Φ f = 0) ∧ ∀ F, (∃ t ∈ τ, t.1 = F) → ∃ q, f = (uc p O (b F) - 1) * q := by
    obtain ⟨u, e⟩ := v1 ((uc p O a₀ - 1) * ∏ t ∈ τ, (uc p O (b t.1) - 1))
    refine ⟨algebraMap _ _ u⁻¹ * ((uc p O a₀ - 1) * ∏ t ∈ τ, (uc p O (b t.1) - 1)), ?_, fun Φ h => by simp [vl_uc_apply, h], ?_⟩
    · rw [map_mul, show vl Ψ (algebraMap _ _ u⁻¹) = algebraMap _ _ u⁻¹ from rfl, map_inv₀, e]
      refine inv_mul_cancel₀ ?_
      rw [map_mul, map_prod]
      exact mul_ne_zero n₀ (Finset.prod_ne_zero_iff.2 fun t i => sub_ne_zero.2 (b2 _ (a t i).1))
    · rintro _ ⟨t, i, rfl⟩
      exact ((Finset.dvd_prod_of_mem _ i).mul_left _).mul_left _
  choose! q hq using f3
  have vg (Φ : ContinuousCharacterPoint p O) : vl Φ ∘ ((f * s none) • g) = (vl Φ f * vl Φ (s none)) • vl Φ ∘ g := funext fun _ => by simp
  have v0 : vl Ψ ∘ ((f * s none) • g) = vl Ψ ∘ g := by rw [vg, f1, s1, one_mul, one_smul]
  obtain ⟨Γ, -, g1, g2⟩ := exists_point_ker_vl_eq_bot fv
  have id (j : vertexElementPairs G O) : e1T G (uc p O) g j = 0 := by_contra fun h => g1 _ h ((congrFun (point_duality_operator_value_comp Γ g) j).symm.trans (congrFun (vertexKilledCocycles_le_cocycles_inf_ker (g2 _ (holdsOffThinSet_saturation_le fun _ => e1_by)
    ((E.st _ (sat_sat₂ fun _ => e1_by)).1.le _ (le _ (g2 _ gm Γ.2)).2))).2 j))
  refine ⟨(f * s none) • g, f • ex s, fun F => q F * s none * g (b F), ⟨fun Φ => ⟨⟨mem_zs_uc_iff.1 (smul_mem _ _ gz) Φ, fun t i u j => ?_⟩, ?_⟩, ?_⟩, v0, fun t i => ?_⟩
  · have : (uc p O (b t.1) - 1) * g u - (uc p O u - 1) * g (b t.1) = 0 := id ⟨(t.1, u, b t.1), (a t i).1, j, b1 _ (a t i).1⟩
    refine (congrArg (vl Φ) (show f * s none * g u = q t.1 * s none * g (b t.1) * (uc p O u - 1) by rw [hq _ ⟨t, i, rfl⟩]; linear_combination q t.1 * s none * this)).trans ?_
    rw [map_mul, map_sub, map_one]; rfl
  · rw [vg]
    by_cases h : Φ.1 = 1
    · intro χ _ c _
      simp [relator_pairing_smul_left, f2 Φ h, -zero_smul]
    · exact k1 s sk Φ h _ _ fun t => by simp [xe]
  · obtain ⟨u, h⟩ : ∃ u, jw Ψ.1 u a₀ (vl Ψ ∘ g) ≠ 0 := not_forall.1 fun h => nb (mem_coboundaries_iff_exists_mul_sub_one.2 ⟨vl Ψ (g a₀) / (Ψ.1 a₀ - 1), fun u => by
      have w : (Ψ.1 a₀ - 1) * (vl Ψ ∘ g) u - (Ψ.1 u - 1) * vl Ψ (g a₀) = 0 := h u
      rw [div_mul_eq_mul_div, eq_div_iff n₀]; linear_combination w⟩)
    refine holdsOffThinSubset_mono (Th_and_of_isDomain gm (th_vl_ne_zero (a := jw (uc p O) u a₀ ((f * s none) • g)) (Br_ne_zero_iff_exists_value_ne_zero.2 ⟨Ψ, by rwa [map_jw, v0]⟩))) fun ψ _ _ k c => ⟨?_, fun w => k.2 c ((map_jw ..).trans (jw_eq_zero_of_mem_coboundaries w _ _))⟩
    rw [vg]
    exact smul_mem _ _ (le ψ (k.1 c))
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, f1, one_mul, xe s ⟨t, i⟩]
    exact congrFun e (some ⟨t, i⟩)
theorem existsExtensionSubgroup_of_pairingAndRestriction : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ BoundedFunctionRingProperties ∧ RisingFamiliesPersist → PairingAndRestriction → K0 → V4 → AV' → ExistsExtensionSubgroup := by
  rintro ⟨-, -, -, -, pe⟩ pn - v4 av p _ Y G cp inf fo nr U₀ ⟨c₀, ⟨m, pz⟩, lo⟩
  have fc : HasFinitelyManyVertexClasses G := (v4 p Y G cp inf fo nr).1
  have rad := exists_radical_of_persistent_family pe
  unfold VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at rad
  unfold VirtuallySolubleAction.RisingFamiliesPersist VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at pe
  obtain ⟨U₁, l₁, c₁, M, k, pm, hm⟩ := v4_in rad Y U₀ le_rfl c₀ _ m pz
  obtain ⟨n, py⟩ := ((v4_in pe Y U₀ le_rfl c₀ _).2 m pz).1
  refine ⟨U₁, l₁, ⟨c₁, ⟨_, isPersistentOfRank_of_le l₁ pz⟩, fun O l => lo O (l.trans l₁)⟩, fun U l O h L τ' a => ?_⟩
  obtain ⟨τ, le, ad, ht⟩ := mem_common_kernel_of_finite_commutators h.1 a
  have o := Subgroup.isOpen_mono h.2.1 h.1
  have sy {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) : pp (VertexKilledPerp G U) = sat (VertexKilledCocycles G U) := let ⟨_, E⟩ := (goodPointExtension_env o).2.2.1; (E.st _ ((u_as' sat_idem_and_exists_generic_point_env Y U o).2.1 _ fun _ => e1_by)).1
  obtain ⟨d, E⟩ := (goodPointExtension_env o).2.2.1
  have := E.dom
  have bg := fun F v => (lo U (l.trans l₁) o F v).1
  have t1 := generic_isNontrivialOnVertices_comp fc h bg
  have t2 := Th_and_of_isDomain (Th_and_of_isDomain t1 (th_twist_restrict_ne_one E h (commonKernel_of_nontrivialOnVertices o (generic_isNontrivialOnVertices_comp fc (⟨o, le_rfl, Subgroup.commutator_le_self U⟩ : IsOpenAbelianQuotient U U) bg)))) (((v4_in pe Y U₀ le_rfl c₀ _).2 n py).2 U (l.trans l₁) O h).2
  refine ⟨τ, le, ad, holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain t1 (th_inverseChar E.bf t2)) (Th_and_of_isDomain (hm U l o).2 ((pm.1.2 U l o).2 O h))) fun ψ _ c ⟨⟨e1, ⟨e2, e3⟩, e4⟩, e5, e6⟩ ⟨Ψ, c'⟩ e ch => ?_⟩
  obtain rfl : Ψ = _ := e
  refine ⟨fun t i => e1.2 _ (ad t i).1, fun g i nb ag => exists_isDualBoundaryFamily_at_good_point pn av L h.1 ad ⟨_, c'⟩ ch e1 (fun v z w => ?_) (pm.1.2 O (h.2.1.trans l) h.1).1.1 (hm O (h.2.1.trans l) h.1).1
    (e6 (comp_inclusion_mem_up h ⟨1, rfl⟩ (by rw [mul_one]; exact e5 i))) (fun b => nb (mem_coboundaries_of_restriction_mem h c e1.1 ((coboundaries_le_and_le_cocycles_of_sat_eq (pz.1.2 U (l.trans l₁) o).1.1 c).2 i.1) b)) fun _ => ag _⟩
  simp only [sy o, sy h.1] at e4
  exact e4.le (mem_sup_right (common_kernel_le_restriction_of_twists_eq cp h (continuous_of_mul_eq_one (inverseChar_mul_self ψ) c) e2 e3.2 (ht _ (continuous_of_mul_eq_one (inverseChar_mul_self _) c') e2 v z w)))
end ProPGrothendieck.SO.X
