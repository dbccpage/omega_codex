import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.NonvanishingPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.PointDuality

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime]
section
variable {V : Type} [Group V] [TopologicalSpace V]
theorem comp_mem_saturation_of_stable (B : boundedStableUnderTwistedPullback p V) {M : Fa p V} {k k' : V →* V} (o : Continuous k) (o' : Continuous k') (e : ∀ y, k (k' y) = y) (e' : ∀ y, k' (k y) = y)
    (h : ∀ ψ : Pt p V, ∀ c ∈ M ψ, c ∘ k ∈ M (ψ.comp k)) (ψ : Pt p V) (c) (m : c ∈ sat M ψ) : c ∘ k ∈ sat M (ψ.comp k) := by
  have i : ∀ χ : Pt p V, (χ.comp k').comp k = χ := fun χ => MonoidHom.ext fun y => congrArg χ (e' y)
  have i' : ∀ χ : Pt p V, (χ.comp k).comp k' = χ := fun χ => MonoidHom.ext fun y => congrArg χ (e y)
  refine (show sat M ψ ≤ (sat M (ψ.comp k)).comap (LinearMap.funLeft _ _ k) from sup_le (span_le.2 ?_) (span_le.2 ?_)) m
  · rintro _ rfl
    exact mem_sup_left (sub_one_mem_bc (ψ.comp k))
  rintro _ ⟨s, a, b, t, rfl⟩
  refine mem_sup_right (subset_span ⟨fun χ => s (χ.comp k') ∘ k, fun y => B k' (·.comp k') 1 one_mem_finiteOrderCharacters_point o' (fun _ _ => (mul_one _).symm) _ (a (k y)), fun χ c => ?_, ?_, by beta_reduce; rw [i']; rfl⟩)
  · simpa only [i] using comp_mem_zc_comp o (b (χ.comp k') (c.comp o'))
  exact holdsOffThinSubset_mono (holdsOffThinSet_twisted_pullback B (ω := (·.comp k')) one_mem_finiteOrderCharacters_point o' (fun _ _ => (mul_one _).symm) (fun χ c => ⟨χ.comp k, c.comp o, i' χ⟩) t) fun χ _ _ t => by simpa only [i] using h _ _ t
omit [TopologicalSpace V] in
theorem character_apply_conj (θ : Pt p V) (u y : V) : θ (u * y * u⁻¹) = θ y := by rw [map_mul, map_mul, mul_right_comm, ← map_mul]; simp
theorem cocycle_apply_conj {θ : Pt p V} {w} (m : w ∈ ContinuousTwistedCocycles θ) (u y : V) : w (u * y * u⁻¹) = θ u * w y - w u * (θ y - 1) := by
  have := (mem_Zc_iff_continuous_cocycle.1 m).2 (u * y * u⁻¹) u
  rw [inv_mul_cancel_right, (mem_Zc_iff_continuous_cocycle.1 m).2, character_apply_conj] at this
  linear_combination -this
theorem perp_antitone {ψ : Pt p V} {W W'} (h : W ≤ W') : pq ψ W' ≤ pq ψ W := fun _ m => mem_pq_iff₂.2 ((mem_pq_iff₂.1 m).imp_right fun o v n => o v (h n))
end
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {F U O : Subgroup Y.Q} {ψ : Pt p U} {c : U → ℂ_[p]}
theorem mem_restrictionKernel_iff : c ∈ Kf F U ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∃ s, ∀ y : U, y.1 ∈ F → c y = s * (ψ y - 1) := by
  refine ⟨fun m => ?_, fun m => subset_span m⟩
  induction m using span_induction with
  | mem _ m => exact m
  | zero => exact ⟨zero_mem _, 0, by simp⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, let ⟨s, k⟩ := a.2; let ⟨t, l⟩ := b.2; ⟨s + t, fun y w => by rw [Pi.add_apply, k y w, l y w, add_mul]⟩⟩
  | smul r _ _ a => exact ⟨smul_mem _ _ a.1, let ⟨s, k⟩ := a.2; ⟨r * s, fun y w => by rw [Pi.smul_apply, k y w, smul_eq_mul, mul_assoc]⟩⟩
theorem mem_vertexKilledCocycles_iff_forall_vertex : c ∈ VertexKilledCocycles G U ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∀ F, IsVertexSubgroup G F → c ∈ Kf F U ψ := by simp only [VertexKilledCocycles, mem_inf, mem_iInf]
theorem coboundaries_le_restrictionKernel_of_continuous (k : Continuous ψ) : TwistedCoboundaries ψ ≤ Kf F U ψ := span_le.2 (by rintro _ rfl; exact mem_restrictionKernel_iff.2 ⟨bc_le_zc k (sub_one_mem_bc ψ), 1, fun _ _ => (one_mul _).symm⟩)
theorem coboundaries_le_vertexKilledCocycles (k : Continuous ψ) : TwistedCoboundaries ψ ≤ VertexKilledCocycles G U ψ := fun _ m => mem_vertexKilledCocycles_iff_forall_vertex.2 ⟨bc_le_zc k m, fun _ _ => coboundaries_le_restrictionKernel_of_continuous k m⟩
theorem restrictionKernel_le_restrictionKernel_conj (u : U) : Kf F U ψ ≤ Kf (F.map (conj u.1).toMonoidHom) U ψ := fun c m => by
  obtain ⟨z, s, k⟩ := mem_restrictionKernel_iff.1 m
  refine mem_restrictionKernel_iff.2 ⟨z, ψ u * s - c u, fun y ⟨x, w, e⟩ => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ t, y = u * t * u⁻¹ := ⟨u⁻¹ * y * u, by group⟩
  obtain rfl : x = y := (conj u.1).injective e
  rw [cocycle_apply_conj z, character_apply_conj, k y w]; ring
theorem exists_finite_vertex_conjugacy_representatives (cG : IsCompactOverInner G) (fc : HasFinitelyManyVertexClasses G) (o : IsOpen (U : Set Y.Q)) : ∃ S : Set (Subgroup Y.Q), S.Finite ∧ (∀ F ∈ S, IsVertexSubgroup G F) ∧ ∀ F, IsVertexSubgroup G F → ∃ E ∈ S, ∃ u : U, F = E.map (conj u.1).toMonoidHom := by
  obtain ⟨T, hT⟩ := fc
  have := U.quotient_finite_of_isOpen o
  refine ⟨_, (Set.finite_range fun x : T × (Y.Q ⧸ U) => x.1.1.map (conj x.2.out⁻¹).toMonoidHom).inter_of_left {F | IsVertexSubgroup G F}, fun _ m => m.2, fun F v => ?_⟩
  obtain ⟨q, m⟩ := hT F v
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U q
  refine ⟨F.map (conj u.1⁻¹).toMonoidHom, ⟨⟨(⟨_, m⟩, q), ?_⟩, vertex_map_mulAut (Subgroup.le_normalizer (cG.1 ⟨_, rfl⟩)) v⟩, u, by rw [map_conj_map_conj_eq_map_conj_mul, mul_inv_cancel, v4_m1]⟩
  show Subgroup.map _ (Subgroup.map _ _) = _
  rw [map_conj_map_conj_eq_map_conj_mul, e]; simp
theorem v4f_l (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) : ∃ d, layerDualityProperties p U d := u_as' (exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds)) Y U o
theorem saturation_eq_of_generic_eq [IsDomain (Br p U)] {M M' : Fa p U} (h : HoldsOffThinSet fun ψ => M ψ = M' ψ) : sat M = sat M' := (sat_le_sat_of_th_le (holdsOffThinSubset_mono h fun _ _ _ => le_of_eq)).antisymm (sat_le_sat_of_th_le (holdsOffThinSubset_mono h fun _ _ _ => ge_of_eq))
theorem generic_saturation_inf_eq (o : IsOpen (U : Set Y.Q)) {M M' : Fa p U} (h : HoldsOffThinSet fun ψ => sat M ψ = M ψ) (h' : HoldsOffThinSet fun ψ => sat M' ψ = M' ψ) : HoldsOffThinSet fun ψ => sat (M ⊓ M') ψ = (M ⊓ M') ψ := by
  obtain ⟨d, L⟩ := v4f_l Y o
  have := L.dom
  have t := ((u_as' (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) Y U (uc p U) (sat M) o (fun _ _ => rfl) fun _ _ => le_sup_left).2.2.2 (sat M') (saturation_eq_of_generic_eq h) (saturation_eq_of_generic_eq h')).2.1
  have e : HoldsOffThinSet fun ψ => (sat M ⊓ sat M') ψ = (M ⊓ M') ψ := holdsOffThinSubset_mono (Th_and_of_isDomain h h') fun ψ _ _ a => by rw [Pi.inf_apply, a.1, a.2, Pi.inf_apply]
  rw [saturation_eq_of_generic_eq e] at t
  exact holdsOffThinSubset_mono (Th_and_of_isDomain t e) fun ψ _ _ a => a.1.1.trans a.2
theorem generic_saturation_vertexKilledCocycles_eq (k0 : K0) (cG : IsCompactOverInner G) (fc : HasFinitelyManyVertexClasses G) (o : IsOpen (U : Set Y.Q)) : HoldsOffThinSet fun ψ => sat (VertexKilledCocycles G U) ψ = VertexKilledCocycles G U ψ := by
  obtain ⟨S, f, a, b⟩ := exists_finite_vertex_conjugacy_representatives cG fc o
  have e : VertexKilledCocycles G U = Kf ⊥ U ⊓ ⨅ F ∈ S, Kf F U := funext fun ψ => Submodule.ext fun c => by
    simp only [mem_vertexKilledCocycles_iff_forall_vertex, Pi.inf_apply, iInf_apply, mem_inf, mem_iInf]
    refine ⟨fun m => ⟨mem_restrictionKernel_iff.2 ⟨m.1, 0, fun y w => ?_⟩, fun F w => m.2 F (a F w)⟩, fun m => ⟨(mem_restrictionKernel_iff.1 m.1).1, fun F v => ?_⟩⟩
    · obtain rfl : y = 1 := Subtype.ext w
      simpa using (mem_Zc_iff_continuous_cocycle.1 m.1).2 1 1
    · obtain ⟨E, w, u, rfl⟩ := b F v
      exact restrictionKernel_le_restrictionKernel_conj u (m.2 E w)
  rw [e]
  clear e a b
  induction S, f using Set.Finite.induction_on with
  | empty => simpa using (k0 p Y ⊥ U o).1
  | insert _ _ i => rw [iInf_insert, inf_left_comm]; exact generic_saturation_inf_eq o (k0 p Y _ U o).1 i
theorem generic_exists_mem_vertex_apply_ne_one (cG : IsCompactOverInner G) (fc : HasFinitelyManyVertexClasses G) (h : IsOpenAbelianQuotient O U) (n : ∀ F, IsVertexSubgroup G F → PairingNonvanishingOn F U) : HoldsOffThinSet fun ψ : Pt p U => ∀ F, IsVertexSubgroup G F → ∃ a : O, a.1 ∈ F ∧ ψ (Subgroup.inclusion h.2.1 a) ≠ 1 := by
  have o := Subgroup.isOpen_mono h.2.1 h.1
  obtain ⟨S, f, a, b⟩ := exists_finite_vertex_conjugacy_representatives cG fc o
  obtain ⟨d, L⟩ := v4f_l Y o
  have := L.dom
  have N := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  have := (u_as' kf_holds Y U U o o).1.1
  refine holdsOffThinSubset_mono (holdsOffThinSet_forall_finite f (R := fun F ψ => ∃ a : O, a.1 ∈ F ∧ ψ (Subgroup.inclusion h.2.1 a) ≠ 1) fun F w => ?_) fun ψ _ _ k F v => ?_
  · obtain ⟨x, -, y, m, z⟩ := n F (a F w)
    rw [pairing_zero_iff hI o] at z
    have x1 : x ∈ U := by_contra fun m => z (u_off hI o m y)
    have l := u_ho hI o x1
    have y1 : y ∈ U := by_contra fun m => z (l.2.1 y m)
    let t : O := ⟨_, (O.subgroupOf U).pow_index_mem ⟨y, y1⟩⟩
    obtain ⟨s, s1, s2, -⟩ := exists_mem_ch_ne_one_of_additive (V := U) (c := fun u => zC p (I U x u)) ((isForm_padicComplex_comp l).1.comp continuous_subtype_val) (fun u v => (isForm_padicComplex_comp l).2.2 _ u.2 _ v.2) (t := Subgroup.inclusion h.2.1 t) fun e => by
      have e : zC p (I U x (y ^ O.relIndex U)) = zC p 0 := e.trans (map_zero _).symm
      rw [u_n l y1] at e
      exact z ((smul_eq_zero.1 (zC_injective e)).resolve_left (relIndex_ne_zero_of_isOpen₃ h.1))
    exact ⟨_, sub_mem (character_apply_mem_boundedFunctions (Subgroup.inclusion h.2.1 t)) (character_apply_mem_boundedFunctions 1), ⟨s, trivial, s1.continuous, by simpa [sub_eq_zero] using s2⟩, fun ψ _ _ n => ⟨t, pow_mem m _, by simpa [sub_eq_zero] using n⟩⟩
  · obtain ⟨E, w, u, rfl⟩ := b F v
    obtain ⟨x, m, z⟩ := k E w
    exact ⟨⟨_, N.conj_mem (Subgroup.inclusion h.2.1 x) x.2 u⟩, ⟨x, m, rfl⟩, fun e => z ((character_apply_conj ψ u _).symm.trans e)⟩
theorem vertexKilledCocycles_le_sup_restriction (cG : IsCompactOverInner G) (h : IsOpenAbelianQuotient O U) {χ : Pt p U} (k : Continuous χ) (nt : ∀ F, IsVertexSubgroup G F → ∃ a : O, a.1 ∈ F ∧ χ (Subgroup.inclusion h.2.1 a) ≠ 1) :
    VertexKilledCocycles G O (χ.comp (Subgroup.inclusion h.2.1)) ≤ TwistedCoboundaries (χ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 (VertexKilledCocycles G U) χ := fun c y => by
  have := finite_characters_trivial_on_subgroup (p := p) h
  have := Fintype.ofFinite (charactersTrivialOnSubgroup p h.2.1)
  have N := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  have o : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  have m0 := mem_Zc_iff_continuous_cocycle.1 (mem_vertexKilledCocycles_iff_forall_vertex.1 y).1
  have i : ((O.subgroupOf U).index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (relIndex_ne_zero_of_isOpen₃ h.1)
  have m' : (fun y : O.subgroupOf U => c ⟨y, y.2⟩) ∈ ContinuousTwistedCocycles (χ.comp (O.subgroupOf U).subtype) :=
    mem_Zc_iff_continuous_cocycle.2 ⟨m0.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun a b => m0.2 ⟨a, a.2⟩ ⟨b, b.2⟩⟩
  obtain ⟨b, m, a, e⟩ := sh_holds U ℂ_[p] (O.subgroupOf U) (charactersTrivialOnSubgroup p h.2.1) χ (·.1) (.mk0 _ i) (h.1.preimage continuous_subtype_val) k rfl (relIndex_ne_zero_of_isOpen₃ h.1) (fun ζ y m => trivialCharacter_apply_eq_one_of_mem h ζ m) (sum_trivialOn_characters_orthogonality h) _ m'
  set ι := Subgroup.inclusion h.2.1
  replace e : ∀ t : O, c t = ∑ ζ, b ζ (ι t) + a * (χ (ι t) - 1) := fun t => e ⟨ι t, t.2⟩
  have v : ∀ (ζ : charactersTrivialOnSubgroup p h.2.1) y, (χ * ζ.1) (ι y) = χ (ι y) := fun ζ => DFunLike.congr_fun (mul_trivialOn_comp_inclusion h χ ζ)
  have s : ∀ u : U, ∑ ζ, (χ * ζ.1) u • b ζ ∘ ι ∈ VertexKilledCocycles G O (χ.comp ι) := fun u => by
    let κ : O →* O := ((conj u.1).toMonoidHom.comp O.subtype).codRestrict O fun t => N.conj_mem (ι t) t.2 u
    have κ1 : ∀ t, ι (κ t) = u * ι t * u⁻¹ := fun _ => rfl
    have := yt_le_comap_funLeft (Subgroup.le_normalizer (cG.1 ⟨u, rfl⟩)) (κ := κ) (((hasMultiplier_conj_one u.1).1.comp continuous_subtype_val).subtype_mk _) (fun _ => rfl) y
    rw [show (χ.comp ι).comp κ = χ.comp ι from MonoidHom.ext fun t => character_apply_conj χ u (ι t)] at this
    convert add_mem (mem_comap.1 this) (smul_mem _ (∑ ζ, b ζ u - a) (coboundaries_le_vertexKilledCocycles (ψ := χ.comp ι) (k.comp o) (sub_one_mem_bc (χ.comp ι)))) using 1
    ext t
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, LinearMap.funLeft_apply, e, κ1, cocycle_apply_conj (m _), character_apply_conj, v, MonoidHom.comp_apply,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have r : ∀ ζ, b ζ ∘ ι ∈ VertexKilledCocycles G O (χ.comp ι) := fun ζ => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun f w => by
    refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom U ℂ_[p]).comp (fun ζ : charactersTrivialOnSubgroup p h.2.1 => χ * ζ.1) fun s t e => Subtype.ext ?_) (fun ζ => f (b ζ ∘ ι)) (funext fun t => ?_) ζ
    · simpa only [← mul_assoc, inverseChar_mul_self, one_mul] using congrArg (inverseCharacterHom χ * ·) e
    · simpa [mul_comm] using (mem_dualAnnihilator _).1 w _ (s t)
  have q : ∀ ζ, b ζ ∈ VertexKilledCocycles G U (χ * ζ.1) := fun ζ => mem_vertexKilledCocycles_iff_forall_vertex.2 ⟨m ζ, fun F w => by
    obtain ⟨x, x1, x2⟩ := nt F w
    obtain ⟨-, s, l⟩ := mem_restrictionKernel_iff.1 ((mem_vertexKilledCocycles_iff_forall_vertex.1 (r ζ)).2 F w)
    refine mem_restrictionKernel_iff.2 ⟨m ζ, s, fun u u1 => mul_right_cancel₀ (sub_ne_zero.2 x2) ?_⟩
    have e1 : b ζ (u * ι x * u⁻¹) = s * (χ (u * ι x * u⁻¹) - 1) := l ⟨_, N.conj_mem (ι x) x.2 u⟩ (mul_mem (mul_mem u1 x1) (inv_mem u1))
    have e2 : b ζ (ι x) = s * (χ (ι x) - 1) := l x x1
    rw [cocycle_apply_conj (m ζ), character_apply_conj, v, e2] at e1
    linear_combination -e1⟩
  convert add_mem (mem_sup_right (sum_mem (t := Finset.univ) fun (ζ : charactersTrivialOnSubgroup p h.2.1) _ => comp_inclusion_mem_up h ζ (q ζ))) (mem_sup_left (smul_mem _ a (sub_one_mem_bc (χ.comp ι)))) using 1
  ext u
  simpa using e u
theorem perp_vertexKilledCocycles_le_vertexKilledPerp (k0 : K0) (o : IsOpen (U : Set Y.Q)) (k : Continuous ψ) (nt : ∀ F, IsVertexSubgroup G F → ∃ a : U, a.1 ∈ F ∧ ψ a ≠ 1) {χ} (e : χ * ψ = 1) : pq ψ (VertexKilledCocycles G U χ) ≤ VertexKilledPerp G U ψ := by
  obtain rfl := eq_invCharacter_of_mul_eq_one e
  obtain ⟨d, L⟩ := v4f_l Y o
  have := L.dom
  obtain ⟨D, ss, -⟩ := u_as' sat_idem_and_exists_generic_point_env Y U o
  have dd : ∀ ψ : Pt p U, Continuous ψ → ∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → pq ψ (pq (invCharacter ψ) W) = W := fun ψ c W a b => let ⟨_, x, _, y⟩ := D ψ c; pq_pq_eq_self y x a b
  have z := coboundaries_le_and_le_cocycles_of_sat_eq (L.st _ (ss (VertexKilledCocycles G U) fun _ => coboundaries_le_vertexKilledCocycles)).2.1 k
  refine (perp_antitone fun c m => mem_vertexKilledCocycles_iff_forall_vertex.2 ⟨(mem_pq_iff₂.1 m).1, fun F v => ?_⟩).trans_eq (dd ψ k _ z.1 z.2)
  have := dd _ (continuous_invCharacter k) (Kf F U _) (coboundaries_le_restrictionKernel_of_continuous (continuous_invCharacter k)) fun _ m => (mem_restrictionKernel_iff.1 m).1
  rw [invCharacter_invCharacter] at this
  obtain ⟨a, a1, a2⟩ := nt F v
  refine this.le (perp_antitone (((k0 p Y F U o).2 ψ _ k (invCharacter_mul_self ψ) fun l => a2 (l a1)).2.trans (sat_le_sat_of_th_le (Th_of_forall_continuous fun χ _ => iInf₂_mono fun ω _ => perp_antitone ?_) ψ)) m)
  exact sat_le_sat_of_th_le (Th_of_forall_continuous fun χ _ _ m => (mem_vertexKilledCocycles_iff_forall_vertex.1 m).2 F v) ω
theorem generic_restriction_vertexKilledPerp_le (k0 : K0) (cG : IsCompactOverInner G) (fc : HasFinitelyManyVertexClasses G) (h : IsOpenAbelianQuotient O U) (n : ∀ F, IsVertexSubgroup G F → PairingNonvanishingOn F U) : HoldsOffThinSet fun ψ => up h.2.1 (VertexKilledPerp G U) ψ ≤ VertexKilledPerp G O (ψ.comp (Subgroup.inclusion h.2.1)) := by
  have oU := Subgroup.isOpen_mono h.2.1 h.1
  obtain ⟨d, L⟩ := v4f_l Y oU
  have := L.dom
  obtain ⟨-, s, s', -⟩ := L.st _ ((u_as' sat_idem_and_exists_generic_point_env Y U oU).2.1 (VertexKilledCocycles G U) fun _ => coboundaries_le_vertexKilledCocycles)
  rw [← VertexKilledPerp] at s s'
  have o : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  have nt := generic_exists_mem_vertex_apply_ne_one cG fc h n
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain nt (th_inverseChar L.bf nt)) (th_twist_restrict_ne_one L h (Th_and_of_isDomain s' (th_inverseChar L.bf (generic_saturation_vertexKilledCocycles_eq k0 cG fc oU))))) fun ψ _ c ⟨⟨a, a'⟩, _, b⟩ => ?_
  have c' := continuous_of_mul_eq_one (inverseChar_mul_self ψ) c
  have xz : ∀ χ, VertexKilledCocycles G U χ ≤ ContinuousTwistedCocycles χ := fun _ => inf_le_left
  have dn := vertexKilledCocycles_le_sup_restriction cG h c' a'
  set ι := Subgroup.inclusion h.2.1
  have i : ψ.comp ι * (inverseCharacterHom ψ).comp ι = 1 := by rw [← MonoidHom.mul_comp, mul_comm, inverseChar_mul_self]; rfl
  refine le_trans (iSup₂_le fun ζ z => ?_) ((perp_antitone dn).trans (perp_vertexKilledCocycles_le_vertexKilledPerp (ψ := ψ.comp ι) k0 h.1 (c.comp o) a ((mul_comm _ _).trans i)))
  generalize VertexKilledPerp G U = Z at *
  generalize VertexKilledCocycles G U = X at *
  have cz : Continuous (ψ * ζ) := c.mul (trivialOn_mem_finiteOrderCharacters h ⟨ζ, z⟩).continuous
  have l : ∀ v ∈ Z (ψ * ζ), v ∘ ι ∈ ContinuousTwistedCocycles (ψ.comp ι) := fun v m => mul_trivialOn_comp_inclusion h ψ ⟨ζ, z⟩ ▸ comp_mem_zc_comp o ((coboundaries_le_and_le_cocycles_of_sat_eq s cz).2 m)
  have l' := map_le_iff_le_comap.2 (show Z (ψ * ζ) ≤ (ContinuousTwistedCocycles (ψ.comp ι)).comap (LinearMap.funLeft _ _ ι) from l)
  refine le_orthogonal_symm i l' (sup_le (bc_le_pq i (c'.comp o) l') (iSup₂_le fun ξ x => ?_))
  rintro _ ⟨v, m, rfl⟩
  have cx : Continuous (inverseCharacterHom ψ * ξ) := c'.mul (trivialOn_mem_finiteOrderCharacters h ⟨ξ, x⟩).continuous
  have m' := xz _ m
  refine (mem_pq_iff i).2 ⟨mul_trivialOn_comp_inclusion h _ ⟨ξ, x⟩ ▸ comp_mem_zc_comp o m', ?_⟩
  rintro _ ⟨w, n, rfl⟩
  have n' := (coboundaries_le_and_le_cocycles_of_sat_eq s cz).2 n
  obtain ⟨f, q⟩ : ∃ f, IsCupProductPrimitive₂ (inverseCharacterHom ψ * ξ) (ψ * ζ) v w f := (em _).elim (fun e => ((mem_pq_iff e).1 (((b ⟨ζ, z⟩).1 _ e).le n)).2 v (by
    have := (b ⟨ζ, z⟩).2
    rw [← eq_inverseChar_of_mul_eq_one e] at this
    exact this.ge m)) fun e => L.h2 _ _ cx cz e v m' w n'
  have q := pr_comp₂ o (pr_swap₂ m' n' q)
  rw [mul_trivialOn_comp_inclusion h ψ ⟨ζ, z⟩, mul_trivialOn_comp_inclusion h _ ⟨ξ, x⟩] at q
  exact ⟨_, q⟩
theorem comp_mem_vertexKilledPerp (u : IsOpen (U : Set Y.Q)) {g} (n : g ∈ G) {k k' : U →* U} (o : Continuous k) (o' : Continuous k') (e : ∀ y, k (k' y) = y) (e' : ∀ y, k' (k y) = y) (r : ∀ y, (k' y).1 = g y)
    (m : c ∈ VertexKilledPerp G U ψ) : c ∘ k ∈ VertexKilledPerp G U (ψ.comp k) := by
  obtain ⟨_, L⟩ := v4f_l Y u
  have a : ∀ ψ : Pt p U, ∀ c ∈ VertexKilledCocycles G U ψ, c ∘ k' ∈ VertexKilledCocycles G U (ψ.comp k') := fun _ _ m => mem_comap.1 (yt_le_comap_funLeft (Subgroup.le_normalizer n) o' r m)
  rw [VertexKilledPerp] at m ⊢
  exact comp_mem_orthogonalFamily L.bf o o' e e' (fun ψ _ => comp_mem_saturation_of_stable L.bf o' o e' e a ψ) m
theorem v4f_holds (k0 : K0) (B : V4B) : V4F := by
  intro p _ Y G cG inf fo nr U₀ c₀ fc pn
  have ke := deepGroupProperties_holds
  unfold VirtuallySolubleAction.DeepGroupProperties VirtuallySolubleAction.ForAllGroupsAndSublayers VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at ke
  replace ke := v4_in ke Y U₀ le_rfl c₀
  refine ⟨fun U l o k ⟨_, ⟨q, n, rfl⟩, e⟩ ψ _ c => ?_, fun U l o => ⟨?_, fun O h => generic_restriction_vertexKilledPerp_le k0 cG fc h fun F v => B p Y G cG inf fo nr F U₀ U v o l (pn F v)⟩⟩
  · let k' : U →* U := ((conj q⁻¹).toMonoidHom.comp U.subtype).codRestrict U fun y => by simpa using inv_conj_mem_of_conj_mem_open o (fun y m => (show (k ⟨y, m⟩ : Y.Q) = q * y * q⁻¹ from e ⟨y, m⟩) ▸ (k ⟨y, m⟩).2) y y.2
    have e' : ∀ y, (k' y : Y.Q) = q⁻¹ * y * q⁻¹⁻¹ := fun _ => rfl
    replace e : ∀ y, (k y : Y.Q) = q * y * q⁻¹ := e
    exact comp_mem_vertexKilledPerp o (cG.1 ⟨q⁻¹, rfl⟩) (k' := k') (continuous_induced_rng.2 (Continuous.congr (by fun_prop) fun y => (e y).symm)) (continuous_induced_rng.2 (Continuous.congr (by fun_prop) fun y => (e' y).symm))
      (fun y => Subtype.ext (by rw [e, e']; group)) (fun y => Subtype.ext (by rw [e', e]; group)) e'
  obtain ⟨d, L⟩ := v4f_l Y o
  have s := (L.st _ ((u_as' sat_idem_and_exists_generic_point_env Y U o).2.1 (VertexKilledCocycles G U) fun _ => coboundaries_le_vertexKilledCocycles)).2.1
  obtain ⟨O', k, c'⟩ := exists_cr_le_of_sf (proP_surfaceGroup Y) Y.sf o
  refine ⟨s, O', 0, c', fun O₁ k₁ n₁ _ c₁ ψ cψ => ?_⟩
  obtain ⟨j, -, v⟩ := (ke U l o).2 O₁ (k₁.trans k) c₁
  obtain ⟨ρ, e, v⟩ := v (dr (HomologyTrivialStabilizer p (In Y) O₁) n₁) ((Subgroup.map_subtype_le _).trans j)
  rw [e]
  refine ⟨le_sup_left, (coboundaries_le_and_le_cocycles_of_sat_eq s cψ).2, ?_⟩
  rintro _ ⟨k, rfl⟩ w m
  have f : ψ.comp (ρ k).toMonoidHom = ψ := MonoidHom.ext ((v k).2.2 ψ cψ)
  exact f ▸ comp_mem_vertexKilledPerp o (cG.1 (Subgroup.map_subtype_le _ k⁻¹.2).1) (k := (ρ k).toMonoidHom) (k' := (ρ k⁻¹).toMonoidHom) (v k).1 (v k⁻¹).1 (by simp) (by simp) (v k⁻¹).2.1 m
end ProPGrothendieck.SO.U
