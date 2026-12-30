import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.RelatorDerivativeStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.PointDuality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.NonvanishingPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.PointDuality

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.U Module Submodule Matrix
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
theorem exists_relation_lift_of_rank_eq {A C J : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field C] [Fintype J] (e e' : A →+* C) (W : Submodule A (Option J → A)) (g : ∀ d ≠ 0, e' d ≠ 0)
    (h : finrank C (vs e' W) ≤ finrank C ((vs e W).map (LinearMap.funLeft C C some))) : ∃ K : Submodule A (Option J → A), (∀ s ∈ K, ∀ f : A →+* C, ∀ w ∈ vs f W, w ⬝ᵥ (f ∘ s) = 0) ∧
    (∀ y, (∀ w ∈ vs e W, w ⬝ᵥ y = 0) → y ∈ vs e K) ∧ ∃ s ∈ K, e (s none) ≠ 0 := by
  obtain ⟨I, T, T', t⟩ := exists_map_ker_eq_orthogonal_specialise C (fun i j : Option J => if i = j then (1 : A) else 0) id W
  have b (f : A →+* C) (v c : Option J → C) : matrixBilinForm (fun i j : Option J => f (if i = j then (1 : A) else 0)) id v c = v ⬝ᵥ c := by simp [matrixBilinForm, dotProduct, apply_ite f, -Fintype.sum_option]
  have tp (f : A →+* C) : vs f (⊤ : Submodule A (Option J → A)) = ⊤ := eq_top_iff.2 fun v _ => by
    rw [pi_eq_sum_univ v]
    refine sum_mem fun i _ => smul_mem _ _ ?_
    convert comp_mem_valueSpan f (W := ⊤) (s := fun j => if i = j then 1 else 0) trivial using 1
    ext; simp [apply_ite f]
  have dm (f : A →+* C) : finrank C (vs f ((⊤ : Submodule A _).map T)) = finrank C (vs f W) := by
    have i := finrank_map_add_finrank_inf_ker₂ ⊤ (T' f)
    have j := finrank_orthogonal_add_finrank (matrixBilinForm (fun i j : Option J => f (if i = j then (1 : A) else 0)) id) (W := vs f W) (Z := ⊤) (B := ⊥) (P := ⊤ ⊓ LinearMap.ker (T' f)) bot_le le_top
      (fun v _ => ⟨by rintro rfl; simp, fun o => funext fun i => by simpa using (b ..).symm.trans (o (Pi.single i 1) trivial)⟩) fun c _ => by rw [top_inf_eq, (t f).2.1]
    rw [← (t f).2.2.1, tp]
    rw [finrank_bot] at j
    omega
  have P : (Ideal.span {(0 : A)}).IsPrime := by simpa using Ideal.isPrime_bot
  obtain ⟨d, n, k⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P ((⊤ : Submodule A _).map T) (.inl rfl)
  replace k := k e' (g d (by simpa using n))
  obtain ⟨i, j⟩ := vs_inf_ker_le_of_rank_eq e T (T' e) ⊤ fun s _ => (t e).1 s
  have l := finrank_map_add_finrank_inf_ker₂ (vs e W) (LinearMap.funLeft C C some)
  rw [dm] at i j k
  have u : ∀ y, (∀ w ∈ vs e W, w ⬝ᵥ y = 0) → y ∈ vs e (⊤ ⊓ LinearMap.ker T) := fun y o => j (by omega) ⟨(tp e).ge trivial, ((t e).2.1 y).2 fun v m => (b ..).trans (o v m)⟩
  refine ⟨⊤ ⊓ LinearMap.ker T, fun s m f w o => (b ..).symm.trans (((t f).2.1 _).1 ((t f).2.2.2 s m.2) w o), u, by_contra fun o => ?_⟩
  obtain ⟨φ, a, c⟩ := exists_dual_map_eq_bot_of_notMem (p := vs e W) (x := fun j => if none = j then 1 else 0) (fun m => by
    simpa using congrFun ((finrank_eq_zero.1 (by omega) : vs e W ⊓ LinearMap.ker (LinearMap.funLeft C C some) = ⊥).le ⟨m, funext fun _ => by simp [LinearMap.funLeft_apply]⟩) none) inferInstance
  refine a (LinearMap.mem_ker.1 ((span_le (p := LinearMap.ker (LinearMap.proj none : (Option J → C) →ₗ[C] C))).2 ?_ (u (fun i => φ fun j => if i = j then 1 else 0) fun w m => ?_)) :)
  · rintro _ ⟨s, m, rfl⟩
    exact by_contra fun q => o ⟨s, m, q⟩
  · exact (φ.pi_apply_eq_sum_univ w).symm.trans (c.le (mem_map_of_mem m))
section
variable {R B I J V : Type} [CommRing R] [CommRing B] [Fintype I] (a : I → R) (x : I → V) (k : J → V)
def valuesAndFormMap : (V → R) →ₗ[R] Option J → R := .pi fun o => o.elim (-∑ i, a i • .proj (x i)) fun j => .proj (k j)
theorem valuesAndFormMap_comp_ringHom (e : R →+* B) (s) : valuesAndFormMap (e ∘ a) x k (e ∘ s) = e ∘ valuesAndFormMap a x k s := funext fun o => by cases o <;> simp [valuesAndFormMap]
theorem valuesAndFormMap_dotProduct [Fintype J] (c y) : valuesAndFormMap a x k c ⬝ᵥ y = ∑ j, y (some j) * c (k j) - y none * ∑ i, a i * c (x i) := by
  simp [valuesAndFormMap, dotProduct, mul_comm, sub_eq_neg_add]
end
theorem exists_radical_of_persistent_family (pe : RisingFamiliesPersist) : VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G W => ∀ (M : ∀ U : Subgroup Q, Fa p U) m, IsPersistentOfRank G W M m → ∃ W' ≤ W, IsOpenCharacteristicSubgroup W' ∧ ∃ (X : ∀ U : Subgroup Q, Fa p U) (n : ℕ), IsPersistentOfRank G W' X n ∧ ∀ U ≤ W', IsOpen (U : Set Q) →
    X U ≤ M U ⊓ pp (M U) ∧ HoldsOffThinSet fun ψ => M U ψ ⊓ pp (M U) ψ ≤ X U ψ := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₂ h8 c2 M m pm
  replace pe := fun U => pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  have gd := eventually_eq_restricted_commutator p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₂ h8 c2
  obtain ⟨r, en⟩ := sat_inf_sup_and_double_dual_env p Q g a b G₀ h1 h2 h3 h4 h5
  have ss := fun U o => (sat_idem_and_exists_generic_point_env p Q g a b G₀ h1 h2 h3 h4 h5 U o).2.1
  have L := exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) p Q g a b G₀ h1 h2 h3 h4 h5
  generalize κ.range = G at *
  obtain ⟨m', pm'⟩ := ((pe U₂ c2 M).2 m pm).1
  obtain ⟨U₃, u3, c3, w, pw⟩ := (pe U₂ c2 _).1 (isRisingFamily_saturation (F := fun U => M U ⊔ pp (M U)) (fun U l o k u ψ c => (sup_le (fun d v => mem_sup_left (pm.1.1 U l o k u ψ c d v)) fun d v => mem_sup_right (pm'.1.1 U l o k u ψ c d v) :
      _ ≤ transportFamily k (M U ⊔ pp (M U)) ψ)) fun U l o => by
    obtain ⟨_, -, -, -, -, tr, ks⟩ := en U o
    obtain ⟨r1, s1⟩ := pm.1.2 U l o
    obtain ⟨r2, s2⟩ := pm'.1.2 U l o
    refine ⟨‹_›, tr, ⟨ss U o _ fun ψ c => le_sup_of_le_left (coboundaries_le_and_le_cocycles_of_sat_eq r1.1 c).1, ev_mono₃ (ev_and₂ (gd U l o) (ev_and₂ r1.2 r2.2)) fun N k => stable_sat_of_holdsOffThinSet (isPointPreservingMonoid_of_characterPreserving k.1.1) (Th_of_forall_continuous fun ψ c => stable_sup₂ (k.2.1 ψ c) (k.2.2 ψ c))⟩,
      holdsOffThinSubset_mono (ks _ _ r1.1 r2.1).2.1 fun _ _ _ k => k.2.1, fun O c => holdsOffThinSubset_mono (Th_and_of_isDomain (s1 O c) (s2 O c)) fun ψ _ _ k _ => iSup₂_le fun ζ z => ?_⟩
    rw [Pi.sup_apply, Submodule.map_sup]
    exact sup_le (((le_iSup₂_of_le ζ z le_rfl).trans k.1).trans (((pm.1.2 O (c.2.1.trans l) c.1).1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_left)) _))
      (((le_iSup₂_of_le ζ z le_rfl).trans k.2).trans (((pm'.1.2 O (c.2.1.trans l) c.1).1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_right)) _)))
  obtain ⟨x, px⟩ := ((pe U₃ c3 _).2 w pw).1
  refine ⟨U₃, u3, c3, _, x, px, fun U l o => ?_⟩
  obtain ⟨_, fd, -, t, -, -, ks⟩ := en U o
  obtain ⟨d, L⟩ := L U o
  have r1 := (pm.1.2 U (l.trans u3) o).1
  have r2 := (pm'.1.2 U (l.trans u3) o).1
  have a1 : M U ≤ sat (M U ⊔ pp (M U)) := r1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_left)
  have a2 := (annihilatorFamily_anti (r2.1.ge.trans (i1_sat (M' := M U ⊔ pp (M U)) fun _ _ _ => mem_sup_right))).trans (L.st _ r1.1).1.le
  have r3 := ss U o (M U ⊓ pp (M U)) fun ψ c => le_inf (coboundaries_le_and_le_cocycles_of_sat_eq r1.1 c).1 (coboundaries_le_and_le_cocycles_of_sat_eq r2.1 c).1
  have le : sat (M U ⊓ pp (M U)) ≤ pp (sat (M U ⊔ pp (M U))) := (L.st _ r3).1.ge.trans (annihilatorFamily_anti ((i1_sat fun χ _ _ o => sup_le
    ((L.st _ r1.1).1.ge.trans (annihilatorFamily_anti ((i1_sat (M := M U ⊓ pp (M U)) fun _ _ _ c => c.2).trans r2.1.le))) (annihilatorFamily_anti ((i1_sat (M := M U ⊓ pp (M U)) fun _ _ _ c => c.1).trans r1.1.le)) χ o).trans (L.st _ r3).2.1.le))
  exact ⟨le_inf a2 (annihilatorFamily_anti a1), holdsOffThinSubset_mono (ks _ _ r1.1 r2.1).2.1 fun ψ _ _ k => k.1.ge.trans (le ψ)⟩
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {U O : Subgroup Y.Q}
theorem goodPointExtension_env (o : IsOpen (U : Set Y.Q)) : HasFreeFiniteRankHomology p U ∧ IsNoetherianRing (Br p U) ∧ (∃ d, layerDualityProperties p U d) ∧ (∀ θ, θ = uc p U ∨ θ = inverseCharacterHom (uc p U) → Module.Finite (Br p U) (CocycleSectionsAlongFamily θ) ∧
    ∀ Ψ ψ, ψ = (vl Ψ).toMonoidHom.comp θ → ψ ≠ 1 → ContinuousTwistedCocycles ψ = vs (vl Ψ) (CocycleSectionsAlongFamily θ)) ∧ ∃ (n : ℕ) (x : Fin n ⊕ Fin n → U) (α : U → _ → Br p U), ∀ y (Ψ : ContinuousCharacterPoint p U), ∀ c ∈ ContinuousTwistedCocycles Ψ.1, c y = ∑ i, vl Ψ (α y i) * c (x i) := by
  obtain ⟨h, x, ω, u⟩ := u_as' universalStatement_holds Y U o
  have fv := (u_as' kf_holds Y U U o o).1
  have := (boundedRingNoetherianFactorial_holds p U fv).1
  have kz := fun θ (e : θ = uc p U ∨ θ = inverseCharacterHom (uc p U)) => u_as' sectionsFoxVectorsFibres_holds Y U h x ω U u fv θ (by
    obtain rfl | rfl := e
    exacts [⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩, ⟨Inv.inv, 1, continuous_inv, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩])
  choose α _ k using (kz _ (.inl rfl)).2.1
  refine ⟨fv, this, u_as' (exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds)) Y U o, fun θ e => ⟨finite_of_determined_by_values x _ fun s m z => funext fun y => VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => ?_, fun Ψ ψ q n => (((kz θ e).2.2 Ψ ψ q).2.1 n).1⟩, h, x, α, k⟩
  obtain ⟨α, -, k⟩ := (kz θ e).2.1 y
  simpa [z] using k Ψ _ (vl_comp_mem_cocycles Ψ m)
theorem generic_isNontrivialOnVertices_comp (v4 : HasFinitelyManyVertexClasses G) (h : IsOpenAbelianQuotient O U) (b : ∀ F, IsVertexSubgroup G F → IsLargeOn₂ F U) : HoldsOffThinSet fun ψ : Pt p U => isNontrivialOnVertices G (ψ.comp (jj h)) := by
  obtain ⟨fv, -, ⟨d, L⟩, -⟩ := goodPointExtension_env (Subgroup.isOpen_mono h.2.1 h.1)
  have := (goodPointExtension_env h.1).1.1
  obtain ⟨ψ, g⟩ := exists_generic_point_of_divisor_or_univ fv (.inr rfl)
  have := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  obtain ⟨φ, a, n, k⟩ := e1_go (ψ := ψ.comp (jj h)) v4 h.1 (g.2.1.comp (continuous_jj₃ h)) ⟨(g.2.2 _ (th_twist_restrict_ne_one L h (Th_of_forall_continuous fun _ _ => trivial))).1, fun F v l => by
    obtain ⟨y, m, u, w⟩ := b F v
    obtain ⟨i, n⟩ := exists_apply_pow_ne_one_of_det_ne_zero fv (.inr rfl) g (fun i => (u i).2) w (relIndex_ne_zero_of_isOpen₃ (U := U) h.1)
    exact n (l (x := ⟨_, (O.subgroupOf U).pow_index_mem (y i)⟩) (pow_mem (u i).1 _))⟩
  exact ⟨_, (boundedRingNoetherianFactorial_holds p U fv).2.2.2.2.2 O (jj h) (·.comp (jj h)) 1 one_mem_finiteOrderCharacters_point (continuous_jj₃ h) (fun _ _ => (mul_one _).symm) φ a, ⟨ψ, trivial, g.2.1, n⟩, fun χ _ c => k _ (c.comp (continuous_jj₃ h))⟩
theorem commonKernel_of_nontrivialOnVertices (o : IsOpen (U : Set Y.Q)) (t : HoldsOffThinSet (isNontrivialOnVertices G (U := U))) : HoldsOffThinSet fun ψ => sat (VertexKilledCocycles G U) ψ = VertexKilledCocycles G U ψ := by
  obtain ⟨-, _, ⟨_, L⟩, z, -⟩ := goodPointExtension_env o
  have := L.dom
  obtain ⟨_, z⟩ := z _ (.inl rfl)
  obtain ⟨d, n, k⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) (CocycleSectionsAlongFamily (uc p U)) (e1T G (uc p U))
  refine holdsOffThinSet_saturation_eq (fun _ => e1_by) (W := CocycleSectionsAlongFamily (uc p U) ⊓ LinearMap.ker (e1T G (uc p U))) inf_le_left (holdsOffThinSubset_mono (Th_and_of_isDomain t (th_vl_ne_zero n)) fun ψ _ _ a c => ?_)
  rw [k _ (a.2 c) (e1T G ψ) fun s _ => point_duality_operator_value_comp ⟨ψ, c⟩ s, ← z ⟨ψ, c⟩ ψ rfl a.1.1, cocycles_inf_ker_eq_vertexKilledCocycles a.1, sup_eq_right.2 (e1_by c)]
theorem common_kernel_le_restriction_of_twists_eq (cp : IsCompactOverInner G) (h : IsOpenAbelianQuotient O U) {M : Fa p U} {ψ : Pt p U} (c : Continuous ψ) (g : isNontrivialOnVertices G (ψ.comp (jj h))) (k : ∀ ζ : charactersTrivialOnSubgroup p h.2.1, M (ψ * ζ.1) = VertexKilledCocycles G U (ψ * ζ.1)) : VertexKilledCocycles G O (ψ.comp (jj h)) ≤ up h.2.1 M ψ := by
  refine ((finrank_induced_eq_mul_relIndex_add_one h c g.1).1 _ ⟨e1_by (c.comp (continuous_jj₃ h)), inf_le_left, ?_⟩).trans (iSup₂_mono fun ζ z => map_mono fun v m => ?_)
  · rintro k ⟨_, ⟨q, m, rfl⟩, e⟩ v
    rw [show k = jk h ⟨q, m⟩⁻¹ from funext fun y => Subtype.ext ((e y).trans (by simp [jk]))]
    exact e1_st h cp _
  · have e := mul_trivialOn_comp_inclusion h ψ ⟨ζ, z⟩
    exact (k ⟨ζ, z⟩).ge (e1_dn h m.1 (e.symm ▸ g) (e.symm ▸ m.2))
theorem mem_common_kernel_of_finite_commutators (o : IsOpen (U : Set Y.Q)) {τ' : Finset (Subgroup Y.Q × U)} (a : IsVertexCommutatorSet G τ') : ∃ τ ⊇ τ', IsVertexCommutatorSet G τ ∧ ∀ ψ : Pt p U, Continuous ψ → isNontrivialOnVertices G ψ → ∀ c ∈ ContinuousTwistedCocycles ψ, (∀ t ∈ τ, c t.2 = 0) → c ∈ VertexKilledCocycles G U ψ := by
  obtain ⟨-, _, -, -, n, x, α, k⟩ := goodPointExtension_env o
  obtain ⟨_, ⟨τ, ⟨l, b⟩, rfl⟩, mx⟩ := set_has_maximal_iff_noetherian.2 inferInstance ((fun τ : Finset (Subgroup Y.Q × U) => span (Br p U) ((fun t : Subgroup Y.Q × U => α t.2) '' τ)) '' {τ | τ ⊇ τ' ∧ IsVertexCommutatorSet G τ}) ⟨_, τ', ⟨le_rfl, a⟩, rfl⟩
  refine ⟨τ, l, b, fun ψ s g c z v => (cocycles_inf_ker_eq_vertexKilledCocycles g).le ⟨z, funext fun ⟨⟨F, u, w⟩, i, j, m⟩ => ?_⟩⟩
  have q : α (u * w * u⁻¹ * w⁻¹) ∈ span (Br p U) ((fun t : Subgroup Y.Q × U => α t.2) '' τ) := (eq_of_le_of_not_lt (span_mono (Set.image_mono (Finset.subset_insert (F, u * w * u⁻¹ * w⁻¹) τ))) (mx _ ⟨insert (F, u * w * u⁻¹ * w⁻¹) τ, ⟨l.trans (Finset.subset_insert _ _),
    Finset.forall_mem_insert .. |>.2 ⟨⟨i, mul_mem (mul_mem (mul_mem j m) (inv_mem j)) (inv_mem m), Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top w)⟩, b⟩⟩, rfl⟩)).ge (subset_span ⟨_, Finset.mem_insert_self .., rfl⟩)
  have r : ∀ β ∈ span (Br p U) ((fun t : Subgroup Y.Q × U => α t.2) '' τ), ∑ i, vl ⟨ψ, s⟩ (β i) * c (x i) = 0 := fun β m => by
    induction m using span_induction with
    | mem _ m => obtain ⟨t, m, rfl⟩ := m; exact (k _ ⟨ψ, s⟩ c z).symm.trans (v t m)
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul _ _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]
  have e := (mem_Zc_iff_continuous_cocycle.1 z).2 (u * w * u⁻¹ * w⁻¹) (w * u)
  rw [(k _ ⟨ψ, s⟩ c z).trans (r _ q), show ψ (u * w * u⁻¹ * w⁻¹) = 1 from congrArg Units.val (Abelianization.commutator_subset_ker ψ.toHomUnits (Subgroup.commutator_mem_commutator trivial trivial)),
    show u * w * u⁻¹ * w⁻¹ * (w * u) = u * w by group, (mem_Zc_iff_continuous_cocycle.1 z).2, (mem_Zc_iff_continuous_cocycle.1 z).2] at e
  show (ψ w - 1) * c u - (ψ u - 1) * c w = 0
  linear_combination -e
end ProPGrothendieck.SO.X
