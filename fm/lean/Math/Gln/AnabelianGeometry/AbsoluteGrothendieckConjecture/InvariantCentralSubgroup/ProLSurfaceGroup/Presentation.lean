import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem isLocallyConstant_quotient_mk_of_isOpen₂ (N : Subgroup G) (hN : IsOpen (N : Set G)) :
    IsLocallyConstant (fun v : G => (QuotientGroup.mk v : G ⧸ N)) := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

theorem finite_and_isPGroup_quotient_of_proP₂ [CompactSpace G] (hP : ProP l G) (N : Subgroup G) (hN : IsOpen (N : Set G))
    [hn : N.Normal] : Finite (G ⧸ N) ∧ IsPGroup l (G ⧸ N) := by
  obtain ⟨n, hn'⟩ := hP N hN hn
  exact ⟨Subgroup.quotient_finite_of_isOpen N hN, IsPGroup.of_card (n := n) hn'⟩

theorem exists_open_normal_mul_not_mem_of_isClosed [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {y : G} (hy : y ∉ H) :
    ∃ N : Subgroup G, IsOpen (N : Set G) ∧ N.Normal ∧ ∀ u ∈ N, y * u ∉ H := by
  have hU : IsOpen {u : G | y * u ∉ (H : Set G)} :=
    hH.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : G) ∈ {u : G | y * u ∉ (H : Set G)} := by simpa using hy
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  exact ⟨N.toSubgroup, N.isOpen', N.isNormal', fun u hu => hN hu⟩

theorem closed_subgroup_eq_top_of_pGroup_homs_trivial [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (hP : ProP l G)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (h : ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ t : G →* P, IsLocallyConstant t →
      (∀ x ∈ H, t x = 1) → ∀ x : G, t x = 1) : H = ⊤ := by
  classical
  by_contra hne0
  obtain ⟨y, hy⟩ : ∃ y : G, y ∉ H := by
    by_contra h'
    push Not at h'
    exact hne0 (eq_top_iff.2 fun q _ => h' q)
  obtain ⟨N, hNo, hNn, hN⟩ := exists_open_normal_mul_not_mem_of_isClosed H hH hy
  obtain ⟨hFin, hQ⟩ := finite_and_isPGroup_quotient_of_proP₂ l hP N hNo
  have hne : H.map (QuotientGroup.mk' N) ≠ ⊤ := by
    intro h
    have : (QuotientGroup.mk' N y) ∈ H.map (QuotientGroup.mk' N) := h ▸ Subgroup.mem_top _
    obtain ⟨z, hz, hzy⟩ := this
    have hm : y⁻¹ * z ∈ N := QuotientGroup.eq.1 hzy.symm
    apply hN _ hm
    simpa using hz
  have : Finite (Subgroup (G ⧸ N)) :=
    Finite.of_injective (fun H : Subgroup (G ⧸ N) => (H : Set (G ⧸ N))) SetLike.coe_injective
  obtain ⟨K, hK, hGK⟩ := (eq_top_or_exists_le_coatom (H.map (QuotientGroup.mk' N))).resolve_left hne
  have := hQ.isNilpotent
  have hKn : K.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom K Group.normalizerCondition_of_isNilpotent hK
  have key := h ((G ⧸ N) ⧸ K) (hQ.to_quotient K)
    ((QuotientGroup.mk' K).comp (QuotientGroup.mk' N))
    ((isLocallyConstant_quotient_mk_of_isOpen₂ N hNo).comp (fun q : G ⧸ N => (QuotientGroup.mk q : (G ⧸ N) ⧸ K)))
    (fun x hx => (QuotientGroup.eq_one_iff _).2 (hGK ⟨x, hx, rfl⟩))
  apply hK.1
  refine eq_top_iff.2 fun q _ => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact (QuotientGroup.eq_one_iff _).1 (key x)

theorem closed_subgroup_eq_top_of_surface_generators_mem [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (hP : ProP l G)
    {g : ℕ} {a b : Fin g → (⊤ : Subgroup G)} (hS : SurfSys l ⊤ g a b) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (ha : ∀ i : Fin g, (a i : G) ∈ H) (hb : ∀ i : Fin g, (b i : G) ∈ H) :
    H = ⊤ := by
  refine closed_subgroup_eq_top_of_pGroup_homs_trivial l hP H hH fun P _ _ hQ t ht h1 x => ?_
  obtain ⟨t0, -, hu⟩ := hS.2.2 P hQ (fun _ => 1) (fun _ => 1) (by simp)
  have e1 := hu (t.comp (⊤ : Subgroup G).subtype)
    ⟨ht.comp_continuous continuous_subtype_val, fun i => h1 _ (ha i), fun i => h1 _ (hb i)⟩
  have e2 := hu 1 ⟨IsLocallyConstant.const 1, fun _ => rfl, fun _ => rfl⟩
  have := DFunLike.congr_fun (e1.trans e2.symm) ⟨x, Subgroup.mem_top x⟩
  simpa using this

theorem tfg_of_proP_surf [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (hP : ProP l G)
    (hS : Surf l (⊤ : Subgroup G)) : Tfg G := by
  obtain ⟨g, a, b, hS⟩ := hS
  refine ⟨Set.range (fun i : Fin g => (a i : G)) ∪ Set.range (fun i : Fin g => (b i : G)),
    (Set.finite_range _).union (Set.finite_range _), ?_⟩
  refine closed_subgroup_eq_top_of_surface_generators_mem l hP hS _ (Subgroup.isClosed_topologicalClosure _) (fun i => ?_) (fun i => ?_)
  · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
  · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))

theorem exists_locallyConstant_hom_of_surface_system {g : ℕ} {a b : Fin g → (⊤ : Subgroup G)} (hS : SurfSys l ⊤ g a b)
    (P : Type) [Group P] [Finite P] (hQ : IsPGroup l P) (α β : Fin g → P)
    (hr : (List.ofFn fun i : Fin g => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1) :
    ∃ t : G →* P, IsLocallyConstant t ∧ (∀ i : Fin g, t (a i) = α i) ∧ ∀ i : Fin g, t (b i) = β i := by
  obtain ⟨t, ⟨h1, h2, h3⟩, -⟩ := hS.2.2 P hQ α β hr
  refine ⟨t.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom, ?_, h2, h3⟩
  exact h1.comp_continuous (f := fun x : G => (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup G)))
    (continuous_id.subtype_mk _)

def surfaceRelator₂ (m : ℕ) : FreeGroup (Fin m ⊕ Fin m) :=
  (List.ofFn fun i : Fin m => FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
    (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod

theorem surfaceRelator_mem_commutator (m : ℕ) : surfaceRelator₂ m ∈ commutator (FreeGroup (Fin m ⊕ Fin m)) := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem lift_surfaceRelator (m : ℕ) {P : Type} [Group P] (ξ : Fin m ⊕ Fin m → P) :
    FreeGroup.lift ξ (surfaceRelator₂ m) = (List.ofFn fun i : Fin m => ξ (Sum.inl i) * ξ (Sum.inr i) *
      (ξ (Sum.inl i))⁻¹ * (ξ (Sum.inr i))⁻¹).prod := by
  rw [surfaceRelator₂, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp

theorem surfaceGroupHnnPresentation_holds : SurfaceGroupHnnPresentation l := by
  intro G _ _ _ _ _ _ hP hS
  obtain ⟨g, a, b, hS⟩ := hS
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, g = m + 1 := ⟨g - 1, by have := hS.1; omega⟩
  refine ⟨Fin m ⊕ Fin m, inferInstance, a 0, b 0,
    Sum.elim (fun i => (a i.succ : G)) (fun i => (b i.succ : G)), (surfaceRelator₂ m)⁻¹,
    inv_mem (surfaceRelator_mem_commutator m), ?_, ?_, ?_⟩
  · have h := congrArg (⊤ : Subgroup G).subtype hS.2.1
    rw [map_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons, map_one] at h
    rw [map_inv, lift_surfaceRelator]
    have h2 := eq_inv_of_mul_eq_one_left h
    rw [← mul_inv_eq_iff_eq_mul]
    exact h2
  · refine closed_subgroup_eq_top_of_surface_generators_mem l hP hS _ (Subgroup.isClosed_topologicalClosure _) (fun i => ?_) (fun i => ?_)
    · refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ?_)
      refine Fin.cases (Or.inl (Or.inl rfl)) (fun j => Or.inr ⟨Sum.inl j, rfl⟩) i
    · refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ?_)
      refine Fin.cases (Or.inl (Or.inr rfl)) (fun j => Or.inr ⟨Sum.inr j, rfl⟩) i
  · intro P _ _ hQ α β ξ hr
    obtain ⟨t, h1, h2, h3⟩ := exists_locallyConstant_hom_of_surface_system l hS P hQ (Fin.cons α fun j => ξ (Sum.inl j))
      (Fin.cons β fun j => ξ (Sum.inr j)) (by
        rw [List.ofFn_succ, List.prod_cons]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hr, map_inv, lift_surfaceRelator]
        group)
    refine ⟨t, h1, h2 0, h3 0, fun i => ?_⟩
    rcases i with i | i
    · exact h2 i.succ
    · exact h3 i.succ

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
