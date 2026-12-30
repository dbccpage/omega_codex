import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.SeparatingCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Main

namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem monoidHom_ext_of_isOpen_ker_of_dense {d : ℕ} (x : Fin d → E)
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup E) : Set E))
    {Q : Type} [Group Q] (α β : E →* Q) (hα : IsOpen (α.ker : Set E))
    (hβ : IsOpen (β.ker : Set E)) (h : ∀ i, α (x i) = β (x i)) : α = β := by
  let S : Subgroup E := MonoidHom.eqLocus α β
  have hSo : IsOpen (S : Set E) := by
    apply Subgroup.isOpen_mono (H₁ := α.ker ⊓ β.ker)
    · intro g hg
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg
      show α g = β g
      rw [hg.1, hg.2]
    · exact hα.inter hβ
  have hSc : IsClosed (S : Set E) := Subgroup.isClosed_of_isOpen S hSo
  have hle : Subgroup.closure (Set.range x) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hall : ∀ g, g ∈ S := by
    intro g
    have h1 : closure ((Subgroup.closure (Set.range x) : Subgroup E) : Set E) ⊆ (S : Set E) :=
      closure_minimal hle hSc
    rw [hx.closure_eq] at h1
    exact h1 (Set.mem_univ g)
  ext g
  exact hall g

theorem continuous_hom_ext_of_dense_generators {d : ℕ} (x : Fin d → E)
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup E) : Set E))
    {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] (α β : E →* Q) (hα : Continuous α)
    (hβ : Continuous β) (h : ∀ i, α (x i) = β (x i)) : α = β := by
  let S : Subgroup E := MonoidHom.eqLocus α β
  have hSc : IsClosed (S : Set E) := isClosed_eq hα hβ
  have hle : Subgroup.closure (Set.range x) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hall : ∀ g, g ∈ S := by
    intro g
    have h1 : closure ((Subgroup.closure (Set.range x) : Subgroup E) : Set E) ⊆ (S : Set E) :=
      closure_minimal hle hSc
    rw [hx.closure_eq] at h1
    exact h1 (Set.mem_univ g)
  ext g
  exact hall g

theorem eq_one_of_mem_forall_openNormalSubgroup {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (q : P)
    (h : ∀ N : OpenNormalSubgroup P, q ∈ N.toSubgroup) : q = 1 := by
  by_contra hq
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := q)) (by simpa [eq_comm] using hq)
  exact hH (h H) rfl

theorem exists_continuous_lift_of_surjective_proL {l : ℕ} (hl : l.Prime) {P : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (hP : CgProL l P) {d : ℕ} (x : Fin d → E) (hx : CgFreeOn l x)
    {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] (ρ : P →* Q)
    (hρ : Function.Surjective ρ) (hρc : Continuous ρ) (ψ : E →* Q) (hψ : Continuous ψ) :
    ∃ φ : E →* P, Continuous φ ∧ ∀ e, ρ (φ e) = ψ e := by
  classical
  haveI := Fact.mk hl
  choose p hp using fun i => hρ (ψ (x i))
  have key : ∀ N : OpenNormalSubgroup P, ∃ φ : E →* P ⧸ N.toSubgroup,
      IsOpen (φ.ker : Set E) ∧ ∀ i, φ (x i) = (p i : P ⧸ N.toSubgroup) := by
    intro N
    obtain ⟨k, hk⟩ := hP N.toSubgroup inferInstance N.isOpen'
    haveI : N.toSubgroup.FiniteIndex := ⟨by rw [hk]; exact pow_ne_zero _ hl.ne_zero⟩
    haveI : Finite (P ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    have hpg : IsPGroup l (P ⧸ N.toSubgroup) := IsPGroup.of_card (n := k) (by
      rw [← hk]; rfl)
    exact hx.2 _ hpg _
  choose φN hφNo hφNx using key
  have hred : ∀ (N N' : OpenNormalSubgroup P) (hle : N.toSubgroup ≤ N'.toSubgroup),
      (QuotientGroup.map _ _ (MonoidHom.id P) hle).comp (φN N) = φN N' := by
    intro N N' hle
    apply monoidHom_ext_of_isOpen_ker_of_dense x hx.1
    · apply Subgroup.isOpen_mono (H₁ := (φN N).ker)
      · intro g hg
        simp only [MonoidHom.mem_ker] at hg ⊢
        simp [hg]
      · exact hφNo N
    · exact hφNo N'
    · intro i
      rw [MonoidHom.comp_apply, hφNx, hφNx]; rfl
  let C : OpenNormalSubgroup P → E → Set P := fun N e => {q | (q : P ⧸ N.toSubgroup) = φN N e}
  haveI : Nonempty (OpenNormalSubgroup P) :=
    ⟨{ toSubgroup := ⊤, isOpen' := isOpen_univ, isNormal' := inferInstance }⟩
  have hCne : ∀ e, (⋂ N, C N e).Nonempty := by
    intro e
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · intro N₁ N₂
      let N₃ : OpenNormalSubgroup P :=
        { toSubgroup := N₁.toSubgroup ⊓ N₂.toSubgroup
          isOpen' := N₁.isOpen'.inter N₂.isOpen'
          isNormal' := inferInstance }
      refine ⟨N₃, ?_, ?_⟩
      · intro q hq
        have := congrArg (fun f => f e) (hred N₃ N₁ inf_le_left)
        simp only [MonoidHom.comp_apply] at this
        show (q : P ⧸ N₁.toSubgroup) = φN N₁ e
        rw [← this, ← hq]; rfl
      · intro q hq
        have := congrArg (fun f => f e) (hred N₃ N₂ inf_le_right)
        simp only [MonoidHom.comp_apply] at this
        show (q : P ⧸ N₂.toSubgroup) = φN N₂ e
        rw [← this, ← hq]; rfl
    · intro N
      obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (φN N e)
      exact ⟨q, hq⟩
    · intro N
      apply IsClosed.isCompact
      obtain ⟨q0, hq0⟩ := QuotientGroup.mk_surjective (φN N e)
      have : C N e = (fun q => q0⁻¹ * q) ⁻¹' (N.toSubgroup : Set P) := by
        ext q
        simp only [C, Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe]
        rw [← hq0, eq_comm, QuotientGroup.eq]
      rw [this]
      exact (Subgroup.isClosed_of_isOpen _ N.isOpen').preimage (continuous_const.mul continuous_id)
    · intro N
      obtain ⟨q0, hq0⟩ := QuotientGroup.mk_surjective (φN N e)
      have : C N e = (fun q => q0⁻¹ * q) ⁻¹' (N.toSubgroup : Set P) := by
        ext q
        simp only [C, Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe]
        rw [← hq0, eq_comm, QuotientGroup.eq]
      rw [this]
      exact (Subgroup.isClosed_of_isOpen _ N.isOpen').preimage (continuous_const.mul continuous_id)
  have huniq : ∀ e (q q' : P), (∀ N, (q : P ⧸ N.toSubgroup) = φN N e) →
      (∀ N, (q' : P ⧸ N.toSubgroup) = φN N e) → q = q' := by
    intro e q q' hq hq'
    have h1 : q⁻¹ * q' = 1 := eq_one_of_mem_forall_openNormalSubgroup _ (fun N => by
      rw [← QuotientGroup.eq, hq N, hq' N])
    exact inv_mul_eq_one.1 h1
  let val : E → P := fun e => (hCne e).some
  have hval : ∀ e N, (val e : P ⧸ N.toSubgroup) = φN N e := fun e N =>
    Set.mem_iInter.1 (hCne e).some_mem N
  let φ : E →* P := MonoidHom.mk' val (fun a b => by
    apply huniq (a * b)
    · exact hval (a * b)
    · intro N
      rw [QuotientGroup.mk_mul, hval, hval, map_mul])
  have hφ : ∀ e N, (φ e : P ⧸ N.toSubgroup) = φN N e := hval
  have hφc : Continuous φ := by
    apply continuous_of_continuousAt_one φ
    rw [ContinuousAt, map_one]
    intro U hU
    obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.1 hU
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo h1V
    rw [Filter.mem_map]
    apply Filter.mem_of_superset ((hφNo H).mem_nhds (map_one (φN H)))
    intro e he
    simp only [SetLike.mem_coe, MonoidHom.mem_ker] at he
    have : (φ e : P ⧸ H.toSubgroup) = 1 := by rw [hφ, he]
    exact hVU (hH ((QuotientGroup.eq_one_iff _).1 this))
  have hφx : ∀ i, φ (x i) = p i := fun i =>
    huniq (x i) _ _ (hφ (x i)) (fun N => (hφNx N i).symm)
  refine ⟨φ, hφc, fun e => ?_⟩
  have := continuous_hom_ext_of_dense_generators x hx.1 (ρ.comp φ) ψ (hρc.comp hφc) hψ (fun i => by
    simp [hφx, hp])
  exact congrArg (fun f => f e) this

end

section
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
  [TotallyDisconnectedSpace E']

theorem totallyDisconnectedSpace_quotient_closed_normal (K : Subgroup E') [K.Normal] (hK : IsClosed (K : Set E')) :
    TotallyDisconnectedSpace (E' ⧸ K) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, ?_⟩
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H g =>
    by_contra hne
    have hg : g ∉ K := fun h => hne ((QuotientGroup.eq_one_iff g).2 h)
    have hJ := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := E') ⟨K, hK⟩
    have hg' : g ∉ sInf {N : Subgroup E' | IsOpen (N : Set E') ∧ K ≤ N} := by
      intro h; apply hg
      have hJ' : K = sInf {N : Subgroup E' | IsOpen (N : Set E') ∧ K ≤ N} := hJ
      rw [hJ']; exact h
    rw [Subgroup.mem_sInf] at hg'
    simp only [not_forall] at hg'
    obtain ⟨N, ⟨hNo, hJN⟩, hgN⟩ := hg'
    let N' : Subgroup (E' ⧸ K) := N.map (QuotientGroup.mk' K)
    have hN'o : IsOpen (N' : Set (E' ⧸ K)) := by
      simp only [N', Subgroup.coe_map, QuotientGroup.coe_mk']
      exact QuotientGroup.isOpenMap_coe _ hNo
    have hcl : IsClopen (N' : Set (E' ⧸ K)) := ⟨Subgroup.isClosed_of_isOpen _ hN'o, hN'o⟩
    have hsub := hcl.connectedComponent_subset (x := (1 : E' ⧸ K)) N'.one_mem
    obtain ⟨n, hn, hne'⟩ := Subgroup.mem_map.1 (hsub hq)
    apply hgN
    have h2 : n⁻¹ * g ∈ K := (QuotientGroup.eq).1 hne'
    have h3 : n⁻¹ * g ∈ N := hJN h2
    simpa using N.mul_mem hn h3

theorem cgProL_quotient {l : ℕ} (hE' : CgProL l E') (K : Subgroup E') [K.Normal] :
    CgProL l (E' ⧸ K) := by
  intro N hN hNo
  have hc : IsOpen ((N.comap (QuotientGroup.mk' K)) : Set E') :=
    hNo.preimage continuous_quot_mk
  obtain ⟨k, hk⟩ := hE' (N.comap (QuotientGroup.mk' K)) (Subgroup.normal_comap _) hc
  refine ⟨k, ?_⟩
  rw [← hk, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)]

theorem exists_continuous_lift_to_quotient {l : ℕ} (hl : l.Prime) (D : SdDatum l) (hfr : freeRankFormulaByCharacters D)
    (hE' : CgProL l E') (K : Subgroup E') [K.Normal] (hK : IsClosed (K : Set E'))
    {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] (ρ : E' ⧸ K →* Q)
    (hρ : Function.Surjective ρ) (hρc : Continuous ρ) (ψ : D.E →* Q) (hψ : Continuous ψ) :
    ∃ φ : D.E →* E' ⧸ K, Continuous φ ∧ ∀ e, ρ (φ e) = ψ e := by
  haveI := Fact.mk hl
  haveI : IsClosed (K : Set E') := hK
  haveI := totallyDisconnectedSpace_quotient_closed_normal K hK
  obtain ⟨d, hd1, hd, hH⟩ := hfr
  obtain ⟨x, hx⟩ := exists_elements_separating_characters (G := D.E) hd
  have hfree : CgFreeOn l x := freeOfSchreierCount_holds l D.E d hl D.proL hd1 hd hH x hx
  exact exists_continuous_lift_of_surjective_proL hl (cgProL_quotient hE' K) x hfree ρ hρ hρc ψ hψ

end

end G
end PadicSections
