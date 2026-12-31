import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology Filter

variable {p : ℕ} [Fact p.Prime]

section

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [T2Space P] [TotallyDisconnectedSpace P]

theorem eq_one_of_forall_mem_openNormalSubgroup {u : P} (hu : ∀ N : OpenNormalSubgroup P, u ∈ (N : Subgroup P)) : u = 1 := by
  by_contra h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := u)) (Set.mem_compl_singleton_iff.2 (Ne.symm h))
  exact (hN (hu N)) rfl

theorem eq_of_forall_openNormalSubgroup_quotient_eq {u w : P}
    (h : ∀ N : OpenNormalSubgroup P, (u : P ⧸ (N : Subgroup P)) = (w : P ⧸ (N : Subgroup P))) :
    u = w := by
  have := eq_one_of_forall_mem_openNormalSubgroup (u := u⁻¹ * w) (fun N => QuotientGroup.eq.1 (h N))
  exact inv_mul_eq_one.1 this

theorem isLocallyConstant_quotient_mk_of_continuous {X : Type} [TopologicalSpace X] (N : OpenNormalSubgroup P) {f : X → P}
    (hf : Continuous f) :
    IsLocallyConstant (fun x => (f x : P ⧸ (N : Subgroup P))) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
  have hNo : IsOpen ((N : Subgroup P) : Set P) := N.toOpenSubgroup.isOpen'
  have : (fun x => (f x : P ⧸ (N : Subgroup P))) ⁻¹' {(u : P ⧸ (N : Subgroup P))} =
      (fun x => (f x)⁻¹ * u) ⁻¹' ((N : Subgroup P) : Set P) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
    exact QuotientGroup.eq
  rw [this]
  exact hNo.preimage (hf.inv.mul continuous_const)

theorem existsUnique_continuous_hom_proP_of_freeBasis {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hV : IsFreeProPBasis p V d g)
    (hP : ∀ N : Subgroup P, IsOpen (N : Set P) → N.Normal → ∃ k : ℕ, N.index = p ^ k)
    (a : Fin d → P) : ∃! f : V →* P, Continuous f ∧ ∀ i, f (g i) = a i := by
  classical
  have hQ : ∀ N : OpenNormalSubgroup P,
      Finite (P ⧸ (N : Subgroup P)) ∧ IsPGroup p (P ⧸ (N : Subgroup P)) := by
    intro N
    have hNo : IsOpen ((N : Subgroup P) : Set P) := N.toOpenSubgroup.isOpen'
    obtain ⟨k, hk⟩ := hP N hNo inferInstance
    have hc : Nat.card (P ⧸ (N : Subgroup P)) = p ^ k := hk
    exact ⟨Subgroup.quotient_finite_of_isOpen _ hNo, IsPGroup.of_card hc⟩
  have hU : ∀ N : OpenNormalSubgroup P, ∃! f : V →* P ⧸ (N : Subgroup P),
      IsLocallyConstant f ∧ ∀ i, f (g i) = ((a i : P) : P ⧸ (N : Subgroup P)) := fun N =>
    have := (hQ N).1
    hV _ (hQ N).2 _
  choose fN hfN using fun N => (hU N).exists
  have hcomp : ∀ N M : OpenNormalSubgroup P, (N : Subgroup P) ≤ (M : Subgroup P) →
      ∀ v : V, ∀ u : P, (u : P ⧸ (N : Subgroup P)) = fN N v →
        (u : P ⧸ (M : Subgroup P)) = fN M v := by
    intro N M hNM v u hu
    set q := QuotientGroup.map (N : Subgroup P) (M : Subgroup P) (MonoidHom.id P)
      (fun x hx => hNM hx) with hq
    have hqf : q.comp (fN N) = fN M := by
      refine (hU M).unique ⟨?_, fun i => ?_⟩ (hfN M)
      · exact (hfN N).1.comp _
      · simp only [MonoidHom.coe_comp, Function.comp_apply, (hfN N).2 i, hq]
        rfl
    rw [← hqf, MonoidHom.comp_apply, ← hu, hq]
    rfl
  let t : V → OpenNormalSubgroup P → Set P := fun v N =>
    {u | (u : P ⧸ (N : Subgroup P)) = fN N v}
  have htcl : ∀ v N, IsClosed (t v N) := by
    intro v N
    exact (isLocallyConstant_quotient_mk_of_continuous N continuous_id).isClosed_fiber _
  have hne : ∀ v, (⋂ N, t v N).Nonempty := by
    intro v
    have : Nonempty (OpenNormalSubgroup P) :=
      ⟨{ toOpenSubgroup := ⊤, isNormal' := ⟨fun _ _ _ => OpenSubgroup.mem_top _⟩ }⟩
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (t v) ?_ ?_
      (fun N => (htcl v N).isCompact) (htcl v)
    · intro N M
      refine ⟨N ⊓ M, fun u hu => hcomp _ _ (fun x hx => (inf_le_left : N ⊓ M ≤ N) hx) v u hu,
        fun u hu => hcomp _ _ (fun x hx => (inf_le_right : N ⊓ M ≤ M) hx) v u hu⟩
    · intro N
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (fN N v)
      exact ⟨u, hu⟩
  let F0 : V → P := fun v => (hne v).some
  have hF0 : ∀ v (N : OpenNormalSubgroup P), (F0 v : P ⧸ (N : Subgroup P)) = fN N v := fun v N =>
    Set.mem_iInter.1 (hne v).some_mem N
  let f : V →* P := MonoidHom.mk' F0 (fun v w => eq_of_forall_openNormalSubgroup_quotient_eq (fun N => by
    rw [QuotientGroup.mk_mul, hF0, hF0, hF0, map_mul]))
  have hf : ∀ v, f v = F0 v := fun v => rfl
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro v
    rw [ContinuousAt, (nhds_basis_opens (f v)).tendsto_right_iff]
    rintro W ⟨hvW, hWo⟩
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hWo.preimage (continuous_const_mul (f v))) (by simpa using hvW)
    have hop := (hfN N).1.isOpen_fiber (fN N v)
    filter_upwards [hop.mem_nhds rfl] with v' hv'
    have h1 : (F0 v' : P ⧸ (N : Subgroup P)) = F0 v := by
      rw [hF0, hF0]; exact hv'
    have h2 := hN (QuotientGroup.eq.1 h1.symm)
    simpa [hf] using h2
  refine ⟨f, ⟨hcont, fun i => eq_of_forall_openNormalSubgroup_quotient_eq (fun N => by rw [hf, hF0, (hfN N).2 i])⟩, ?_⟩
  rintro f' ⟨hf', hv'⟩
  ext v
  refine eq_of_forall_openNormalSubgroup_quotient_eq (fun N => ?_)
  have hl : (QuotientGroup.mk' (N : Subgroup P)).comp f' = fN N := by
    refine (hU N).unique ⟨isLocallyConstant_quotient_mk_of_continuous N hf', fun i => ?_⟩ (hfN N)
    simp [hv' i]
  rw [hf, hF0, ← hl]
  rfl

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂
