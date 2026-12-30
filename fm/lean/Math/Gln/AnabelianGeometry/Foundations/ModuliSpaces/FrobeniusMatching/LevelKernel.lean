import Gln.AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.AddedMarkedPlaces

namespace PadicSections
namespace G
namespace FrobeniusMatchingMonomialMatrix
open B HR LabelledCurveModuli FixedPointSeriesCongruence IntermediateField Topology
noncomputable section

theorem levelQuotientKernelLe_cpt {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] : CompactSpace (A ≃ₐ[L] A) := by
  let P : IntermediateField L A := perfectClosure L A
  have : Algebra.IsAlgebraic P A := Algebra.IsAlgebraic.tower_top (K := L) P
  have : Algebra.IsSeparable P A := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Normal P A := normal_iff.2 fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have : IsGalois P A := ⟨⟩
  have hfix : ∀ (τ : A ≃ₐ[L] A) (x : A), x ∈ P → τ x = x := by
    intro τ x hx
    have h := Subsingleton.elim ((τ : A →ₐ[L] A).comp P.val) P.val
    exact congrArg (fun g => g ⟨x, hx⟩) h
  let f : (A ≃ₐ[P] A) →* (A ≃ₐ[L] A) :=
    { toFun := fun σ => σ.restrictScalars L
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := fun τ =>
    ⟨{ τ with commutes' := fun r => hfix τ _ r.2 }, AlgEquiv.ext fun _ => rfl⟩
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_one f
    rw [ContinuousAt, map_one]
    intro B hB
    rw [krullTopology_mem_nhds_one_iff] at hB
    obtain ⟨E, hEf, hEB⟩ := hB
    obtain ⟨S, hS⟩ : E.FG := essFiniteType_iff.1 inferInstance
    have hle : ∀ x ∈ E, x ∈ adjoin P (S : Set A) := by
      intro x hx
      rw [← hS] at hx
      exact (adjoin_le_iff (T := (adjoin P (S : Set A)).restrictScalars L)).2
        (subset_adjoin P _) hx
    have : FiniteDimensional P (adjoin P (S : Set A)) :=
      finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    rw [Filter.mem_map]
    refine Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff P A _).2
      ⟨adjoin P (S : Set A), inferInstance, subset_rfl⟩) ?_
    intro σ hσ
    apply hEB
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro x hx
    exact hσ x (hle x hx)
  exact ⟨by simpa [Set.range_eq_univ.mpr hsurj] using isCompact_univ.image hcont⟩

theorem frattiniSeries_le_map_of_surjective {G D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    (l : ℕ) (rs : G →* D) (hc : Continuous rs) (hs : Function.Surjective rs) :
    ∀ i, FrattiniFrame.frattiniSeries₂ D l i ≤ (FrattiniFrame.frattiniSeries₂ G l i).map rs
  | 0 => by
    rw [FrattiniFrame.frattiniSeries₂, FrattiniFrame.frattiniSeries₂, Subgroup.map_top_of_surjective rs hs]
  | i + 1 => by
    have ih := frattiniSeries_le_map_of_surjective l rs hc hs i
    have hmem : ∀ a ∈ FrattiniFrame.frattiniSeries₂ G l i, ∀ c ∈ FrattiniFrame.frattiniSeries₂ G l i,
        a ^ l ∈ FrattiniFrame.frattiniSeries₂ G l (i + 1) ∧ a * c * a⁻¹ * c⁻¹ ∈ FrattiniFrame.frattiniSeries₂ G l (i + 1) := by
      intro a ha c hc'
      rw [FrattiniFrame.frattiniSeries₂]
      constructor
      · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Or.inl ⟨a, ha, rfl⟩))
      · exact Subgroup.le_topologicalClosure _
          (Subgroup.subset_normalClosure (Or.inr ⟨a, ha, c, hc', rfl⟩))
    have hcl : IsClosed (((FrattiniFrame.frattiniSeries₂ G l (i + 1)).map rs : Subgroup D) : Set D) := by
      rw [Subgroup.coe_map]
      have h1 : IsClosed ((FrattiniFrame.frattiniSeries₂ G l (i + 1) : Subgroup G) : Set G) := by
        rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _
      exact (h1.isCompact.image hc).isClosed
    have hN : ((FrattiniFrame.frattiniSeries₂ G l (i + 1)).map rs).Normal :=
      (FrattiniFrame.frattiniSeries_normal G l (i + 1)).map rs hs
    conv_lhs => rw [FrattiniFrame.frattiniSeries₂]
    apply Subgroup.topologicalClosure_minimal _ _ hcl
    apply Subgroup.normalClosure_le_normal
    rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc', rfl⟩)
    · obtain ⟨y', hy', rfl⟩ := ih hy
      exact ⟨y' ^ l, (hmem y' hy' y' hy').1, map_pow rs y' l⟩
    · obtain ⟨a', ha', rfl⟩ := ih ha
      obtain ⟨c', hc'', rfl⟩ := ih hc'
      exact ⟨a' * c' * a'⁻¹ * c'⁻¹, (hmem a' ha' c' hc'').2, by simp [map_mul, map_inv]⟩

theorem levelQuotientKernelLe_idx {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (l : ℕ) (hl : l.Prime) (N : Subgroup G) [N.Normal] (ho : IsOpen (N : Set G))
    (j : ℕ) (hj : FrattiniFrame.frattiniSeries₂ G l j ≤ N) : ∃ a, N.index = l ^ a := by
  have key : ∀ m i, i + m = j → ∀ g ∈ FrattiniFrame.frattiniSeries₂ G l i, ∃ k, g ^ (l ^ k) ∈ N := by
    intro m
    induction m with
    | zero => intro i hi g hg; subst hi; exact ⟨0, by simpa using hj hg⟩
    | succ m ihm =>
      intro i hi g hg
      have hg' : g ^ l ∈ FrattiniFrame.frattiniSeries₂ G l (i + 1) := by
        rw [FrattiniFrame.frattiniSeries₂]
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Or.inl ⟨g, hg, rfl⟩))
      obtain ⟨k, hk⟩ := ihm (i + 1) (by omega) _ hg'
      exact ⟨k + 1, by rw [pow_succ', pow_mul]; exact hk⟩
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : Finite (G ⧸ N) := Subgroup.quotient_finite_of_isOpen N ho
  have hp : IsPGroup l (G ⧸ N) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨k, hk⟩ := key j 0 (by omega) g (by rw [FrattiniFrame.frattiniSeries₂]; trivial)
      exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hp
  exact ⟨a, ha⟩

theorem levelQuotientKernelLe_gen {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] (l : ℕ) (hl : l.Prime) (I : Set (A ≃ₐ[L] A)) (rs : (A ≃ₐ[L] A) →* D)
    (hc : Continuous rs) (hs : Function.Surjective rs)
    (hE : ∀ N : Subgroup (A ≃ₐ[L] A), N.Normal → IsOpen (N : Set (A ≃ₐ[L] A)) →
      (∃ a, N.index = l ^ a) → I ⊆ N → rs.ker ≤ N) (j : ℕ) :
    (FrattiniFrame.frattiniSeries₂ D l j).comap rs ≤
      (Subgroup.normalClosure I ⊔ FrattiniFrame.frattiniSeries₂ (A ≃ₐ[L] A) l j).topologicalClosure := by
  intro g hg
  haveI : CompactSpace (A ≃ₐ[L] A) := levelQuotientKernelLe_cpt
  rw [Subgroup.mem_comap] at hg
  obtain ⟨h, hh, hhg⟩ := frattiniSeries_le_map_of_surjective l rs hc hs j hg
  let Nj' : Subgroup (A ≃ₐ[L] A) :=
    (Subgroup.normalClosure I ⊔ FrattiniFrame.frattiniSeries₂ (A ≃ₐ[L] A) l j).topologicalClosure
  have hNc : IsClosed (Nj' : Set (A ≃ₐ[L] A)) := Subgroup.isClosed_topologicalClosure _
  have hNn : Nj'.Normal := by
    haveI : (Subgroup.normalClosure I ⊔ FrattiniFrame.frattiniSeries₂ (A ≃ₐ[L] A) l j).Normal :=
      Subgroup.sup_normal _ _
    exact Subgroup.is_normal_topologicalClosure _
  have hfj : FrattiniFrame.frattiniSeries₂ (A ≃ₐ[L] A) l j ≤ Nj' :=
    le_trans le_sup_right (Subgroup.le_topologicalClosure _)
  have hI : I ⊆ Nj' := fun σ hσ =>
    Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.subset_normalClosure hσ))
  by_contra hgN
  let U : Set (A ≃ₐ[L] A) := {x | g * x ∉ Nj'}
  have hUo : IsOpen U := hNc.isOpen_compl.preimage (continuous_const_mul g)
  have hU1 : (1 : A ≃ₐ[L] A) ∈ U := by
    show g * 1 ∉ Nj'
    rw [mul_one]; exact hgN
  obtain ⟨E, hEf, hEU⟩ := (krullTopology_mem_nhds_one_iff L A U).1 (hUo.mem_nhds hU1)
  have hWo : IsOpen (E.fixingSubgroup : Set (A ≃ₐ[L] A)) := IntermediateField.fixingSubgroup_isOpen E
  have hWc : IsClopen (E.fixingSubgroup : Set (A ≃ₐ[L] A)) :=
    ⟨Subgroup.isClosed_of_isOpen _ hWo, hWo⟩
  obtain ⟨M, hM⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hWc
    (E.fixingSubgroup.one_mem)
  let N : Subgroup (A ≃ₐ[L] A) := Nj' ⊔ M.toSubgroup
  haveI : N.Normal := Subgroup.sup_normal _ _
  have hNo : IsOpen (N : Set (A ≃ₐ[L] A)) := Subgroup.isOpen_mono le_sup_right M.isOpen'
  have hidx := levelQuotientKernelLe_idx l hl N hNo j (le_trans hfj le_sup_left)
  have hker : rs.ker ≤ N := hE N inferInstance hNo hidx (fun x hx => Subgroup.mem_sup_left (hI hx))
  have hgN' : g ∈ N := by
    have h1 : h⁻¹ * g ∈ rs.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hhg, inv_mul_cancel]
    have h2 : h ∈ N := Subgroup.mem_sup_left (hfj hh)
    have h3 := N.mul_mem h2 (hker h1)
    rwa [mul_inv_cancel_left] at h3
  haveI hMn : M.toSubgroup.Normal := M.isNormal'
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.1 hgN'
  have hzU : z⁻¹ ∈ U := hEU (hM (M.inv_mem hz))
  apply hzU
  have h4 : g * z⁻¹ = y := by rw [← hyz, mul_inv_cancel_right]
  show g * z⁻¹ ∈ Nj'
  rw [h4]; exact hy

theorem levelQuotientKernelLe_holds : LevelQuotientKernelLe := by
  intro k _ n l X hl _ _ rs hc hs hE j
  haveI : Algebra.IsIntegral X.L (twT k X.L X.A l (Set.range X.S)) := inferInstance
  haveI : T2Space (X.TowerGroup₂ l) := krullTopology_t2
  exact levelQuotientKernelLe_gen l hl (⋃ V ∉ Set.range X.S, X.Can 1 1 V) rs hc hs
    (fun N hN hNo hidx hI => (hE N hN hNo hidx).2 fun V hV =>
      (Set.subset_iUnion₂ (s := fun V (_ : V ∉ Set.range X.S) => X.Can 1 1 V) V hV).trans hI) j

end
end FrobeniusMatchingMonomialMatrix
end G
end PadicSections
