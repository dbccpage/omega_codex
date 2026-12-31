import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.UltrafilterLimits

namespace AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
open AbsoluteGrothendieck.VertexKernelTriviality
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem exists_closed_ultrafilter_limit_subgroup [CompactSpace F] {J : Type} [Nonempty J] (𝒰 : Ultrafilter J) (m : J → OpenSubgroup F)
    (C : J → Subgroup F) (hd : ∀ j j' : J, ∃ k : J, m k ≤ m j ∧ m k ≤ m j') (M0 : OpenSubgroup F)
    (hC : ∀ j : J, C j ≤ SubgroupNormaliser (M0 : Subgroup F)) : ∃ L : Subgroup F, IsClosed (L : Set F) ∧
      (∀ k : J, ∀ᶠ j in (𝒰 : Filter J), L ≤ C j ⊔ (m k : Subgroup F)) ∧
      ∃ j : J, C j ≤ L ⊔ (M0 : Subgroup F) := by
  choose D hD using exists_eventually_sup_open_eq 𝒰 C
  have hle : ∀ M : OpenSubgroup F, (M : Subgroup F) ≤ D M := fun M => by
    obtain ⟨j, hj⟩ := (hD M).exists
    exact le_trans le_sup_right hj.le
  have hcl : ∀ M : OpenSubgroup F, IsClosed (D M : Set F) := fun M =>
    Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (hle M) M.isOpen)
  have hmono : ∀ M M' : OpenSubgroup F, M ≤ M' → D M ≤ D M' := fun M M' h => by
    obtain ⟨j, h1, h2⟩ := ((hD M).and (hD M')).exists
    rw [← h1, ← h2]
    exact sup_le_sup_left (show (M : Subgroup F) ≤ M' from h) _
  refine ⟨⨅ k : J, D (m k), ?_, fun k => (hD (m k)).mono fun j hj =>
    le_trans (iInf_le (fun k : J => D (m k)) k) hj.ge, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun k => hcl _
  obtain ⟨j0, hj0⟩ := (hD M0).exists
  refine ⟨j0, fun x hx => ?_⟩
  have hx0 : x ∈ D M0 := hj0.le (Subgroup.mem_sup_left hx)
  have hc : ∀ k : J, IsClosed ({y : F | y⁻¹ * x ∈ M0} ∩ (D (m k) : Set F)) := fun k =>
    (M0.isClosed.preimage (f := fun y : F => y⁻¹ * x) (by fun_prop)).inter (hcl _)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun k : J => {y : F | y⁻¹ * x ∈ M0} ∩ (D (m k) : Set F))
    (fun k k' => by
      obtain ⟨j, h1, h2⟩ := hd k k'
      exact ⟨j, Set.inter_subset_inter_right _ (hmono _ _ h1), Set.inter_subset_inter_right _ (hmono _ _ h2)⟩)
    (fun k => by
      obtain ⟨j, h1, h2⟩ := ((hD M0).and (hD (m k))).exists
      have h3 : x ∈ ((C j ⊔ (M0 : Subgroup F) : Subgroup F) : Set F) := h1.ge hx0
      rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ (hC j)] at h3
      obtain ⟨d, hd, u, hu, rfl⟩ := h3
      exact ⟨d, by simpa using hu, h2.le (Subgroup.mem_sup_left hd)⟩)
    (fun k => (hc k).isCompact) hc
  rw [Set.mem_iInter] at hy
  have := Subgroup.mul_mem _ (Subgroup.mem_sup_left (T := (M0 : Subgroup F))
    (Subgroup.mem_iInf.2 fun k => (hy k).2)) (Subgroup.mem_sup_right (hy j0).1)
  simpa using this

theorem ult_of_openSubgroupFormulation (p : ℕ) [Fact p.Prime] (hF : FormStatement p) : Ult_Cut p := by
  intro l _ F _ _ _ _ _ _ g α β φ B A M0 I _ C hl hg hP hφ kB kA hAB hp h0 hC
  let J := {M : OpenSubgroup F // IsInvariantNormalWithLGroupQuotient l φ B A M ∧ M ≤ M0}
  have : Nonempty J := ⟨⟨M0, h0, le_rfl⟩⟩
  have hd : ∀ j j' : J, ∃ k : J, k.1 ≤ j.1 ∧ k.1 ≤ j'.1 := fun j j' =>
    ⟨⟨j.1 ⊓ j'.1, ⟨levelRelation_lam_inf hAB.1 le_rfl hAB.1 j.2.1.1 j'.2.1.1, fun f => and_congr (j.2.1.2 f) (j'.2.1.2 f)⟩,
      le_trans inf_le_left j.2.2⟩, inf_le_left, inf_le_right⟩
  have : IsCodirectedOrder J := ⟨hd⟩
  let 𝒰 : Ultrafilter J := Ultrafilter.of Filter.atBot
  have h𝒰 : ∀ k : J, ∀ᶠ j in (𝒰 : Filter J), j ≤ k := fun k =>
    (Filter.eventually_le_atBot k).filter_mono (Ultrafilter.of_le _)
  have hA0 : (A : Subgroup F) ≤ SubgroupNormaliser (M0 : Subgroup F) := le_trans hAB.1 h0.1.1.2
  choose L hL1 hL2 hL3 using fun i : I => exists_closed_ultrafilter_limit_subgroup 𝒰 (fun j : J => j.1) (fun j : J => C i j.1) hd M0
    fun j => le_trans (hC i j.1 j.2.1 j.2.2).1 hA0
  obtain ⟨Φ, hΦ1, hΦ2, hΦ3, hΦ4⟩ := exists_aut_subgroup_prime_pow_inner_mod φ hφ kB kA hAB hp
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨M, c, h1, h2, h3, h4, h5, h6, h7, -, h9, h10⟩ := hF l F g α β A Φ hl hg hP hΦ3 hΦ4 s
    (fun i => L (e.symm i)) M0
    (fun i => ⟨by
      obtain ⟨j, hj⟩ := (hL2 (e.symm i) ⟨M0, h0, le_rfl⟩).exists
      exact le_trans hj (sup_le (hC _ j.1 j.2.1 j.2.2).1 h0.1.2.1), hL1 _⟩) ⟨h0.1.2.1, hA0⟩ h0.1.2.2
    (fun i ⟨z, hz, h⟩ => by
      obtain ⟨j, hj⟩ := hL3 (e.symm i)
      exact (hC _ j.1 j.2.1 j.2.2).2 ⟨z, hz, le_trans hj (sup_le h le_sup_right)⟩)
  have hM : IsInvariantNormalWithLGroupQuotient l φ B A M := ⟨⟨⟨le_trans h1.1 hAB.1, fun b hb =>
    Subgroup.mem_normalizer_iff.2 fun f => (h4 _ (hΦ2 b hb) f).symm⟩, h1.1, h2⟩, h4 φ hΦ1⟩
  refine ⟨M, c, hM, h3, h5, h6, h7, fun f hf => h9 _ (hΦ2 f hf), h9 φ hΦ1, fun i => ?_⟩
  obtain ⟨j, hj, hj'⟩ := ((hL2 i ⟨M, hM, h3⟩).and (h𝒰 ⟨M, hM, h3⟩)).exists
  have := h10 (e i)
  rw [Equiv.symm_apply_apply] at this
  exact ⟨j.1, j.2.1, hj', (sup_le hj le_sup_right : _ ≤ C i j.1 ⊔ (M : Subgroup F)) this⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
