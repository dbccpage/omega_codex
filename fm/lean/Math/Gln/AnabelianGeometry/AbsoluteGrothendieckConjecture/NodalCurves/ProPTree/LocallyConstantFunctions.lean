import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.VertexSpace

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem pt_lc_inv {k : ℕ} {c : Fin k → F} {Y : Type} (N : Subgroup F) (hN : IsOpen (N : Set F))
    (f : procyclicCosetSpace c → Y) (hf : ∀ n ∈ N, ∀ z, f (n • z) = f z) : IsLocallyConstant f := by
  refine pt_lc_sig (fun i => Cyc (c i)) f fun i => ?_
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h1 : IsOpen {g' : F | g' * g⁻¹ ∈ N} := hN.preimage (continuous_id.mul continuous_const)
  filter_upwards [h1.mem_nhds (show g * g⁻¹ ∈ N by rw [mul_inv_cancel]; exact N.one_mem)] with g' hg'
  have := hf _ hg' ⟨i, (g : F ⧸ Cyc (c i))⟩
  rw [← this]
  show f ⟨i, ((g' : F) : F ⧸ Cyc (c i))⟩ = f ⟨i, ((g' * g⁻¹ * g : F) : F ⧸ Cyc (c i))⟩
  rw [inv_mul_cancel_right]

theorem pt_lc_ends {k : ℕ} {c : Fin k → F} {V Y : Type} [TopologicalSpace V] [T2Space V]
    [CompactSpace (procyclicCosetSpace c)] [Finite Y] (o t : procyclicCosetSpace c → V) (ho : Continuous o) (ht : Continuous t)
    (hs : ∀ v, (∃ e, o e = v) ∨ ∃ e, t e = v) (f : V → Y) (hfo : IsLocallyConstant (f ∘ o))
    (hft : IsLocallyConstant (f ∘ t)) : IsLocallyConstant f := by
  have hcl : ∀ a, IsClosed (f ⁻¹' {a}) := by
    intro a
    have : f ⁻¹' {a} = o '' {e | (f ∘ o) e = a} ∪ t '' {e | (f ∘ t) e = a} := by
      ext v
      constructor
      · intro hv
        rcases hs v with ⟨e, rfl⟩ | ⟨e, rfl⟩
        · exact Or.inl ⟨e, hv, rfl⟩
        · exact Or.inr ⟨e, hv, rfl⟩
      · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;> exact he
    rw [this]
    exact ((hfo.isClosed_fiber a).isCompact.image ho).isClosed.union
      ((hft.isClosed_fiber a).isCompact.image ht).isClosed
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro a
  have : f ⁻¹' {a} = (⋃ b ∈ ({a}ᶜ : Set Y), f ⁻¹' {b})ᶜ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, exists_prop,
      not_exists, not_and]
    exact ⟨fun h i hi hv => hi (hv.symm.trans h), fun h => by_contra fun hne => h _ hne rfl⟩
  rw [this]
  exact (Set.Finite.isClosed_biUnion (Set.toFinite _) fun b _ => hcl b).isOpen_compl

theorem pt_sep [CompactSpace F] [TotallyDisconnectedSpace F] (C : Subgroup F) (hC : IsClosed (C : Set F))
    (x : F) (hx : x ∉ C) : ∃ W : Subgroup F, IsOpen (W : Set F) ∧ C ≤ W ∧ x ∉ W := by
  have hI := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := F) ⟨C, hC⟩
  by_contra hc
  push Not at hc
  refine hx ?_
  have h1 : x ∈ ((⟨C, hC⟩ : ClosedSubgroup F) : Subgroup F) := by
    rw [hI]
    exact Subgroup.mem_sInf.2 fun W hW => hc W hW.1 hW.2
  exact h1

open Classical in
theorem pt_chi_lc (p : ℕ) (W : Subgroup F) (hW : IsOpen (W : Set F)) :
    IsLocallyConstant fun g : F => if g ∈ W then (1 : ZMod p) else 0 := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h1 : IsOpen {g' : F | g⁻¹ * g' ∈ W} := hW.preimage (continuous_const.mul continuous_id)
  filter_upwards [h1.mem_nhds (show g⁻¹ * g ∈ W by rw [inv_mul_cancel]; exact W.one_mem)] with g' hg'
  have hiff : g' ∈ W ↔ g ∈ W := by
    constructor
    · intro h
      have := W.mul_mem h (inv_mem hg')
      simpa using this
    · intro h
      have := W.mul_mem h hg'
      simpa using this
  simp only [hiff]
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
