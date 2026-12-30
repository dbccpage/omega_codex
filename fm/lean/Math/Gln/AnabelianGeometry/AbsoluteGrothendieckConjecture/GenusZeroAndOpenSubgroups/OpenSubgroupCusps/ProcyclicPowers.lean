import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem cyc_pow_eq_cyc_inf₂ (W : Subgroup F) (hW : IsOpen (W : Set F)) (c : F) (μ : ℕ)
    (h : ∀ a : ℕ, c ^ a ∈ W ↔ μ ∣ a) : Cyc (c ^ μ) = Cyc c ⊓ W := by
  apply le_antisymm
  · apply le_inf
    · exact Subgroup.topologicalClosure_mono
        (Subgroup.zpowers_le.2 (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) μ))
    · exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ((h μ).2 dvd_rfl))
        (Subgroup.isClosed_of_isOpen W hW)
  · intro z hz
    have h1 : z ∈ closure ((W : Set F) ∩ (Subgroup.zpowers c : Set F)) :=
      hW.inter_closure ⟨hz.2, hz.1⟩
    refine closure_mono ?_ h1
    rintro w ⟨hw, k, rfl⟩
    have key : ∀ a : ℕ, c ^ a ∈ W → c ^ a ∈ Subgroup.zpowers (c ^ μ) := by
      intro a ha
      obtain ⟨b, rfl⟩ := (h a).1 ha
      rw [pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) b
    obtain ⟨a, rfl | rfl⟩ := k.eq_nat_or_neg
    · simp only [zpow_natCast] at hw ⊢
      exact key a hw
    · simp only [zpow_neg, zpow_natCast] at hw ⊢
      exact Subgroup.inv_mem _ (key a (by simpa using W.inv_mem hw))

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
