import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Closed

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open IntermediateField

variable {K : Type} [Field K]

theorem exists_conj_of_agree_on_intermediateField [CompactSpace (HE.GK K)]
    (hCj : ∀ (F : IntermediateField K (HE.Cl K)) (w₁ w₂ : ValuationSubring (HE.Cl K)), FiniteDimensional K F →
      w₁.comap (algebraMap F (HE.Cl K)) = w₂.comap (algebraMap F (HE.Cl K)) → ∃ h ∈ F.fixingSubgroup, HE.act h w₁ = w₂)
    (M : IntermediateField K (HE.Cl K)) (w w' : ValuationSubring (HE.Cl K)) (hag : ∀ z ∈ M, z ∈ w ↔ z ∈ w') :
    ∃ τ ∈ M.fixingSubgroup, HE.act τ w' = w := by
  classical
  let ι := {S : Finset (HE.Cl K) // ((S : Set (HE.Cl K)) ⊆ M)}
  let t : ι → Set (HE.GK K) := fun S =>
    {g | HE.act g w' = w} ∩ ((adjoin K (S.1 : Set (HE.Cl K))).fixingSubgroup : Set (HE.GK K))
  have hfd : ∀ S : ι, FiniteDimensional K (adjoin K (S.1 : Set (HE.Cl K))) := fun S =>
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hne : ∀ S : ι, (t S).Nonempty := by
    intro S
    have hle : adjoin K (S.1 : Set (HE.Cl K)) ≤ M := IntermediateField.adjoin_le_iff.mpr S.2
    obtain ⟨h, hh, hact⟩ := hCj (adjoin K (S.1 : Set (HE.Cl K))) w' w (hfd S) (by
      ext ⟨z, hz⟩
      exact (hag z (hle hz)).symm)
    exact ⟨h, hact, hh⟩
  have hcl : ∀ S : ι, IsClosed (t S) := fun S => by
    haveI := hfd S
    exact (isClosed_setOf_act_eq w' w).inter (adjoin K (S.1 : Set (HE.Cl K))).fixingSubgroup_isClosed
  have hdir : Directed (· ⊇ ·) t := by
    intro S₁ S₂
    refine ⟨⟨S₁.1 ∪ S₂.1, by rw [Finset.coe_union]; exact Set.union_subset S₁.2 S₂.2⟩, ?_, ?_⟩
    · refine Set.inter_subset_inter_right _ ?_
      exact IntermediateField.fixingSubgroup_antitone (adjoin.mono _ _ _ (by simp))
    · refine Set.inter_subset_inter_right _ ?_
      exact IntermediateField.fixingSubgroup_antitone (adjoin.mono _ _ _ (by simp))
  haveI : Nonempty ι := ⟨⟨∅, by simp⟩⟩
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun S => (hcl S).isCompact) hcl
  rw [Set.mem_iInter] at hτ
  refine ⟨τ, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun z hz => ?_, (hτ ⟨∅, by simp⟩).1⟩
  have := (hτ ⟨{z}, by simpa using hz⟩).2
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp this z (subset_adjoin _ _ (by simp))

end AffineCurveCorrespondences
end G
end PadicSections
