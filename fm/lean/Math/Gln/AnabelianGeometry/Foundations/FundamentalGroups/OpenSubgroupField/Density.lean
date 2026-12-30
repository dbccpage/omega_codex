import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.NonNormalStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.PlacesAndClosedSubgroups.ClosedSubgroupFixing

noncomputable section

namespace PadicSections
namespace G

open IntermediateField Topology

section

variable {K : Type} [Field K]

theorem exists_open_normal_subgroup_subset (U : Set (HE.GK K)) (hU : IsOpen U) (h1 : (1 : HE.GK K) ∈ U) :
    ∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ N.Normal ∧ (N : Set (HE.GK K)) ⊆ U := by
  obtain ⟨E, hfin, hnorm, hE⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (HE.Cl K) U).1 (hU.mem_nhds h1)
  have := hfin
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen,
    HR.SeparableFixingClosedSubgroup.fixingSubgroup_normal_of_normal E hnorm, hE⟩

theorem below_act_eq_below (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.below (HE.act g u) = HE.below u := by
  ext x
  simp [HE.below, HE.act, ValuationSubring.mem_comap]

end

theorem frobenius_dense_open_subgroup : OpenSubgroupUniqueness.AuxiliaryStatementTwentyFour := by
  intro p ka K _ _ _ _ _ _hff H hHo _hHn j PL S₁ hS₁ hPL hB3
  obtain ⟨hmul, hemb, hrange⟩ := galoisGroupFixedFieldEmbedding_holds K H hHo j
  obtain ⟨hact, hFr, -, -, hbelow, htop⟩ := valuationPullbackCompatibility_holds p K H j
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, -⟩
    apply hPL.1
    rwa [(htop ⊤).1 rfl] at h1
  · rintro g' u' ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hact]; exact hPL.2.1 _ _ h1
    · rw [hact, below_act_eq_below]; exact h2
  · intro N' hN'o hN'n g' S' hS'
    have hUo : IsOpen (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j '' (N' : Set (HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)))) :=
      (hemb.isInducing.isOpenMap (by rw [hrange]; exact hHo)) _ hN'o
    have h1m : OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j 1 = 1 := by
      have := hmul 1 1
      simpa using this
    obtain ⟨N, hNo, hNn, hNU⟩ := exists_open_normal_subgroup_subset _ hUo ⟨1, N'.one_mem, h1m⟩
    obtain ⟨u, hu, hbu, ph, n, hdeg, hfr, hN⟩ := hPL.2.2 N hNo hNn (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g')
      (S₁ ∪ (fun s' : ValuationSubring (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) => s'.comap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))) '' S')
      (hS₁.union (hS'.image _))
    obtain ⟨n', hn'N', hn'eq⟩ := hNU hN
    have hph' : OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (g' * n') = ph := by
      rw [hmul, hn'eq, mul_inv_cancel_left]
    have hphH : ph ∈ H := by
      have : ph ∈ Set.range (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j) := ⟨_, hph'⟩
      rw [hrange] at this
      exact this
    let u' : ValuationSubring (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) := u.comap (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) →+* HE.Cl K)
    have hju : OpenSubgroupUniqueness.transportClosureValuationSubring j u' = u := by
      ext x
      simp [u', OpenSubgroupUniqueness.transportClosureValuationSubring, ValuationSubring.mem_comap]
    have hbS₁ : HE.below u ∉ S₁ := fun h => hbu (Or.inl h)
    have hcard := (hB3 u hu hbS₁).2 n 1 ph hdeg hfr le_rfl (by simpa using hphH)
      (fun f' h1 h2 => absurd h2 (by omega))
    have hb : HE.below u' = u.comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K)) := by
      ext x
      simp [u', HE.below, ValuationSubring.mem_comap]
    refine ⟨u', ⟨by rw [hju]; exact hu, by rw [hju]; exact hbS₁⟩, ?_, g' * n', n, ?_, ?_, ?_⟩
    · intro h
      apply hbu
      right
      exact ⟨HE.below u', h, by simp only []; rw [← hbelow u', hju]⟩
    · show Nat.card (IsLocalRing.ResidueField (HE.below u')) = p ^ n
      rw [hb]
      simpa using hcard
    · exact (hFr (g' * n') u' n).2 (by rw [hju, hph']; exact hfr)
    · simpa using hn'N'

end G
end PadicSections
