import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.FiniteRamification

noncomputable section

namespace PadicSections
namespace G
namespace TowerExhaustionOfFinite

open B FrattiniFrame CurveSequenceStatements TowerExhaustion

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem u_of (hf : FiniteRamification₂) :
    TowerExhaustedByLevels (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q) := by
  intro c z hns hcov y
  obtain ⟨hac, hff, -, -, hl, -⟩ := c.hyp.1
  have hy : (y : c.A) ∈ ⨆ E : {E : IntermediateField c.L c.A // FiniteDimensional c.L E ∧
      IsGalois c.L E ∧ (∃ a : ℕ, Module.finrank c.L E = l ^ a) ∧
      twUnramOff c.k c.L c.A Set.univ E}, E.1 := y.2
  obtain ⟨fs, hfs⟩ := IntermediateField.exists_finset_of_mem_iSup hy
  have key : ∀ i : {E : IntermediateField c.L c.A // FiniteDimensional c.L E ∧
      IsGalois c.L E ∧ (∃ a : ℕ, Module.finrank c.L E = l ^ a) ∧
      twUnramOff c.k c.L c.A Set.univ E}, ∃ Ni : ℕ, ∀ N', Ni ≤ N' → ∀ x ∈ i.1,
        ∃ x' : twT c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N')), (x' : c.A) = x ∧
          x' ∈ UltralimitFunctionField.FrattiniLayerField c.k c.L c.A l N' (labelledPlaces c.S (AppendedPlaces c.P z N')) := by
    rintro ⟨E, hfd, hgal, ⟨a, ha⟩, -⟩
    obtain ⟨F, hFfin, hFu⟩ := hf c.k c.L c.A hac hff E hfd hgal
    have hJ : (z ⁻¹' F).Finite := hFfin.preimage hns.1.injOn
    obtain ⟨B, hB⟩ := hJ.bddAbove
    refine ⟨max (B + 1) a, fun N' hN' x hx => ?_⟩
    have h1 : B + 1 ≤ N' := le_trans (le_max_left _ _) hN'
    have h2 : a ≤ N' := le_trans (le_max_right _ _) hN'
    have hsub : F ⊆ labelledPlaces c.S (AppendedPlaces c.P z N') := by
      intro v hv
      have hv' : v ∈ labelledPlaces c.S c.P ∪ Set.range z := by rw [hcov]; exact Set.mem_univ v
      rcases hv' with h | ⟨j, rfl⟩
      · exact labelledPlaces_PZ_subset _ _ _ N' h
      · have : j ≤ B := hB hv
        exact mem_labelledPlaces_PZ _ _ _ N' j (by omega)
    have hle : E ≤ twT c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N')) := by
      unfold twT
      exact le_iSup_of_le (⟨E, hfd, hgal, ⟨a, ha⟩,
        UnramifiedOutsideMonotone.unramOff_anti c.k c.L c.A hsub E hFu⟩ :
        {E : IntermediateField c.L c.A // FiniteDimensional c.L E ∧ IsGalois c.L E ∧
          (∃ a : ℕ, Module.finrank c.L E = l ^ a) ∧
          twUnramOff c.k c.L c.A (labelledPlaces c.S (AppendedPlaces c.P z N')) E}) le_rfl
    refine ⟨⟨x, hle hx⟩, rfl, ?_⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact FrattiniFixesLayer.fix_of_layer l a N' hl _ E ha hle h2 σ hσ _ hx
  choose Nf hNf using key
  refine ⟨fs.sup Nf, fun N' hN' => ?_⟩
  have hmap : (⨆ i ∈ fs, (i.1 : IntermediateField c.L c.A)) ≤
      (UltralimitFunctionField.FrattiniLayerField c.k c.L c.A l N' (labelledPlaces c.S (AppendedPlaces c.P z N'))).map
        (twT c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N'))).val := by
    refine iSup₂_le fun i hi x hx => ?_
    obtain ⟨x', hx', hm⟩ := hNf i N' (le_trans (Finset.le_sup hi) hN') x hx
    exact (IntermediateField.mem_map _).mpr ⟨x', hm, hx'⟩
  obtain ⟨y', hy'm, hy'⟩ := (IntermediateField.mem_map _).mp (hmap hfs)
  exact ⟨y', hy', hy'm⟩

end TowerExhaustionOfFinite
end G
end PadicSections
