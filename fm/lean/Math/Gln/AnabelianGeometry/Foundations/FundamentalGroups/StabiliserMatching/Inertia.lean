import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.InertiaOnUnits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G
namespace InertiaPreservation

open B FrattiniFrame CurveSequenceStatements

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem base (c : Curve p l m b n s Q) : twBase c.k c.L c.A l := by
  obtain ⟨⟨hk, hL, hA, hAl, hl, hl0, -⟩, -, -⟩ := c.hyp
  exact ⟨hk, hL, hA, hAl, hl, hl0⟩

theorem sequenceLabelPlace_isSome (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N i : ℕ) :
    (sequenceLabelPlace c z N i).isSome ↔ i < n + (s + N) := by
  unfold sequenceLabelPlace labAt
  split_ifs with h1 h2 <;> simp <;> omega

theorem exists_sequenceLabelPlace_eq_some₂ (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (hc : Covers c z)
    (V : HPlace c.k c.L) : ∃ N i, sequenceLabelPlace c z N i = some V := by
  have hV : V ∈ labelledPlaces c.S c.P ∪ Set.range z := by rw [hc]; exact Set.mem_univ V
  rcases hV with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨N, rfl⟩
  · refine ⟨0, j.1, ?_⟩
    unfold sequenceLabelPlace labAt
    rw [dif_pos j.2]
  · refine ⟨0, n + j.1, ?_⟩
    unfold sequenceLabelPlace labAt
    have h1 : ¬ (n + j.1 < n) := by omega
    have h2 : n + j.1 - n < s + 0 := by have := j.2; omega
    rw [dif_neg h1, dif_pos h2]
    congr 1
    show c.P _ = c.P j
    congr 1
    ext
    simp
  · refine ⟨N + 1, n + (s + N), ?_⟩
    unfold sequenceLabelPlace labAt
    have h1 : ¬ (n + (s + N) < n) := by omega
    have h2 : n + (s + N) - n < s + (N + 1) := by omega
    rw [dif_neg h1, dif_pos h2]
    congr 1
    show Fin.snoc (α := fun _ => HPlace c.k c.L) (AppendedPlaces c.P z N) (z N) _ = z N
    have h3 : (⟨n + (s + N) - n, h2⟩ : Fin (s + N + 1)) = Fin.last (s + N) := by
      ext; simp
    rw [h3, Fin.snoc_last]

theorem exists_sequenceLabelPlace_eq_some (c : Curve p l m b n s Q) (c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L)
    (z' : ℕ → HPlace c'.k c'.L) (N i : ℕ) (V : HPlace c.k c.L) (h : sequenceLabelPlace c z N i = some V) :
    ∃ V', sequenceLabelPlace c' z' N i = some V' := by
  have h1 : (sequenceLabelPlace c z N i).isSome := by rw [h]; rfl
  rw [sequenceLabelPlace_isSome] at h1
  have h2 := (sequenceLabelPlace_isSome c' z' N i).2 h1
  exact Option.isSome_iff_exists.1 h2

theorem preserves_inertia (hK1 : FirstAuxiliaryGroupStatement (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q))
    (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l)
    (hz : NewSeq c z) (hcz : Covers c z) (hz' : NewSeq c' z') (hcz' : Covers c' z')
    (hC : Cmp c c' z z' al) : fullTowerPreservesInertia al := by
  intro I
  constructor
  · rintro ⟨W, rfl⟩
    obtain ⟨N, i, hV⟩ := exists_sequenceLabelPlace_eq_some₂ c z hcz (UniformizerRootLayer.below (base c) W)
    obtain ⟨V', hV'⟩ := exists_sequenceLabelPlace_eq_some c c' z z' N i _ hV
    obtain ⟨W', -, hW'⟩ := (hK1 c c' z z' al hz hcz hz' hcz' hC N i _ V' hV hV').1 W rfl
    exact ⟨W', hW'⟩
  · rintro ⟨W', hW'⟩
    obtain ⟨N, i, hV'⟩ := exists_sequenceLabelPlace_eq_some₂ c' z' hcz' (UniformizerRootLayer.below (base c') W')
    obtain ⟨V, hV⟩ := exists_sequenceLabelPlace_eq_some c' c z' z N i _ hV'
    obtain ⟨W, -, hW⟩ := (hK1 c c' z z' al hz hcz hz' hcz' hC N i V _ hV hV').2 W' rfl
    refine ⟨W, ?_⟩
    apply Subgroup.map_injective (f := al.toMonoidHom) al.injective
    rw [hW, hW']

end InertiaPreservation
end G
end PadicSections

end
