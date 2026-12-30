import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.RationalTateSpace

noncomputable section

open Classical

namespace PadicSections.G.GaloisPart01

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians

theorem anA (hNo : JacobianGaloisConjunction) : PadicSections.G.RationalTateSpace.InvariantPieceExists := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT S hSc
  obtain ⟨t, ht⟩ := hNo.1 p K k Ω hp hU h T hT _ hSc
  choose F hFk hFfg hF using fun x : T.M => hNo.2.2.2.2.2 p K k Ω hp hU h T hT x
  have hfg : ∀ s : Finset T.M, (s.sup F).FG := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using IntermediateField.fg_bot
    | insert a s ha ih =>
      rw [Finset.sup_insert]
      exact IntermediateField.fg_sup (hFfg a) ih
  refine ⟨t.sup F, Finset.sup_le (fun x _ => hFk x), hfg t, ?_⟩
  intro σ hσ x hx
  have hx' : x ∈ ⋃ y ∈ t, Lc k T y := by rw [← ht]; exact hx
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨y, hy, hxy⟩ := hx'
  have hσy : Fix (F y) σ := fun a ha => hσ a (Finset.le_sup (f := F) hy ha)
  have h2 := hF y σ hσy x hxy
  have h3 : act T σ x ∈ ⋃ y ∈ t, Lc k T y := Set.mem_biUnion hy h2
  rw [← ht] at h3
  exact h3

end PadicSections.G.GaloisPart01
