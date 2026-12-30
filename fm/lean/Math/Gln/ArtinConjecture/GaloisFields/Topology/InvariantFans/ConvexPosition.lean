import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Jensen

set_option autoImplicit false

namespace ArtinGaloisProofs.LevelSetConvexPosition

theorem convPos_aux {E : Type} [AddCommGroup E] [Module ℝ E] {Ω : Set E} {f : E → ℝ}
    (hf : StrictConvexOn ℝ Ω f) {S : Set E} (hS : ∀ x ∈ S, x ∈ Ω ∧ f x = 1) {s : E} (hs : s ∈ S) :
    s ∉ convexHull ℝ (S \ {s}) := by
  intro h
  obtain ⟨ι, _, z, w, hz, -, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hzS : ∀ i, z i ∈ S ∧ z i ≠ s := fun i => by
    simpa using hz (Set.mem_range_self i)
  by_cases hne : ∃ j k, z j ≠ z k
  · obtain ⟨j, k, hjk⟩ := hne
    have hlt := hf.map_sum_lt (t := Finset.univ) (w := w) (p := z) (fun i _ => hw i) hw1
      (fun i _ => (hS _ (hzS i).1).1) ⟨j, Finset.mem_univ _, k, Finset.mem_univ _, hjk⟩
    have h1 : ∀ i, f (z i) = 1 := fun i => (hS _ (hzS i).1).2
    rw [hsum, (hS s hs).2] at hlt
    simp only [h1, smul_eq_mul, mul_one, hw1] at hlt
    exact lt_irrefl _ hlt
  · push Not at hne
    rcases isEmpty_or_nonempty ι with he | ⟨⟨j⟩⟩
    · simp at hw1
    · apply (hzS j).2
      rw [← hsum, show ∑ i, w i • z i = ∑ i, w i • z j from
        Finset.sum_congr rfl (fun i _ => by rw [hne i j]), ← Finset.sum_smul, hw1, one_smul]

end ArtinGaloisProofs.LevelSetConvexPosition

theorem ArtinGalois.TFanR.convPos_holds : ArtinGalois.TFanR.ConvPos := by
  unfold ArtinGalois.TFanR.ConvPos
  intro E _ _ Ω f _ hf S hS s hs
  exact ArtinGaloisProofs.LevelSetConvexPosition.convPos_aux hf (fun x hx => hS hx) hs
