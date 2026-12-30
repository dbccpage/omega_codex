import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

theorem measure_product_lemma_three_of_lemmas : IteratedDifferencePermutation → FreePairKernelGeneration → FreePairDifferenceLemma := by
  intro hPM hGN p _ P _ _ _ A R _ j Φ hΦ hs
  have hm : ∀ t, A.Y t 1 ∈ A.N := fun t => by
    change A.ex _ = 1
    simp [FreePair₂.Y, A.xy]
  have key : ∀ l : List P, (∀ k ∈ l, k ∈ A.N) → ∀ l0 : List ℤ_[p], l0.length + l.length = j →
      IteratedDifference₃ (l0.map (fun t => A.Y t 1) ++ l) Φ 1 = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ l0 h
      obtain rfl : l0.length = j := h
      have := hs l0.get
      rw [FreePair₂.sy] at this
      rw [List.append_nil, ← this]
      congr 1
      conv_lhs => rw [← List.ofFn_get l0, List.map_ofFn]
      rfl
    | cons k l ih =>
      intro hl l0 h
      have hl' : ∀ k ∈ l, k ∈ A.N := fun a ha => hl a (by simp [ha])
      obtain ⟨h1, h2⟩ := hPM P R A.N (l0.map fun t => A.Y t 1) l Φ (by convert hΦ using 1; simp at h ⊢; omega)
        (by simpa using fun t _ => hm t) hl'
      set β := fun k => IteratedDifference₃ (l0.map (fun t => A.Y t 1) ++ k :: l) Φ 1
      change ∀ k ∈ A.N, ∀ k' ∈ A.N, β (k * k') = β k + β k' at h2
      have h0 : β 1 = 0 := by simpa using h2 1 (one_mem _) 1 (one_mem _)
      have h3 : ∀ a ∈ Subgroup.closure (Set.range fun t => A.Y t 1), a ∈ A.N ∧ β a = 0 := by
        intro a ha
        induction ha using Subgroup.closure_induction with
        | mem a ha =>
          obtain ⟨t, rfl⟩ := ha
          exact ⟨hm t, by simpa using ih hl' (l0 ++ [t]) (by simp at h ⊢; omega)⟩
        | one => exact ⟨one_mem _, h0⟩
        | mul a b _ _ ha hb => exact ⟨mul_mem ha.1 hb.1, by rw [h2 a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
        | inv a _ ha =>
          have := h2 a ha.1 _ (inv_mem ha.1)
          rw [mul_inv_cancel, h0, ha.2, zero_add] at this
          exact ⟨inv_mem ha.1, this.symm⟩
      exact closure_minimal (fun a ha => (h3 a ha).2) (h1.isClosed_fiber 0) (hGN p P A (hl k (by simp)))
  refine ⟨hΦ.1, fun l hl h g hg => ?_⟩
  have h1 : IteratedDifference₃ l Φ 1 = 0 := key l h [] (by simpa using hl)
  have h2 : IteratedDifference₃ l Φ (1 * g) - IteratedDifference₃ l Φ 1 = 0 := hΦ.2 (g :: l) (by simp [hl]) (by simpa using ⟨hg, h⟩) 1 (one_mem _)
  rwa [one_mul, h1, sub_zero] at h2
end ProPGrothendieck.MeasureValuedCocycles
