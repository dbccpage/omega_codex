import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.HurwitzGeneratorsAndChain

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

variable {L M : Type} [Field L] [Field M] [Algebra L M]

theorem kummerLayer_le_succ (N : IntermediateField L M) {m : ℕ} (y : Fin m → M) (j : ℕ) :
    kummerLayer N y j ≤ kummerLayer N y (j + 1) := by
  apply sup_le_sup_left
  apply adjoin.mono
  apply Set.image_mono
  intro a ha
  change (a : ℕ) < j + 1
  have : (a : ℕ) < j := ha
  omega

theorem kummerLayer_zero (N : IntermediateField L M) {m : ℕ} (y : Fin m → M) :
    kummerLayer N y 0 = N := by
  have : y '' {j | (j : ℕ) < 0} = ∅ := by
    rw [Set.image_eq_empty]
    ext j; simp
  rw [kummerLayer, this, adjoin_empty, sup_bot_eq]

theorem kummerLayer_succ (N : IntermediateField L M) {m : ℕ} (y : Fin m → M) (j : ℕ)
    (hj : j < m) : kummerLayer N y (j + 1) =
      adjoin L ((kummerLayer N y j : Set M) ∪ {y ⟨j, hj⟩}) := by
  apply le_antisymm
  · apply sup_le
    · exact (le_sup_left : N ≤ kummerLayer N y j).trans (fun x hx => subset_adjoin L _ (Or.inl hx))
    · rw [adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      have ha' : (a : ℕ) < j + 1 := ha
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha' with h | h
      · have hm : y a ∈ kummerLayer N y j := by
          apply le_sup_right (a := N)
          exact subset_adjoin L _ ⟨a, h, rfl⟩
        exact subset_adjoin L _ (Or.inl hm)
      · have : a = ⟨j, hj⟩ := Fin.ext h
        subst this; exact subset_adjoin L _ (Or.inr rfl)
  · rw [adjoin_le_iff]
    rintro x (hx | hx)
    · exact kummerLayer_le_succ N y j hx
    · rw [Set.mem_singleton_iff] at hx; subst hx
      apply le_sup_right (a := N)
      exact subset_adjoin L _ ⟨⟨j, hj⟩, (show j < j + 1 by omega), rfl⟩

theorem finiteDimensional_kummerLayer (N : IntermediateField L M) [FiniteDimensional L N] {m l : ℕ} (hl : 0 < l)
    (y : Fin m → M) (f : Fin m → N) (hy : ∀ i, y i ^ l = ((f i : N) : M)) (j : ℕ) :
    FiniteDimensional L (kummerLayer N y j) := by
  have hS : ∀ x ∈ y '' {a | (a : ℕ) < j}, IsIntegral L x := by
    rintro _ ⟨a, -, rfl⟩
    refine IsIntegral.of_pow hl ?_
    rw [hy]
    exact IsIntegral.map N.val (Algebra.IsIntegral.isIntegral (f a))
  haveI : Finite (y '' {a | (a : ℕ) < j}) := Set.Finite.to_subtype (Set.toFinite _)
  haveI := finiteDimensional_adjoin hS
  exact IntermediateField.finiteDimensional_sup _ _

end G
end PadicSections
