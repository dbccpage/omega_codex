import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LabelledPlacesSnoc

open B FrattiniFrame TowerRestriction

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem labelledPlaces_snoc {n s : ℕ} (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) (x : HPlace k L) :
    labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L) = insert x (labelledPlaces S P) := by
  unfold labelledPlaces
  rw [Fin.range_snoc, Set.union_insert]

theorem labelledPlaces_finite {n s : ℕ} (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) :
    (labelledPlaces S P).Finite :=
  (Set.finite_range S).union (Set.finite_range P)

theorem not_mem_labelledPlaces {n s : ℕ} (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) (x : HPlace k L)
    (hinj : Function.Injective (Fin.snoc P x : Fin (s + 1) → HPlace k L))
    (hoff : ∀ a c, (Fin.snoc P x : Fin (s + 1) → HPlace k L) a ≠ S c) : x ∉ labelledPlaces S P := by
  rintro (⟨c, hc⟩ | ⟨a, ha⟩)
  · exact hoff (Fin.last s) c (by rw [Fin.snoc_last]; exact hc.symm)
  · have h1 : (Fin.snoc P x : Fin (s + 1) → HPlace k L) (Fin.castSucc a) =
        (Fin.snoc P x : Fin (s + 1) → HPlace k L) (Fin.last s) := by
      rw [Fin.snoc_castSucc, Fin.snoc_last]; exact ha
    exact (Fin.castSucc_lt_last a).ne (hinj h1)

theorem labAt_snoc_ne {n s : ℕ} (S : Fin n → HPlace k L) (P : Fin s → HPlace k L)
    (x : HPlace k L) (i : ℕ) (hi : i ≠ n + s) :
    labAt S (Fin.snoc P x : Fin (s + 1) → HPlace k L) i = labAt S P i := by
  unfold labAt
  by_cases h : i < n
  · simp only [dif_pos h]
  · simp only [dif_neg h]
    by_cases h' : i - n < s
    · have h'' : i - n < s + 1 := by omega
      rw [dif_pos h'', dif_pos h']
      have : (⟨i - n, h''⟩ : Fin (s + 1)) = Fin.castSucc ⟨i - n, h'⟩ := rfl
      rw [this, Fin.snoc_castSucc]
    · have h'' : ¬ i - n < s + 1 := by omega
      rw [dif_neg h'', dif_neg h']

theorem labAt_last {n s : ℕ} (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) (x : HPlace k L) :
    labAt S (Fin.snoc P x : Fin (s + 1) → HPlace k L) (n + s) = some x := by
  unfold labAt
  have h : ¬ n + s < n := by omega
  have h' : n + s - n < s + 1 := by omega
  rw [dif_neg h, dif_pos h']
  have : (⟨n + s - n, h'⟩ : Fin (s + 1)) = Fin.last s := by ext; simp
  rw [this, Fin.snoc_last]

theorem labAt_none {n s : ℕ} (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) :
    labAt S P (n + s) = none := by
  unfold labAt
  have h : ¬ n + s < n := by omega
  have h' : ¬ n + s - n < s := by omega
  rw [dif_neg h, dif_neg h']

theorem above_comap (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) (h : Above k L A l W₁ W₀) :
    W₁.1.comap (algebraMap L _) = W₀.1.comap (algebraMap L _) := by
  ext z
  simp only [ValuationSubring.mem_comap]
  exact h (algebraMap L _ z) (algebraMap L _ z)
    ((IntermediateField.coe_algebraMap_apply _ z).trans (IntermediateField.coe_algebraMap_apply _ z).symm)

end LabelledPlacesSnoc
end G
end PadicSections
