import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Statements

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2R4Fin_leLayerGroup {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace k₁ L} (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    [FiniteDimensional L N] : grdOneH0 (l := l) N ≤ grdOneH N := by
  apply Subgroup.topologicalClosure_minimal _ _ (IntermediateField.fixingSubgroup_isClosed N)
  rw [Subgroup.closure_le]
  rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨hx, -⟩)
  · exact Subgroup.pow_mem _ hh l
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hb)
  · exact hx

theorem grdOne2R4Fin_fin {k₁ F : Type} [Field k₁] [Field F] (ι : k₁ →+* F) (O : ValuationSubring k₁)
    (gN : ℤ) (h : ∀ (m : ℕ) (w : Fin m → ValuationSubring F), Function.Injective w →
      ∀ gs : Fin m → ℤ, (∀ i, grdOneGood ι O (w i) (gs i)) → ∑ i, gs i ≤ gN) :
    {v : ValuationSubring F | ∃ gv : ℤ, 1 ≤ gv ∧ grdOneGood ι O v gv}.Finite := by
  classical
  by_contra hinf
  obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (gN.toNat + 1)
  let e : Fin t.card ≃ t := t.equivFin.symm
  have hmem : ∀ i, ∃ gv : ℤ, 1 ≤ gv ∧ grdOneGood ι O (e i).1 gv := fun i => hts (e i).2
  let gs : Fin t.card → ℤ := fun i => Classical.choose (hmem i)
  have hgs : ∀ i, 1 ≤ gs i ∧ grdOneGood ι O (e i).1 (gs i) := fun i => Classical.choose_spec (hmem i)
  have hs := h t.card (fun i => (e i).1) (fun i j hij => e.injective (Subtype.ext hij)) gs
    (fun i => (hgs i).2)
  have hlow : ((t.card : ℕ) : ℤ) ≤ ∑ i, gs i := by
    have : ∑ _i : Fin t.card, (1 : ℤ) ≤ ∑ i, gs i := Finset.sum_le_sum fun i _ => (hgs i).1
    simpa using this
  have hc : ((t.card : ℕ) : ℤ) = (gN.toNat : ℤ) + 1 := by rw [htc]; push_cast; ring
  have : gN ≤ (gN.toNat : ℤ) := Int.self_le_toNat gN
  omega

end G
end PadicSections
