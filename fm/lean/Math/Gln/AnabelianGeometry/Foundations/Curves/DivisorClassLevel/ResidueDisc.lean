import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.ConstantPoints

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem reducedUniformizer_disc {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
    [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L) (hF : B.IsFunField κ F)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {y : B.HPlace k L} {π : L} (hπ : B.IsUnif y π)
    {H : F} (hHu : H ∈ u) (hrd : rd ⟨H, hHu⟩ = π) (hreg : ∀ x, rp x = y → H ∈ x.1)
    {x₁ : B.HPlace κ F} (hx₁ : rp x₁ = y) (hz : x₁.1.valuation H < 1) :
    ∀ x, rp x = y → dvF κ H x = if x = x₁ then 1 else 0 := by
  have hπ0 : π ≠ 0 := fun h => B.Voc_unif_ne_zero y hπ (by simp [h])
  have hrd0 : rd ⟨H, hHu⟩ ≠ 0 := hrd ▸ hπ0
  have hH0 : H ≠ 0 := by
    intro h
    have : (⟨H, hHu⟩ : u) = 0 := Subtype.ext h
    rw [this, map_zero] at hrd0; exact hrd0 rfl
  obtain ⟨-, hu, -⟩ := PadicSections.V.CBaseT_base κ F hF
  have hD := RiemannRochSpaceMembership.isDivOf_functionDivisor hF hH0
  have h6 := hR.2.2.2.2.2.1 ⟨H, hHu⟩ hrd0
  rw [hrd] at h6
  have hy1 : dvF k π y = 1 := by
    have h := RiemannRochSpaceMembership.isDivOf_functionDivisor hL hπ0 y π hπ
    have hp : 0 < y.1.valuation π := DivisorDegreeElementary.unif_pos hπ
    have h1 : y.1.valuation π ^ (1 : ℤ) = y.1.valuation π ^ (dvF k π y) := by rw [zpow_one]; exact h
    exact ((zpow_right_injective₀ hp (ne_of_lt hπ.1)) h1).symm
  have hnn : ∀ x, rp x = y → 0 ≤ dvF κ H x := by
    intro x hx
    obtain ⟨t, ht⟩ := hu x
    have h1 := hD x t ht
    have h2 : x.1.valuation H ≤ 1 := (x.1.valuation_le_one_iff _).2 (hreg x hx)
    rw [h1] at h2
    exact (zpow_le_one_iff_right_of_lt_one₀ (DivisorDegreeElementary.unif_pos ht) ht.1).1 h2
  have hpos : 0 < dvF κ H x₁ := by
    obtain ⟨t, ht⟩ := hu x₁
    have h1 := hD x₁ t ht
    rw [h1] at hz
    exact (zpow_lt_one_iff_right_of_lt_one₀ (DivisorDegreeElementary.unif_pos ht) ht.1).1 hz
  set D := dvF κ H with hDdef
  have hs : (Finsupp.mapDomain rp D) y = 1 := by rw [← h6, hy1]
  rw [Finsupp.mapDomain, Finsupp.sum_apply] at hs
  simp only [Finsupp.single_apply] at hs
  set T : B.HPlace κ F → ℤ := fun x => if rp x = y then D x else 0 with hT
  have hTn : ∀ x, 0 ≤ T x := fun x => by
    simp only [hT]; split_ifs with h; exacts [hnn x h, le_rfl]
  have hs' : ∑ x ∈ D.support, T x = 1 := hs
  have hx₁m : x₁ ∈ D.support := Finsupp.mem_support_iff.2 (ne_of_gt hpos)
  rw [← Finset.add_sum_erase _ _ hx₁m] at hs'
  have hTx₁ : T x₁ = D x₁ := by simp [hT, hx₁]
  have hrest : 0 ≤ ∑ x ∈ D.support.erase x₁, T x := Finset.sum_nonneg fun x _ => hTn x
  have hD1 : D x₁ = 1 := by omega
  have hzero : ∑ x ∈ D.support.erase x₁, T x = 0 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hTn x)] at hzero
  intro x hx
  by_cases hxx : x = x₁
  · subst hxx; simp [hD1]
  · rw [if_neg hxx]
    by_cases hm : x ∈ D.support
    · have := hzero x (Finset.mem_erase.2 ⟨hxx, hm⟩)
      simpa [hT, hx] using this
    · exact Finsupp.notMem_support_iff.1 hm

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
