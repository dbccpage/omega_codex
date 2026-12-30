import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Part02

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem constantReduction_divisor_places (hL : B.IsFunField k L) (hF : B.IsFunField κ F) {w : ValuationSubring κ}
    {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (y : B.HPlace k L) {π : L} (hπ : B.IsUnif y π) {a : κ}
    (ha : w.valuation a < 1) (x₀ : B.HPlace κ F) (hx₀ : rp x₀ = y)
    (hv : x₀.1.valuation (algebraMap L F π - algebraMap κ F a) < 1) (x : B.HPlace κ F)
    (hx : rp x = y) :
    dvF κ (algebraMap L F π - algebraMap κ F a) x = if x = x₀ then 1 else 0 := by
  obtain ⟨hπu, hrdπ⟩ := hR.2.2.1 π
  have hau : algebraMap κ F a ∈ u := (constantReduction_mem hR a).2 ((w.valuation_le_one_iff a).1 ha.le)
  set F1 : u := ⟨_, hπu⟩ - ⟨_, hau⟩ with hyp156
  have hF1 : (F1 : F) = algebraMap L F π - algebraMap κ F a := rfl
  have hrdF : rd F1 = π := by
    rw [hyp156, map_sub, hrdπ, constantReduction_rd0 hR _ ((constantReduction_vlt hR a).2 ha), sub_zero]
  have hπ0 := place_uniformizer_ne_zero y hπ
  have hF10 : algebraMap L F π - algebraMap κ F a ≠ 0 := by
    intro h
    have : F1 = 0 := Subtype.ext (by rw [hF1, h]; rfl)
    rw [this, map_zero] at hrdF
    exact hπ0 hrdF.symm
  have h6 := hR.2.2.2.2.2.1 F1 (by rw [hrdF]; exact hπ0)
  rw [hrdF, hF1] at h6
  have hy := congrArg (fun D => D y) h6
  rw [functionDivisor_uniformizer_eq_one hL y hπ, Finsupp.mapDomain, Finsupp.sum_apply] at hy
  simp only [Finsupp.single_apply] at hy
  unfold Finsupp.sum at hy
  dsimp only at hy
  set D := dvF κ (algebraMap L F π - algebraMap κ F a) with hDdef
  have hπy : π ∈ y.1 := (y.1.valuation_le_one_iff _).1 hπ.1.le
  have hmem : ∀ x' : B.HPlace κ F, rp x' = y → algebraMap L F π - algebraMap κ F a ∈ x'.1 := by
    intro x' hx'
    exact x'.1.sub_mem (hR.2.2.2.2.1 x' π (hx' ▸ hπy)).1 (x'.2.1 a)
  have hnn : ∀ x' ∈ D.support, 0 ≤ (if rp x' = y then D x' else 0) := by
    intro x' _
    split_ifs with h
    · exact (functionDivisor_nonneg_iff_mem hF x' hF10).2 (hmem x' h)
    · exact le_refl 0
  have hD0 : 0 < D x₀ := (functionDivisor_pos_iff_valuation_lt_one hF x₀ hF10).2 hv
  have hx0S : x₀ ∈ D.support := Finsupp.mem_support_iff.2 (ne_of_gt hD0)
  have hsplit := Finset.add_sum_erase D.support (fun x' => if rp x' = y then D x' else 0) hx0S
  simp only [hx₀, if_true] at hsplit
  have hrest : 0 ≤ ∑ x' ∈ D.support.erase x₀, (if rp x' = y then D x' else 0) :=
    Finset.sum_nonneg (fun x' hx' => hnn x' (Finset.mem_of_mem_erase hx'))
  have hD1 : D x₀ = 1 := by omega
  split_ifs with hxx
  · rw [hxx]; exact hD1
  · by_cases hxS : x ∈ D.support
    · have hle := Finset.single_le_sum (f := fun x' => if rp x' = y then D x' else 0)
        (fun x' hx' => hnn x' (Finset.mem_of_mem_erase hx')) (Finset.mem_erase.2 ⟨hxx, hxS⟩)
      simp only [hx, if_true] at hle
      have h0 := (functionDivisor_nonneg_iff_mem hF x hF10).2 (hmem x hx)
      rw [← hDdef] at h0
      omega
    · exact Finsupp.notMem_support_iff.1 hxS

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
