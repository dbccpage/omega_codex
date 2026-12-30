import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem divisor_deg_add₁₆ (D D' : B.HDiv K F) :
    B.HDiv.deg (D + D') = B.HDiv.deg D + B.HDiv.deg D' :=
  (B.degHom K F).map_add D D'

theorem divisor_deg_single_one₄ (V : B.HPlace K F) (hd : V.deg = 1) :
    B.HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hd]
  simp

theorem divisor_deg_sum_single (hd : ∀ V : B.HPlace K F, V.deg = 1) {n : ℕ} (R : Fin n → B.HPlace K F) :
    B.HDiv.deg (∑ i, Finsupp.single (R i) (1 : ℤ)) = n := by
  have := map_sum (B.degHom K F) (fun i => Finsupp.single (R i) (1 : ℤ)) Finset.univ
  change B.HDiv.deg _ = ∑ i, B.HDiv.deg _ at this
  rw [this]
  simp [divisor_deg_single_one₄ _ (hd _)]

theorem card_zeros_le_divisor_deg (hU : ∀ V : B.HPlace K F, ∃ t, B.IsUnif V t)
    (hd : ∀ V : B.HPlace K F, V.deg = 1) {k : F} {Dk E : B.HDiv K F}
    (hDk : B.IsDivOf K F k Dk) (hdeg : B.HDiv.deg Dk = 0) (hL : B.InL E k)
    (Bs : Finset (B.HPlace K F)) (hB : ∀ W ∈ Bs, E W = 0 ∧ W.1.valuation k < 1) :
    (Bs.card : ℤ) ≤ B.HDiv.deg E := by
  have hG0 : ∀ V, 0 ≤ (Dk + E) V := fun V => by
    obtain ⟨t, ht⟩ := hU V
    have := neg_le_ord_of_inL hDk hL V ht
    rw [Finsupp.add_apply]; linarith
  have hG1 : ∀ W ∈ Bs, 1 ≤ (Dk + E) W := fun W hW => by
    obtain ⟨t, ht⟩ := hU W
    have := one_le_ord_of_valuation_lt_one hDk W ht (hB W hW).2
    rw [Finsupp.add_apply, (hB W hW).1]; linarith
  have hdegG : B.HDiv.deg (Dk + E) = B.HDiv.deg E := by
    rw [divisor_deg_add₁₆, hdeg, zero_add]
  have hsum : B.HDiv.deg (Dk + E) = ∑ V ∈ (Dk + E).support, (Dk + E) V := by
    unfold B.HDiv.deg Finsupp.sum
    refine Finset.sum_congr rfl fun V _ => ?_
    show (Dk + E) V * (V.deg : ℤ) = _
    rw [hd V]; simp
  rw [← hdegG, hsum]
  have hsub : Bs ⊆ (Dk + E).support := fun W hW => by
    rw [Finsupp.mem_support_iff]; have := hG1 W hW; omega
  calc (Bs.card : ℤ) = ∑ W ∈ Bs, (1 : ℤ) := by simp
    _ ≤ ∑ W ∈ Bs, (Dk + E) W := Finset.sum_le_sum hG1
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun V _ _ => hG0 V)

end K
end PadicSections

end
