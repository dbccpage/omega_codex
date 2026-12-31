import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.PlacesAbove

namespace PadicSections
namespace G

open B

theorem mem_kummerPlacesAbove_of_dvd {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] (hF : IsFunField k F) (hE : IsFunField k E)
    {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E}
    (hy : y ^ l = algebraMap F E f) (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F}
    (hD : IsDivOf k F f D) (V0 : HPlace k F) (h0 : (l : ℤ) ∣ D V0) :
    ∀ W : HPlace k E, FunctionFieldPlaceLiesOver W V0 → W ∈ KummerPlacesAbove hF hE hl hlk hf hy hadj hD V0 := by
  classical
  obtain ⟨-, hUF, hDF, -, -, hdF, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hUE, hDE, -, -, hdE, -⟩ := PadicSections.V.CBaseT_base k E hE
  obtain ⟨-, hrk⟩ := finrank_eq_prime_of_adjoin_root hl hf hy hadj
  set TV := KummerPlacesAbove hF hE hl hlk hf hy hadj hD
  obtain ⟨t, ht⟩ := hUF V0
  have hvt : V0.1.valuation t ≠ 0 := Voc_unif_ne_zero V0 ht
  have ht0 : t ≠ 0 := by rintro rfl; exact hvt (by simp)
  set x : F := t⁻¹
  have hx0 : x ≠ 0 := inv_ne_zero ht0
  obtain ⟨Dx, hx⟩ := hDF x hx0
  obtain ⟨DxE, hxE⟩ := hDE (algebraMap F E x) ((map_ne_zero _).2 hx0)
  have hD0 : Dx V0 = -1 := by
    have e := hx V0 t ht
    rw [map_inv₀, ← zpow_neg_one] at e
    exact (eq_of_zpow_eq_of_lt_one hvt ht.1 e).symm
  set NF := DivisorNegPart Dx
  set NE := DivisorNegPart DxE
  have hNF0 : NF V0 = 1 := by rw [divisorNegPart_apply, hD0]; rfl
  have hNFnn : ∀ V, 0 ≤ NF V := fun V => divisorNegPart_nonneg Dx V
  have hNEnn : ∀ W, 0 ≤ NE W := fun W => divisorNegPart_nonneg DxE W
  set T := NF.support.biUnion TV
  have hdisj : (NF.support : Set (HPlace k F)).PairwiseDisjoint TV := by
    intro V _ V' _ hne
    refine Finset.disjoint_left.2 fun W hW hW' => hne ?_
    exact placeLiesOver_unique_below (kummerPlacesAbove_over hF hE hl hlk hf hy hadj hD V W hW)
      (kummerPlacesAbove_over hF hE hl hlk hf hy hadj hD V' W hW')
  have hsumT : ∑ W ∈ T, NE W = l * ∑ V ∈ NF.support, NF V := by
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ => kummerPlacesAbove_val hF hE hl hlk hf hy hadj hD V hx hxE
  have hV0 : V0 ∈ NF.support := by rw [Finsupp.mem_support_iff, hNF0]; exact one_ne_zero
  have hM1 : 1 ≤ ∑ V ∈ NF.support, NF V :=
    hNF0 ▸ Finset.single_le_sum (fun V _ => hNFnn V) hV0
  have hval1 : ∀ W : HPlace k E, FunctionFieldPlaceLiesOver W V0 → NE W = 1 := by
    intro W hW
    rw [divisorNegPart_apply, divisor_algebraMap_apply_eq_of_liesOver hF hE hl.pos hlk hy hadj hD h0 hW hx hxE, hD0]; rfl
  obtain ⟨W1, hW1⟩ := exists_place_liesOver₂ (E := E) V0
  have hW1s : W1 ∈ NE.support := by rw [Finsupp.mem_support_iff, hval1 W1 hW1]; exact one_ne_zero
  have hME1 : 1 ≤ ∑ W ∈ NE.support, NE W :=
    hval1 W1 hW1 ▸ Finset.single_le_sum (fun W _ => hNEnn W) hW1s
  have hdegF := degreeEqPoleDegree_holds k F hF x (DivisorPosPart₂ Dx) NF (∑ V ∈ NF.support, NF V).toNat
    (divisorPosPart₂_nonneg Dx) (divisorNegPart_nonneg Dx) (divisorPosPart_eq_zero_or_divisorNegPart_eq_zero Dx)
    (by rw [deg_eq_sum_support_of_deg_one₂ hdF]; omega) (by omega) (by rw [← eq_divisorPosPart_sub_divisorNegPart]; exact hx)
  have hdegE := degreeEqPoleDegree_holds k E hE (algebraMap F E x) (DivisorPosPart₂ DxE) NE
    (∑ W ∈ NE.support, NE W).toNat
    (divisorPosPart₂_nonneg DxE) (divisorNegPart_nonneg DxE) (divisorPosPart_eq_zero_or_divisorNegPart_eq_zero DxE)
    (by rw [deg_eq_sum_support_of_deg_one₂ hdE]; omega) (by omega) (by rw [← eq_divisorPosPart_sub_divisorNegPart]; exact hxE)
  have htow := functionDegree_algebraMap_eq_finrank_mul (k := k) (E := E) x
  rw [hdegE, hdegF, hrk] at htow
  have hEq : ∑ W ∈ NE.support, NE W = ∑ W ∈ T, NE W := by
    rw [hsumT]
    have h1 : ((∑ W ∈ NE.support, NE W).toNat : ℤ) =
        (l : ℤ) * ((∑ V ∈ NF.support, NF V).toNat : ℤ) := by exact_mod_cast htow
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h1
    exact h1
  have hU : ∑ W ∈ NE.support, NE W = ∑ W ∈ NE.support ∪ T, NE W := by
    refine Finset.sum_subset Finset.subset_union_left fun W _ hW => ?_
    exact Finsupp.notMem_support_iff.1 hW
  have hsd := Finset.sum_sdiff (f := fun W => NE W) (Finset.subset_union_right (s₁ := NE.support) (s₂ := T))
  have hz : ∑ W ∈ (NE.support ∪ T) \ T, NE W = 0 := by linarith
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun W _ => hNEnn W).1 hz
  intro W hW
  have hWT : W ∈ T := by
    by_contra hn
    have := hz' W (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (by
      rw [Finsupp.mem_support_iff, hval1 W hW]; exact one_ne_zero), hn⟩)
    rw [hval1 W hW] at this
    exact one_ne_zero this
  obtain ⟨V, -, hWV⟩ := Finset.mem_biUnion.1 hWT
  have := placeLiesOver_unique_below (kummerPlacesAbove_over hF hE hl hlk hf hy hadj hD V W hWV) hW
  rwa [this] at hWV

end G
end PadicSections
