import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Translation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.MultiplicationPullback
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.DenominatorRatio
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.ZerosUnderReduction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem div_eq_div_mul_div_of_middle_ne_zero {Ω : Type} [Field Ω] {a u w : Ω} (hu : u ≠ 0) : a / w = a / u * (u / w) := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp

theorem mul_div_eq_div_mul_inv_mul_div {Ω : Type} [Field Ω] {a u w κ χ : Ω} (hu : u ≠ 0) (hκ : κ ≠ 0) :
    χ * a / w = a / u * (κ⁻¹ * (κ * (χ * u) / w)) := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp

theorem div_eq_div_mul_mul_mul_div {Ω : Type} [Field Ω] {a u w c : Ω} (hu : c * u ≠ 0) :
    a / w = a / (c * u) * (c * (u / w)) := by
  have hc : c ≠ 0 := left_ne_zero_of_mul hu
  have hu' : u ≠ 0 := right_ne_zero_of_mul hu
  by_cases hw : w = 0
  · simp [hw]
  · field_simp

theorem bicharacter_add_right {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (y : T.Λ)
    (a b : T.M) : T.χv y (a + b) = T.χv y a * T.χv y b := by
  unfold ThetaVarietyData.χv
  rw [map_add, toMul_add, Units.val_mul]

theorem s0c_of (hC0 : C0) : ThetaFunctionFirstStatement → S0c := by
  intro hN p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL
  have hfix := ((hC0 p K k Ω hp hU).2.1 L hL).2
  refine ⟨fun n A B f hn hA hB hf => ⟨?_, ?_, ?_, fun X y hy => section_quasi_periodic hp hU T hT L hL hn hA hf X y hy⟩,
    fun m A hm hpm hA => theta_nsmul_add_mem_sections hN hp hU T hT L hL m A hm hpm hA⟩
  · rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq]
    intro B'' hB'' hs''
    apply ThetaVarietyData.isRationalPeriodicFunction_of_locally
    intro F
    obtain ⟨C, hC, hsC, hFC⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A (F.image (· + B)) hA
    have hC' : ∀ i, T.IsFixedOverSubfield L (C i + B) := fun i => ThetaVarietyData.fixed_add_intermediateField T (hC i) hB
    have hsC' : ∑ i, (C i + B) = A + n • B := by
      rw [Finset.sum_add_distrib, hsC, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hR := regular_denominator_ratio hN hp hU T hT L hL hn (fun i => C i + B) B'' hC' hB''
      (by rw [hsC', hs''])
    have R := ThetaVarietyData.isRationalPeriodicFunction_mul T (ThetaVarietyData.isRationalPeriodicFunction_translate T hT hL hfix hB (hf C hC hsC)) hR
    refine ⟨_, _, R, fun X hX => ⟨?_, ?_⟩⟩
    · have hu : T.ThetaTranslateProduct C (X + B) ≠ 0 := hFC _ (Finset.mem_image_of_mem _ hX)
      have eD : T.ThetaTranslateProduct (fun i => C i + B) X = T.ThetaTranslateProduct C (X + B) := by
        simp only [ThetaVarietyData.ThetaTranslateProduct]; exact Finset.prod_congr rfl fun i _ => by congr 1; abel
      show f (X + B) / T.ThetaTranslateProduct B'' X = _
      rw [eD]
      exact div_eq_div_mul_div_of_middle_ne_zero hu
    · intro hd
      exact mul_ne_zero (hFC _ (Finset.mem_image_of_mem _ hX)) hd
  · intro y hy hyL
    rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq]
    intro B'' hB'' hs''
    apply ThetaVarietyData.isRationalPeriodicFunction_of_locally
    intro F
    obtain ⟨C, hC, hsC, hFC⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A (insert 0 F) hA
    let i0 : Fin n := ⟨0, by omega⟩
    have hC' : ∀ i, T.IsFixedOverSubfield L (Function.update C i0 (C i0 + y) i) := by
      intro i
      by_cases hi : i = i0
      · rw [hi, Function.update_self]; exact ThetaVarietyData.fixed_add_intermediateField T (hC i0) hyL
      · rw [Function.update_of_ne hi]; exact hC i
    have hR := regular_denominator_ratio hN hp hU T hT L hL hn (Function.update C i0 (C i0 + y)) B'' hC' hB''
      (by rw [sum_update_add₂, hsC, hs''])
    have h0 : T.ϑ (C i0) ≠ 0 := by
      have := Finset.prod_ne_zero_iff.1 (hFC 0 (Finset.mem_insert_self _ _)) i0 (Finset.mem_univ _)
      rwa [zero_add] at this
    let κ : Ω := T.ϑ (C i0 + y) / T.ϑ (C i0)
    have hκL : κ ∈ L := div_mem (hT.o6a L hL _ (ThetaVarietyData.fixed_add_intermediateField T (hC i0) hyL)).1
      (hT.o6a L hL _ (hC i0)).1
    let c0 : Ω := ((T.c ⟨y, hy⟩ : Ωˣ) : Ω)
    have h2 : T.ϑ (C i0 + y) = c0 * T.χv ⟨y, hy⟩ (C i0) * T.ϑ (C i0) := hT.o1 (C i0) ⟨y, hy⟩
    have hκ : κ = c0 * T.χv ⟨y, hy⟩ (C i0) := by
      simp only [κ]; rw [h2]; field_simp
    have hκ0 : κ ≠ 0 := by
      rw [hκ]; exact mul_ne_zero (Units.ne_zero _) (by simp only [ThetaVarietyData.χv]; exact Units.ne_zero _)
    have R := ThetaVarietyData.isRationalPeriodicFunction_mul T (hf C hC hsC) (ThetaVarietyData.isRationalPeriodicFunction_const_mul T κ⁻¹ (inv_mem hκL) hR)
    refine ⟨_, _, R, fun X hX => ⟨?_, ?_⟩⟩
    · have hu : T.ThetaTranslateProduct C X ≠ 0 := hFC X (Finset.mem_insert_of_mem hX)
      have ht : T.ϑ (X + C i0) ≠ 0 := Finset.prod_ne_zero_iff.1 hu i0 (Finset.mem_univ _)
      have key : T.ThetaTranslateProduct (Function.update C i0 (C i0 + y)) X = κ * (T.χx y X * T.ThetaTranslateProduct C X) := by
        apply mul_right_cancel₀ ht
        rw [thetaProd_update_mul_theta]
        have h1 : T.ϑ (X + (C i0 + y)) = c0 * T.χv ⟨y, hy⟩ (X + C i0) * T.ϑ (X + C i0) := by
          rw [← add_assoc]; exact hT.o1 (X + C i0) ⟨y, hy⟩
        rw [h1, bicharacter_add_right, hκ]
        simp only [ThetaVarietyData.χx, dif_pos hy]
        ring
      show T.χx y X * f X / T.ThetaTranslateProduct B'' X = _
      rw [key]
      exact mul_div_eq_div_mul_inv_mul_div hu hκ0
    · intro hd
      exact mul_ne_zero (hFC X (Finset.mem_insert_of_mem hX)) hd
  · rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq]
    intro B'' hB'' hs''
    apply ThetaVarietyData.isRationalPeriodicFunction_of_locally
    intro F
    obtain ⟨C, hC, hsC, hFC⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A (F.image (fun X => -X)) hA
    obtain ⟨ε, hε⟩ := hT.o3
    have hC' : ∀ i, T.IsFixedOverSubfield L (-C i) := fun i => ThetaVarietyData.fixed_neg_intermediateField T (hC i)
    have hR := regular_denominator_ratio hN hp hU T hT L hL hn (fun i => -C i) B'' hC' hB''
      (by rw [Finset.sum_neg_distrib, hsC, hs''])
    let c : Ω := ((ε : ℤ) : Ω) ^ n
    have hcL : c ∈ L := pow_mem (intCast_mem L _) n
    have R := ThetaVarietyData.isRationalPeriodicFunction_mul T (ThetaVarietyData.isRationalPeriodicFunction_comp_neg T hT (hf C hC hsC))
      (ThetaVarietyData.isRationalPeriodicFunction_const_mul T c hcL hR)
    refine ⟨_, _, R, fun X hX => ⟨?_, ?_⟩⟩
    · have hu : T.ThetaTranslateProduct C (-X) ≠ 0 := hFC _ (Finset.mem_image_of_mem _ hX)
      have eN : T.ThetaTranslateProduct C (-X) = c * T.ThetaTranslateProduct (fun i => -C i) X := by
        simp only [ThetaVarietyData.ThetaTranslateProduct, c]
        have e1 : ∀ i, T.ϑ (-X + C i) = ((ε : ℤ) : Ω) * T.ϑ (X + -C i) := fun i => by
          rw [show -X + C i = -(X + -C i) by abel, hε]
        rw [Finset.prod_congr rfl (fun i _ => e1 i), Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      show f (-X) / T.ThetaTranslateProduct B'' X = _
      rw [eN] at hu ⊢
      exact div_eq_div_mul_mul_mul_div hu
    · intro hd
      exact mul_ne_zero (hFC _ (Finset.mem_image_of_mem _ hX)) hd

end PadicSections.G.ThetaVarieties
