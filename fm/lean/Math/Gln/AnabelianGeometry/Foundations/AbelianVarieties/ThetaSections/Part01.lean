import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.DenominatorRatio
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem mul_div_eq_div_mul_div_mul_mul_div {Ω : Type} [Field Ω] {a b u v w : Ω} (hu : u ≠ 0) (hv : v ≠ 0) :
    a * b / w = a / u * (b / v) * (u * v / w) := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp

theorem mul_div_eq_div_mul_mul_div {Ω : Type} [Field Ω] {a t u w : Ω} (hu : u ≠ 0) :
    a * t / w = a / u * (u * t / w) := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp

theorem thetaProd_append {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {n n' : ℕ}
    (B : Fin n → T.M) (C : Fin n' → T.M) (X : T.M) :
    T.ThetaTranslateProduct (Fin.append B C) X = T.ThetaTranslateProduct B X * T.ThetaTranslateProduct C X := by
  unfold ThetaVarietyData.ThetaTranslateProduct
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem sum_fin_append {M : Type} [AddCommGroup M] {n n' : ℕ} (B : Fin n → M) (C : Fin n' → M) :
    ∑ i, Fin.append B C i = ∑ i, B i + ∑ i, C i := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem s0a_of : ThetaFunctionFirstStatement → S0a := by
  intro hN p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n B hn hB
    rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq]
    intro B' hB' hs
    exact regular_denominator_ratio hN hp hU T hT L hL hn B B' hB hB' hs.symm
  · intro n n' A A' f f' hn hn' hA hA' hf hf'
    rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq] at hf hf' ⊢
    intro B'' hB'' hs''
    apply ThetaVarietyData.isRationalPeriodicFunction_of_locally
    intro F
    obtain ⟨B, hB, hsB, hFB⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A F hA
    obtain ⟨C, hC, hsC, hFC⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n' hn' A' F hA'
    have hBC : ∀ i, T.IsFixedOverSubfield L (Fin.append B C i) := by
      intro i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · simp only [Fin.append_left]; exact hB a
      · simp only [Fin.append_right]; exact hC a
    have hR := regular_denominator_ratio hN hp hU T hT L hL (by omega) (Fin.append B C) B'' hBC hB''
      (by rw [sum_fin_append, hsB, hsC, hs''])
    have R := ThetaVarietyData.isRationalPeriodicFunction_mul T (ThetaVarietyData.isRationalPeriodicFunction_mul T (hf B hB hsB) (hf' C hC hsC)) hR
    refine ⟨_, _, R, fun X hX => ⟨?_, ?_⟩⟩
    · simp only [Pi.mul_apply, thetaProd_append]
      exact mul_div_eq_div_mul_div_mul_mul_div (hFB X hX) (hFC X hX)
    · intro hd
      exact mul_ne_zero (mul_ne_zero (hFB X hX) (hFC X hX)) hd
  · intro n A B f hn hA hB hf
    rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq] at hf ⊢
    intro B'' hB'' hs''
    apply ThetaVarietyData.isRationalPeriodicFunction_of_locally
    intro F
    obtain ⟨C, hC, hsC, hFC⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A F hA
    have hCB : ∀ i, T.IsFixedOverSubfield L (Fin.append C ![B] i) := by
      intro i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · simp only [Fin.append_left]; exact hC a
      · simp only [Fin.append_right]; fin_cases a; simpa using hB
    have hR := regular_denominator_ratio hN hp hU T hT L hL (by omega) (Fin.append C ![B]) B'' hCB hB''
      (by rw [sum_fin_append, hsC, hs'']; simp)
    have R := ThetaVarietyData.isRationalPeriodicFunction_mul T (hf C hC hsC) hR
    refine ⟨_, _, R, fun X hX => ⟨?_, ?_⟩⟩
    · have e : T.ThetaTranslateProduct (Fin.append C ![B]) X = T.ThetaTranslateProduct C X * T.ϑ (X + B) := by
        rw [thetaProd_append]; simp [ThetaVarietyData.ThetaTranslateProduct]
      simp only [e]
      exact mul_div_eq_div_mul_mul_div (hFC X hX)
    · intro hd
      exact mul_ne_zero (hFC X hX) hd
  · intro n A F hn hA
    exact exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A F hA

end PadicSections.G.ThetaVarieties
