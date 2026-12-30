import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.DescendedFunction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.RegularityDescent

noncomputable section

open Classical

namespace PadicSections.G.ThetaSeparableDescent

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws PadicSections.G.ThetaTranslationOperators PadicSections.G.ThetaMultiplierRationality PadicSections.G.ThetaCocycleIdentities PadicSections.G.ThetaDescentRepresentative
  PadicSections.G.SeparableSplittingDescent

theorem thetaDescent_of_section_statements : S0a → S0b → S0c → S0d → Dv → C0 → ThetaFunctionThirdStatement := by
  intro hS0a hS0b hS0c _ hDv hC0 p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL m A f hm2 hpm hA hf htr
  obtain ⟨hs, -, hfl⟩ := hDv p K k Ω hp hU h T hT m hpm
  have hm2' : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow (by norm_num) m)
  have hyp275 := hS0c p K k Ω hp hU h T hT L hL
  have hyp274 := hS0a p K k Ω hp hU h T hT L hL
  have hF0 : T.IsFixedOverSubfield L (0 : T.M) := fun σ _ => smul_zero σ
  have hq : ∀ X, ∀ y ∈ T.Λ, f (X + y) = T.cx y ^ (m ^ 2) * T.χx y ((m ^ 2) • X + m • A) * f X :=
    fun X y hy => (hyp275.1 (m ^ 2) (m • A) 0 f hm2' (isRationalPoint_nsmul hA m) hF0 hf).2.2.2 X y hy
  have hE := translation_relation_on_torsion hU hT L hL m A f hfl hq htr
  have hg1 : descendedFunction m A f hs ∈ T.LevelOneThetaSections L A := by
    intro B' hB' Bv hBv hsum
    have hsum2 : Bv 0 + Bv 1 = A + B' := by rw [← hsum, Fin.sum_univ_two]
    have hth : ∀ i, (fun X => T.ϑ (m • X + Bv i)) ∈ T.Sec L (m ^ 2) (m • Bv i) :=
      fun i => hyp275.2 m (Bv i) hm2 hpm (hBv i)
    have hf1 : (fun X => f X * T.ϑ (m • X + B')) ∈ T.Sec L (m ^ 2 + m ^ 2) (m • A + m • B') :=
      hyp274.2.1 (m ^ 2) (m ^ 2) (m • A) (m • B') f _ hm2' hm2' (isRationalPoint_nsmul hA m)
        (isRationalPoint_nsmul hB' m) hf (hyp275.2 m B' hm2 hpm hB')
    have hf2 : (fun X => T.ThetaTranslateProduct Bv (m • X)) ∈ T.Sec L (m ^ 2 + m ^ 2) (m • A + m • B') := by
      have e : (fun X => T.ThetaTranslateProduct Bv (m • X)) =
          (fun X => T.ϑ (m • X + Bv 0)) * (fun X => T.ϑ (m • X + Bv 1)) := by
        funext X; simp [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two]
      rw [e, show m • A + m • B' = m • Bv 0 + m • Bv 1 by rw [← smul_add, ← smul_add, hsum2]]
      exact hyp274.2.1 (m ^ 2) (m ^ 2) (m • Bv 0) (m • Bv 1) _ _ hm2' hm2'
        (isRationalPoint_nsmul (hBv 0) m) (isRationalPoint_nsmul (hBv 1) m) (hth 0) (hth 1)
    have hR := (hS0b p K k Ω hp hU h T hT L hL (m ^ 2 + m ^ 2) (m • A + m • B') _ (by omega)
      (isRationalPoint_add (isRationalPoint_nsmul hA m) (isRationalPoint_nsmul hB' m)) hf1).2.2.2 _ hf2
    refine regular_descend_nsmul hp hU hT hC0 L hL m hpm hs (T.ThetaTranslateProduct Bv)
      (fun Y => descendedFunction m A f hs Y * T.ϑ (Y + B') / T.ThetaTranslateProduct Bv Y)
      (fun X => f X * T.ϑ (m • X + B') / T.ThetaTranslateProduct Bv (m • X)) ?_ ?_ hR
    · intro X y hy
      rw [descendedFunction_nsmul_add hT m A f hs hE X y hy]
      have eB : m • X + y + B' = (m • X + B') + y := by abel
      have eD : ∀ Z : T.M, T.ThetaTranslateProduct Bv (Z + y) =
          (T.cx y * T.cx y * (T.χx y (Z + Bv 0) * T.χx y (Z + Bv 1))) * T.ThetaTranslateProduct Bv Z := by
        intro Z
        simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two]
        rw [add_right_comm Z y (Bv 0), add_right_comm Z y (Bv 1), theta_add hT hy,
          theta_add hT hy]
        ring
      rw [eB, theta_add hT hy, eD]
      have key : T.χx y (m • X + A) * T.χx y (m • X + B') =
          T.χx y (m • X + Bv 0) * T.χx y (m • X + Bv 1) := by
        rw [← chi_add_right T hy, ← chi_add_right T hy]
        congr 1
        rw [show m • X + Bv 0 + (m • X + Bv 1) = m • X + m • X + (Bv 0 + Bv 1) by abel, hsum2]
        abel
      have hu : T.cx y * T.cx y * (T.χx y (m • X + Bv 0) * T.χx y (m • X + Bv 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (c_ne_zero T y) (c_ne_zero T y))
          (mul_ne_zero (chi_ne_zero T _ _) (chi_ne_zero T _ _))
      calc T.cx y * T.χx y (m • X + A) * f X * (T.cx y * T.χx y (m • X + B') * T.ϑ (m • X + B')) /
            (T.cx y * T.cx y * (T.χx y (m • X + Bv 0) * T.χx y (m • X + Bv 1)) * T.ThetaTranslateProduct Bv (m • X))
          = T.cx y * T.cx y * (T.χx y (m • X + A) * T.χx y (m • X + B')) *
              (f X * T.ϑ (m • X + B')) /
            (T.cx y * T.cx y * (T.χx y (m • X + Bv 0) * T.χx y (m • X + Bv 1)) * T.ThetaTranslateProduct Bv (m • X)) := by
            ring
        _ = f X * T.ϑ (m • X + B') / T.ThetaTranslateProduct Bv (m • X) := by
            rw [key]; exact mul_div_mul_left _ _ hu
    · intro X y hy hne hz
      apply hne
      simp only [ThetaVarietyData.ThetaTranslateProduct] at hz ⊢
      rw [Finset.prod_eq_zero_iff] at hz ⊢
      obtain ⟨i, -, hi⟩ := hz
      exact ⟨i, Finset.mem_univ _, by rw [add_right_comm, theta_add hT hy, hi, mul_zero]⟩
  obtain ⟨a, ha, hga⟩ := hT.o10 L A (descendedFunction m A f hs) hL hA hg1
  refine ⟨a, ha, fun X => ?_⟩
  have e := descendedFunction_nsmul_add hT m A f hs hE X 0 T.Λ.zero_mem
  rw [add_zero, automorphyFactor_zero hT, chi_zero_left, one_mul, one_mul] at e
  rw [← e, hga]

end PadicSections.G.ThetaSeparableDescent
