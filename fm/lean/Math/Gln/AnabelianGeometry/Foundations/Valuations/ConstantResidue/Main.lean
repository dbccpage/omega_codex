import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantResidue.LinearPolynomialValues
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G

open HE Polynomial

theorem degreeForcesProjectiveLinePlace_holds : PadicSections.G.DegreeForcesProjectiveLinePlace := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3 hz
    hdeg
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation (Fact.out) hR.1 hR.2.2.1
  have he : IsConstantFieldEmbedding p D e1 := hC.1
  have he0 : e1 0 = 0 := constantEmbedding_zero p D e1 he
  have he1 : e1 1 = 1 := he.2.2.1
  have h0k : (0 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, zero_pow (by simp [(Fact.out : p.Prime).ne_zero])⟩
  have h1k : (1 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, one_pow _⟩
  have hm1k : (-1 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, by rw [pow_one]; exact neg_one_pow_char D.Om p⟩
  have hem1 : e1 (-1) = -1 := by
    have := (he.2.2.2 (-1) hm1k 1 h1k).1
    rw [neg_add_cancel, he0, he1] at this
    linear_combination -this
  have cX' : ∀ n, (X : D.Om[X]).coeff n ∈ algebraicConstants p D := by
    intro n; rw [coeff_X]; split_ifs <;> assumption
  have cC' : ∀ n, (C 1 : D.Om[X]).coeff n ∈ algebraicConstants p D := by
    intro n; rw [coeff_C]; split_ifs <;> assumption
  have cXm' : ∀ n, (X - C 1 : D.Om[X]).coeff n ∈ algebraicConstants p D := by
    intro n
    rcases n with _ | _ | n
    · simpa using hm1k
    · simpa [coeff_one] using h1k
    · simpa [coeff_X, coeff_C, coeff_one] using h0k
  have hXe : (cMapE1 p D e1 X).eval (cX p) = cX p := by
    rw [eval_map_of_natDegree_le_one p D e1 he0 _ natDegree_X_le]; simp [he0, he1]
  have h1e : (cMapE1 p D e1 (C 1)).eval (cX p) = 1 := by
    rw [eval_map_of_natDegree_le_one p D e1 he0 _ (by simp)]; simp [he0, he1, coeff_one]
  have hXme : (cMapE1 p D e1 (X - C 1)).eval (cX p) = cX p - 1 := by
    rw [eval_map_of_natDegree_le_one p D e1 he0 _ (natDegree_X_sub_C_le _)]
    simp [he1, hem1, coeff_one]; ring
  have hcX0 : cX p ≠ 0 := by
    unfold cX; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have hcX1 : cX p - 1 ≠ 0 := by
    have hq : (RatFunc.X : RatFunc (ZMod p)) - 1 =
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.X - Polynomial.C 1) := by
      simp [RatFunc.algebraMap_X]
    have hne : (RatFunc.X : RatFunc (ZMod p)) - 1 ≠ 0 := by
      rw [hq]; exact (_root_.map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_sub_C_ne_zero 1)
    unfold cX
    rw [← map_one (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)), ← map_sub]
    exact (_root_.map_ne_zero _).mpr hne
  have ht0 : t ≠ 0 := fun h => htc (h ▸ h0k)
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (fun h => htc (h ▸ h1k))
  have hXt : (X : D.Om[X]).eval t = t := eval_X
  have h1t : (C 1 : D.Om[X]).eval t = 1 := eval_C
  have hXmt : (X - C 1 : D.Om[X]).eval t = t - 1 := by simp
  have hres : ∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
      cX p ∈ W → ∃ c ∈ kSet (K := RatFunc (ZMod p)) p, W.valuation (cX p - c) < 1 := by
    intro s ta W _ hw hX
    obtain ⟨x, hx1, hxI, -⟩ := hw
    exact exists_const_residue_X_of_nontrivial_inertia p W ⟨x, hx1, hxI⟩ hX
  by_cases hS : ∃ s ta W, IsInertiaSylowGenerator l D m s ta ∧ CServes p l D e1 t m ta W
  swap
  · left
    have := hz m le_rfl X (C 1) (fun n => ⟨cX' n, cC' n⟩) (by rw [hXt]; exact ht0)
      (by rw [h1t]; exact one_ne_zero) (by rw [hXt, h1t, div_one]; exact ht)
      (fun s ta W hs hw => absurd ⟨s, ta, W, hs, hw⟩ hS)
    rwa [hXt, h1t, div_one] at this
  obtain ⟨s0, ta0, W0, hs0, hw0⟩ := hS
  have memX : ∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W → (cX p ∈ W0 ↔ cX p ∈ W) := by
    intro s ta W hs hw
    have := hdeg s0 ta0 W0 s ta W hs0 hw0 hs hw X (C 1) (fun n => ⟨cX' n, cC' n⟩)
      (by rw [h1e]; exact one_ne_zero)
    rwa [hXe, h1e, div_one] at this
  have memIX : ∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
      ((cX p)⁻¹ ∈ W0 ↔ (cX p)⁻¹ ∈ W) := by
    intro s ta W hs hw
    have := hdeg s0 ta0 W0 s ta W hs0 hw0 hs hw (C 1) X (fun n => ⟨cC' n, cX' n⟩)
      (by rw [hXe]; exact hcX0)
    rwa [hXe, h1e, one_div] at this
  have memIXm : ∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
      ((cX p - 1)⁻¹ ∈ W0 ↔ (cX p - 1)⁻¹ ∈ W) := by
    intro s ta W hs hw
    have := hdeg s0 ta0 W0 s ta W hs0 hw0 hs hw (C 1) (X - C 1) (fun n => ⟨cC' n, cXm' n⟩)
      (by rw [hXme]; exact hcX1)
    rwa [hXme, h1e, one_div] at this
  haveI : CharP (RatFuncZModClosure p) p := charP_ratFuncZModClosure₂ p
  have hk1 : (1 : RatFuncZModClosure p) ∈ kSet (K := RatFunc (ZMod p)) p := ⟨1, le_rfl, one_pow _⟩
  by_cases hA : cX p ∈ W0
  · by_cases hB : (cX p)⁻¹ ∈ W0
    ·
      left
      have := hz m le_rfl X (C 1) (fun n => ⟨cX' n, cC' n⟩) (by rw [hXt]; exact ht0)
        (by rw [h1t]; exact one_ne_zero) (by rw [hXt, h1t, div_one]; exact ht) ?_
      · rwa [hXt, h1t, div_one] at this
      intro s ta W hs hw
      obtain ⟨c, hc, hv⟩ := hres s ta W hs hw ((memX s ta W hs hw).mp hA)
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [sub_zero] at hv
        exact inv_notMem_of_valuation_lt_one₂ p hcX0 hv ((memIX s ta W hs hw).mp hB)
      exact ⟨c, hc, hc0, by rw [hXe, h1e, div_one]; exact hv⟩
    ·
      right; left
      have hv0 : W0.valuation (cX p) < 1 := by
        have := valuation_inv_lt_one_of_notMem p hB
        rwa [inv_inv] at this
      have hC0 : (cX p - 1)⁻¹ ∈ W0 := by
        rw [← W0.valuation_le_one_iff, map_inv₀, valuation_sub_one_eq_one_of_lt_one p hv0, inv_one]
      have := hz m le_rfl (X - C 1) (C 1) (fun n => ⟨cXm' n, cC' n⟩) (by rw [hXmt]; exact ht1)
        (by rw [h1t]; exact one_ne_zero)
        (by rw [hXmt, h1t, div_one]; exact (D.Omm m).sub_mem ht (D.Omm m).one_mem) ?_
      · rwa [hXmt, h1t, div_one] at this
      intro s ta W hs hw
      obtain ⟨c, hc, hv⟩ := hres s ta W hs hw ((memX s ta W hs hw).mp hA)
      have hc1 : c - 1 ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        subst h
        exact inv_notMem_of_valuation_lt_one₂ p hcX1 hv ((memIXm s ta W hs hw).mp hC0)
      refine ⟨c - 1, (constants_closed_add_mul (K := RatFunc (ZMod p)) p hc hk1).2.2, hc1, ?_⟩
      rw [hXme, h1e, div_one, sub_sub_sub_cancel_right]
      exact hv
  ·
    right; right
    have := hz m le_rfl (X - C 1) X (fun n => ⟨cXm' n, cX' n⟩) (by rw [hXmt]; exact ht1)
      (by rw [hXt]; exact ht0)
      (by rw [hXmt, hXt]; exact (D.Omm m).div_mem ((D.Omm m).sub_mem ht (D.Omm m).one_mem) ht) ?_
    · rwa [hXmt, hXt] at this
    intro s ta W hs hw
    have hnW : cX p ∉ W := fun h => hA ((memX s ta W hs hw).mpr h)
    refine ⟨1, hk1, one_ne_zero, ?_⟩
    rw [hXme, hXe]
    have h : (cX p - 1) / cX p - 1 = -(cX p)⁻¹ := by field_simp; ring
    rw [h, Valuation.map_neg]
    exact valuation_inv_lt_one_of_notMem p hnW

end G
end PadicSections
