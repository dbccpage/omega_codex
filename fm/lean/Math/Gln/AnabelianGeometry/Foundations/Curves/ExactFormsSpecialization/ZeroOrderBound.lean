import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.SecondSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PrimitivePoles

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem sumOfPoints_apply_of_injective {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (Q : Fin C.g → C.CurvePlace₂) (hQ : Function.Injective Q) (W : C.CurvePlace₂) :
    C.PlaceSumDivisor₂ Q W = if ∃ j, Q j = W then 1 else 0 := by
  unfold Cv.PlaceSumDivisor₂
  rw [Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [Finsupp.single_apply, if_neg (fun h => hb (hQ h))]
    · simp
  · exact Finset.sum_eq_zero fun j _ => by rw [Finsupp.single_apply, if_neg (fun h' => h ⟨j, h'⟩)]

theorem mem_riemannRochSpace_prime_smul_sub (hCr : PlaceDivisorNinthStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Q : Fin C.g → C.CurvePlace₂)
    (hQ : IsNonspecialPointFamily C (k0 K k Ω) Q) (τ : Fin C.g → C.F) (hτ : IsLocalParameterFamily C (k0 K k Ω) Q τ)
    (Q' : Fin C.g → C.CurvePlace₂) (s' : Sp Ω) (u' : ValuationSubring C.F) (rd' : u' →+* C.F)
    (rp' : C.CurvePlace₂ → C.CurvePlace₂) (hOv' : s'.IsSpecializationOver (k0 K k Ω)) (hRj' : C.IsCurveReductionAlong (k0 K k Ω) s' u' rd' rp')
    (hrpQ' : ∀ j, rp' (Q' j) = Q j) (hrpQ : ∀ j, rp' (Q j) = Q j) (h : C.F)
    (hhL : h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q)) (hτQ' : ∀ j, τ j ∈ (Q' j).1)
    (hG : ∀ i j, FrobeniusBasisCoeff p (τ i) h j ∈ (Q' i).1 ∧ (Q' i).1.valuation (FrobeniusBasisCoeff p (τ i) h j) < 1) :
    h ∈ B.LSp (p • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ Q')) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  obtain ⟨Δ⟩ := PadicSections.G.Mv.derivationStatement_holds p K k Ω hp hU C hC
  have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hQ'inj : Function.Injective Q' := fun a b hab => hQ.1 (by rw [← hrpQ' a, ← hrpQ' b, hab])
  have hτQ : ∀ i, τ i ∈ (Q i).1 := fun i => ((Q i).1.valuation_le_one_iff _).1 (hτ i).2.1.le
  have hvlQ : ∀ i, C.vl (Q i) (τ i) = 0 := fun i => value_eq_zero_of_valuation_lt_one₂ (Q i) (τ i) (hτ i).2.1
  have hcr : ∀ j, C.vl (Q' j) (τ j) = 0 → Q' j = Q j := by
    intro j h0
    have hc := hCr p K k Ω hp hU C hC s' u' rd' rp' hOv' hRj' (Q j) (τ j) (hτ j).1
      (by rw [hrpQ]; exact hτQ j) (by rw [hrpQ, hvlQ, map_zero, sub_zero]; exact (hτ j).2)
    exact hc.1.2 (Q' j) (by rw [hrpQ', hrpQ]) (by rw [h0, hvlQ])
  rw [mem_riemannRochSpace_iff₂] at hhL ⊢
  intro W t ht
  have hvt0 : W.1.valuation t ≠ 0 := B.Voc_unif_ne_zero W ht
  have hvtpos : 0 < W.1.valuation t := zero_lt_iff.2 hvt0
  by_cases hW : ∃ j, Q' j = W
  · obtain ⟨j, rfl⟩ := hW
    have hdτ : Δ.dr (τ j) ≠ 0 := by
      intro h0
      have := Δ.hK (Q j) (τ j) (hτ j).2
      rw [h0, map_zero] at this
      exact zpow_ne_zero _ (B.Voc_unif_ne_zero (Q j) (hτ j).2) this.symm
    have hex : ∃ a : Fin p → C.F, τ j ^ p * h = ∑ l, a l ^ p * τ j ^ (l : ℕ) :=
      (hDe2.2.1 (τ j) hdτ (τ j ^ p * h)).exists
    have hGdef : τ j ^ p * h = ∑ l, FrobeniusBasisCoeff p (τ j) h l ^ p * τ j ^ (l : ℕ) := by
      unfold FrobeniusBasisCoeff; rw [dif_pos hex]; exact Classical.choose_spec hex
    have hbound : (Q' j).1.valuation (τ j ^ p * h) ≤ (Q' j).1.valuation t ^ p := by
      rw [hGdef]
      refine Valuation.map_sum_le _ fun l _ => ?_
      rw [map_mul, map_pow, map_pow]
      have h1 : (Q' j).1.valuation (FrobeniusBasisCoeff p (τ j) h l) ≤ (Q' j).1.valuation t :=
        ht.2 _ (hG j l).2
      have h2 : (Q' j).1.valuation (τ j) ^ (l : ℕ) ≤ 1 :=
        pow_le_one₀ zero_le (((Q' j).1.valuation_le_one_iff _).2 (hτQ' j))
      calc (Q' j).1.valuation (FrobeniusBasisCoeff p (τ j) h l) ^ p * (Q' j).1.valuation (τ j) ^ (l : ℕ)
          ≤ (Q' j).1.valuation t ^ p * 1 := by gcongr
        _ = _ := mul_one _
    rw [map_mul, map_pow] at hbound
    have hEQ' : C.PlaceSumDivisor₂ Q' (Q' j) = 1 := by rw [sumOfPoints_apply_of_injective C Q' hQ'inj]; simp
    by_cases h0 : C.vl (Q' j) (τ j) = 0
    ·
      have he := hcr j h0
      have hEQ : C.PlaceSumDivisor₂ Q (Q' j) = 1 := by rw [sumOfPoints_apply_of_injective C Q hQ.1]; simp [he]
      have hτu : B.IsUnif (Q' j) (τ j) := by rw [he]; exact (hτ j).2
      have hvv : (Q' j).1.valuation (τ j) = (Q' j).1.valuation t := valuation_eq_of_isUnif₄ hτu ht
      rw [hvv] at hbound
      have h3 : (Q' j).1.valuation h ≤ 1 :=
        le_of_mul_le_mul_left (by rwa [mul_one]) (pow_pos hvtpos p)
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, hEQ, hEQ', sub_self, smul_zero, neg_zero,
        zpow_zero]
      exact h3
    ·
      have hsp := PlaceValueLinearity.valuation_sub_value_lt_one₄ C hF (Q' j) (τ j) (hτQ' j)
      have hv1 : (Q' j).1.valuation (τ j) = 1 := by
        have e : τ j = (τ j - algebraMap Ω C.F (C.vl (Q' j) (τ j))) +
            algebraMap Ω C.F (C.vl (Q' j) (τ j)) := by ring
        rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [valuation_const_eq_one₄ _ _ h0]; exact hsp),
          valuation_const_eq_one₄ _ _ h0]
      rw [hv1, one_pow, one_mul] at hbound
      refine hbound.trans ?_
      rw [← zpow_natCast]
      refine (valuation_unif_zpow_le_iff₄ ht _ _).2 ?_
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, hEQ', nsmul_eq_mul]
      have := sumOfPoints_nonneg C Q (Q' j)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      nlinarith
  · have hEQ' : C.PlaceSumDivisor₂ Q' W = 0 := by rw [sumOfPoints_apply_of_injective C Q' hQ'inj]; simp [hW]
    have := hhL W t ht
    simpa [Finsupp.smul_apply, Finsupp.sub_apply, hEQ'] using this

end PadicSections.G
