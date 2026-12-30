import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CoefficientVanishing
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.Orders

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem functionsOver_le_of_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (hLL : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hLL))

theorem not_mem_image_algebraMap_of_valuation_lt_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (V : C.CurvePlace₂)
    (f : C.F) (hf : V.1.valuation f < 1) (hf0 : f ≠ 0) (S : Set Ω) : f ∉ algebraMap Ω C.F '' S := by
  rintro ⟨a, -, rfl⟩
  have ha : a ≠ 0 := fun h => hf0 (by rw [h, map_zero])
  rw [valuation_const_eq_one₄ V a ha] at hf
  exact lt_irrefl _ hf

theorem frobeniusCoeff_vanish_generic (hJ6 : J6) (hJR : CurveWithFormFifthStatement) (hCr : PlaceDivisorNinthStatement) (hGv : GenericValuesStatement) : FrobeniusCoeffVanishGeneric := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ Q hQ τ hτ P hP h hh hd i j hj
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hreg : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ (P i).1 := by
    intro f hf
    have h1 := (((hGv p K k Ω hp hU C hC _).2 (P i)).1).mp (hP i)
    exact h1 f (functionsOver_le_of_le C le_sup_left hf)
  have hGp : C.IsGenericPointOver (k0 K k Ω) (P i) := (((hGv p K k Ω hp hU C hC _).2 (P i)).1).mpr hreg
  have hne0 : ∀ l, τ l ≠ 0 := fun l h0 =>
    B.Voc_unif_ne_zero (Q l) (hτ l).2 (by rw [h0, map_zero])
  have hQW : ∀ l, Q l ≠ P i := by
    intro l hl
    refine hGp (τ l) (hτ l).1 (not_mem_image_algebraMap_of_valuation_lt_one (Q l) (τ l) (hτ l).2.1 (hne0 l) _) ⟨hreg _ (hτ l).1, 0,
      (k0 K k Ω).zero_mem, ?_⟩
    rw [map_zero, sub_zero, ← hl]; exact (hτ l).2.1
  obtain ⟨s, hs, hsp⟩ := ((hJ6 p K k Ω hp hU C hC _ hCl).2.2 P hP).1 Q
  obtain ⟨u, rd, rp, hRj⟩ := hJR p K k Ω hp hU C hC s hs
  have hrp : rp (P i) = Q i := hsp u rd rp hRj i
  have hvlQ : C.vl (Q i) (τ i) = 0 := value_eq_zero_of_valuation_lt_one₂ (Q i) (τ i) (hτ i).2.1
  have hmemQ : τ i ∈ (Q i).1 := ((Q i).1.valuation_le_one_iff _).1 (hτ i).2.1.le
  have hcr := hCr p K k Ω hp hU C hC s u rd rp hs hRj (P i) (τ i) (hτ i).1 (by rw [hrp]; exact hmemQ)
    (by rw [hrp, hvlQ, map_zero, sub_zero]; exact (hτ i).2)
  set c := C.vl (P i) (τ i) with hcdef
  set σ := τ i - algebraMap Ω C.F c with hσdef
  have hσ : B.IsUnif (P i) σ := hcr.1.1
  have hc : c ≠ 0 := by
    intro hc0
    have : σ = τ i := by rw [hσdef, hc0, map_zero, sub_zero]
    refine hGp (τ i) (hτ i).1 (not_mem_image_algebraMap_of_valuation_lt_one (Q i) (τ i) (hτ i).2.1 (hne0 i) _) ⟨hreg _ (hτ i).1, 0,
      (k0 K k Ω).zero_mem, ?_⟩
    rw [map_zero, sub_zero, ← this]; exact hσ.1
  have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hdτ : Δ.dr (τ i) ≠ 0 := by
    intro h0
    have := Δ.hK (Q i) (τ i) (hτ i).2
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero (Q i) (hτ i).2) this.symm
  have hex : ∃ a : Fin p → C.F, τ i ^ p * h = ∑ l, a l ^ p * τ i ^ (l : ℕ) :=
    (hDe2.2.1 (τ i) hdτ (τ i ^ p * h)).exists
  have hGdef : τ i ^ p * h = ∑ l, FrobeniusBasisCoeff p (τ i) h l ^ p * τ i ^ (l : ℕ) := by
    unfold FrobeniusBasisCoeff; rw [dif_pos hex]; exact Classical.choose_spec hex
  have hτeq : algebraMap Ω C.F c + σ = τ i := by rw [hσdef]; ring
  have hG' : (algebraMap Ω C.F c + σ) ^ p * h =
      ∑ l : Fin p, FrobeniusBasisCoeff p (τ i) h l ^ p * (algebraMap Ω C.F c + σ) ^ (l : ℕ) := by
    rw [hτeq]; exact hGdef
  have hEQ : C.PlaceSumDivisor₂ Q (P i) = 0 := by
    unfold Cv.PlaceSumDivisor₂
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [Finsupp.single_apply, if_neg (hQW l)]
  have hEP : 1 ≤ C.PlaceSumDivisor₂ P (P i) := by
    unfold Cv.PlaceSumDivisor₂
    rw [Finsupp.finsetSum_apply]
    have := Finset.single_le_sum (f := fun l => (Finsupp.single (P l) (1 : ℤ)) (P i))
      (fun l _ => by rw [Finsupp.single_apply]; split_ifs <;> simp) (Finset.mem_univ i)
    simpa using this
  have hdh : (P i).1.valuation (Δ.dr h) ≤ (P i).1.valuation σ ^ (-(Δ.K₀ (P i)) + p) := by
    unfold CoordinateDerivation₂.FormsWithBoundedPoles at hd
    rw [mem_riemannRochSpace_iff₂] at hd
    refine (hd (P i) σ hσ).trans ((valuation_unif_zpow_le_iff₄ hσ _ _).2 ?_)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, nsmul_eq_mul, hEQ]
    nlinarith
  have hlt := valuation_frobeniusCoeff_lt_one hp hU hC Δ (P i) σ hσ c hc h _ hG' hdh j hj
  exact ⟨((P i).1.valuation_le_one_iff _).1 hlt.le, value_eq_zero_of_valuation_lt_one₂ (P i) _ hlt⟩

end PadicSections.G
