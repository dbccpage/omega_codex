import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RiemannRochDimension
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.UniformizerDerivative
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem polarPartsNonzeroMinor_holds : PolarPartsNonzeroMinor := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ τ hτ l hl
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Δ⟩ := PadicSections.G.Mv.derivationStatement_holds p K k Ω hp hU C hC
  have hF := hC.1
  have hPD := frobeniusCoeffRegularAtBase_holds p K k Ω hp hU C hC Q hQ τ hτ l hl
  set U := B.LSp (p • C.PlaceSumDivisor₂ Q) with hUdef
  have hdim := finrank_riemannRochSpace_prime_smul hp hU hC Δ Q
  have h1U : (1 : C.F) ∈ U := by
    rw [hUdef, mem_riemannRochSpace_iff₂]
    intro V t ht
    rw [map_one, ← zpow_zero (V.1.valuation t)]
    refine (valuation_unif_zpow_le_iff₄ ht _ _).2 ?_
    have := sumOfPoints_nonneg C Q V
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    nlinarith
  let v : Option (Fin C.g × Fin (p - 1)) → U := fun o => match o with
    | none => ⟨1, h1U⟩
    | some m => ⟨l m, (hl.1 m).2⟩
  have hvspan : ⊤ ≤ Submodule.span Ω (Set.range v) := by
    rintro ⟨h, hh⟩ -
    obtain ⟨c₀, c, hc⟩ := hl.2 h hh
    have : (⟨h, hh⟩ : U) = c₀ • v none + ∑ m, c m • v (some m) := by
      apply Subtype.ext
      simp only [v, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, hc, Algebra.smul_def, mul_one]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩))
      (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨some m, rfl⟩))
  have hvli : LinearIndependent Ω v := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank hvspan
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdim]
    ring
  have hcols : ∀ c, FullCoeffValueMatrix p τ Q l *ᵥ c = 0 → c = 0 := by
    intro c hc
    have hc' : ∀ r, ∑ m, FullCoeffValueMatrix p τ Q l r m * c m = 0 := fun r => by
      have := congrFun hc r; simpa [Matrix.mulVec, dotProduct] using this
    have hdτ : ∀ i, Δ.dr (τ i) ≠ 0 := by
      intro i h0
      have := Δ.hK (Q i) (τ i) (hτ i).2
      rw [h0, map_zero] at this
      exact zpow_ne_zero _ (B.Voc_unif_ne_zero (Q i) (hτ i).2) this.symm
    set h := ∑ m, (c m ^ p) • l m with hhdef
    have hG : ∀ i j, FrobeniusBasisCoeff p (τ i) h j = ∑ m, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p (τ i) (l m) j :=
      fun i j => frobeniusBasisCoeff_sum_pow_smul hp hU hC Δ (τ i) (hdτ i) l c j
    have hmemG : ∀ i j, FrobeniusBasisCoeff p (τ i) h j ∈ (Q i).1 := by
      intro i j
      rw [hG]
      exact sum_mem fun m _ => mul_mem ((Q i).2.1 _) (hPD i j m).1
    have hvl0 : ∀ i j, C.vl (Q i) (FrobeniusBasisCoeff p (τ i) h j) = 0 := by
      intro i j
      rw [hG, PlaceValueLinearity.value_sum₂ C hF (Q i) _ _ (fun m _ => mul_mem ((Q i).2.1 _) (hPD i j m).1)]
      rw [← hc' (i, j)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [PlaceValueLinearity.value_mul₃ C hF (Q i) _ _ ((Q i).2.1 _) (hPD i j m).1, PlaceValueLinearity.value_algebraMap₃, mul_comm]
      rfl
    have hGlt : ∀ i j, (Q i).1.valuation (FrobeniusBasisCoeff p (τ i) h j) < 1 := by
      intro i j
      have := PlaceValueLinearity.valuation_sub_value_lt_one₄ C hF (Q i) _ (hmemG i j)
      rwa [hvl0, map_zero, sub_zero] at this
    have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
    have hhU : h ∈ U := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hl.1 m).2
    have hh0 : h ∈ B.LSp (0 : C.Dv) := by
      rw [mem_riemannRochSpace_iff₂]
      intro V t ht
      rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
      by_cases hV : ∃ i, Q i = V
      · obtain ⟨i, rfl⟩ := hV
        have hex : ∃ a : Fin p → C.F, τ i ^ p * h = ∑ t, a t ^ p * τ i ^ (t : ℕ) :=
          (hDe2.2.1 (τ i) (hdτ i) (τ i ^ p * h)).exists
        have hGdef : τ i ^ p * h = ∑ t, FrobeniusBasisCoeff p (τ i) h t ^ p * τ i ^ (t : ℕ) := by
          unfold FrobeniusBasisCoeff; rw [dif_pos hex]; exact Classical.choose_spec hex
        have hτ0 : (Q i).1.valuation (τ i) ≠ 0 := B.Voc_unif_ne_zero (Q i) (hτ i).2
        have hbound : (Q i).1.valuation (τ i ^ p * h) ≤ (Q i).1.valuation (τ i) ^ p := by
          rw [hGdef]
          refine Valuation.map_sum_le _ fun t _ => ?_
          rw [map_mul, map_pow, map_pow]
          have h1 : (Q i).1.valuation (FrobeniusBasisCoeff p (τ i) h t) ≤ (Q i).1.valuation (τ i) :=
            (hτ i).2.2 _ (hGlt i t)
          have h2 : (Q i).1.valuation (τ i) ^ (t : ℕ) ≤ 1 := pow_le_one₀ zero_le (hτ i).2.1.le
          calc (Q i).1.valuation (FrobeniusBasisCoeff p (τ i) h t) ^ p * (Q i).1.valuation (τ i) ^ (t : ℕ)
              ≤ (Q i).1.valuation (τ i) ^ p * 1 := by gcongr
            _ = _ := mul_one _
        rw [map_mul, map_pow] at hbound
        exact le_of_mul_le_mul_left (by rwa [mul_one]) (pow_pos (zero_lt_iff.2 hτ0) p)
      · have hEQ : C.PlaceSumDivisor₂ Q V = 0 := by
          unfold Cv.PlaceSumDivisor₂
          rw [Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun j _ => by
            rw [Finsupp.single_apply, if_neg (fun h => hV ⟨j, h⟩)]
        have := hhU
        rw [hUdef, mem_riemannRochSpace_iff₂] at this
        have h2 := this V t ht
        rwa [Finsupp.smul_apply, hEQ, smul_zero, neg_zero, zpow_zero] at h2
    obtain ⟨a, ha⟩ := PadicSections.G.Mv.ValueDivisorTransport.exists_eq_algebraMap_of_mem_lSp (le_refl 0) (PadicSections.G.PrincipalDivisorDegreeZero₃.finrank_riemannRochSpace_zero₃ hF)
      (hC.2.1.1 0).1 hh0
    have hrel := Fintype.linearIndependent_iff.mp hvli
      (fun o => match o with | none => -a | some m => c m ^ p) (by
        rw [Fintype.sum_option]
        apply Subtype.ext
        simp only [v, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, Submodule.coe_zero]
        rw [← hhdef, ha, Algebra.smul_def, mul_one, map_neg]
        ring)
    funext m
    have := hrel (some m)
    exact pow_eq_zero_iff hp.ne_zero |>.mp this
  have hcard : Fintype.card (Fin C.g × Fin p) = Fintype.card (Fin C.g × Fin (p - 1)) + C.g := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := hp.two_le
    rw [show p = (p - 1) + 1 by omega, Nat.add_sub_cancel]
    ring
  obtain ⟨σ, T, hσ, hT, hcov, hd⟩ := exists_maximal_minor_ne_zero _ hcols hcard
  exact ⟨σ, T, hσ, hT, hcov, hd⟩

end PadicSections.G
