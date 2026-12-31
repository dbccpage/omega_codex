import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.BasePoints

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem prime_not_dvd_one_neg_one₂ {p : ℕ} (hp : p.Prime) : ∀ m ∈ ({1, -1} : Finset ℤ), ¬ (p : ℤ) ∣ m := by
  intro m hm hd
  have hd' : (p : ℤ) ∣ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hd
    · exact (Int.dvd_neg).1 hd
  have := Int.eq_one_of_dvd_one (by positivity) hd'
  have : p = 1 := by exact_mod_cast this
  exact hp.one_lt.ne' this

theorem add_mul_sub_mem_prod_sec (hSq : TheoremOfSquare) (hN : ThetaFunctionFirstStatement) (hP : ThetaProductStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n : ℕ) (hn : 2 ≤ n) (f f' : T.M → Ω)
    (hf : f ∈ T.Sec L n 0) (hf' : f' ∈ T.Sec L n 0) :
    (fun X : T.M × T.M => f (X.1 + X.2) * f' (X.1 - X.2)) ∈ (T.prod T).Sec L (2 * n) 0 := by
  intro B hB hs
  apply ThetaVarietyData.isRationalPeriodicFunction_of_locally (T.prod T)
  intro F
  have hk := baseFixedField_le_of_closed hU L hL
  have h0 : T.IsFixedOverSubfield L (0 : T.M) := ThetaVarietyData.fixed_zero_intermediateField T L
  obtain ⟨C, hC, hsC, hFC⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn 0
    (F.image fun X : T.M × T.M => X.1 + X.2) h0
  obtain ⟨C', hC', hsC', hFC'⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn 0
    (F.image fun X : T.M × T.M => X.1 - X.2) h0
  obtain ⟨E, hEk, hE⟩ := hT.o11 (F.image (fun X : T.M × T.M => X.1) ∪
    Finset.univ.biUnion fun i => F.image fun X : T.M × T.M => X.1 + (C i + C' i)) {1, -1}
    (prime_not_dvd_one_neg_one₂ hp)
  obtain ⟨G, hGk, hG⟩ := hT.o11 (F.image (fun X : T.M × T.M => X.2) ∪
    Finset.univ.biUnion fun i => F.image fun X : T.M × T.M => X.2 + (C i - C' i)) {1, -1}
    (prime_not_dvd_one_neg_one₂ hp)
  have hEL : T.IsFixedOverSubfield L E := ThetaVarietyData.fixed_mono_intermediateField T hk hEk
  have hGL : T.IsFixedOverSubfield L G := ThetaVarietyData.fixed_mono_intermediateField T hk hGk
  have hE1 : ∀ X ∈ F, T.ϑ (X.1 + E) ≠ 0 := fun X hX => by
    have := hE X.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hX)) 1 (by simp)
    rwa [one_zsmul] at this
  have hE2 : ∀ X ∈ F, ∀ i, T.ϑ (X.1 + (C i + C' i - E)) ≠ 0 := fun X hX i => by
    have := hE (X.1 + (C i + C' i)) (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hX⟩)) (-1) (by simp)
    have e : X.1 + (C i + C' i) + (-1 : ℤ) • E = X.1 + (C i + C' i - E) := by
      rw [neg_one_zsmul]; abel
    rwa [e] at this
  have hG1 : ∀ X ∈ F, T.ϑ (X.2 + G) ≠ 0 := fun X hX => by
    have := hG X.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hX)) 1 (by simp)
    rwa [one_zsmul] at this
  have hG2 : ∀ X ∈ F, ∀ i, T.ϑ (X.2 + (C i - C' i - G)) ≠ 0 := fun X hX i => by
    have := hG (X.2 + (C i - C' i)) (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hX⟩)) (-1) (by simp)
    have e : X.2 + (C i - C' i) + (-1 : ℤ) • G = X.2 + (C i - C' i - G) := by
      rw [neg_one_zsmul]; abel
    rwa [e] at this
  have R1 := prod_Rg_comp_add T hT L (hf C hC hsC)
  have R2 := rg_comp_sub T hT L (hf' C' hC' hsC')
  have R3 := rg_fin_prod (T.prod T) L n
    (fun i (X : T.M × T.M) => T.ϑ (X.1 + E) * T.ϑ (X.1 + (C i + C' i - E)) *
      (T.ϑ (X.2 + G) * T.ϑ (X.2 + (C i - C' i - G))))
    (fun i (X : T.M × T.M) => T.ϑ (X.1 + X.2 + C i) * T.ϑ (X.1 - X.2 + C' i) /
      (T.ϑ (X.1 + E) * T.ϑ (X.1 + (C i + C' i - E)) * (T.ϑ (X.2 + G) * T.ϑ (X.2 + (C i - C' i - G)))))
    (fun i => hSq p K k Ω hp hU h T hT L hL (C i) (C' i) E G (hC i) (hC' i) hEL hGL)
  have hsBs : ∑ j, ProductBasePoints n C C' E G j = 0 := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, Prod.fst_zero]
      have e := sum_productBasePoints n C C' E G (fun q : T.M × T.M => q.1)
      simp only at e
      rw [e]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, hsC, hsC']
      abel
    · rw [Prod.snd_sum, Prod.snd_zero]
      have e := sum_productBasePoints n C C' E G (fun q : T.M × T.M => q.2)
      simp only at e
      rw [e]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_sub_distrib,
        hsC, hsC']
      abel
  have R4 := regular_denominator_ratio hN hp hU (T.prod T) (hP p K k Ω hp hU h h T T hT hT) L hL (m := 2 * n)
    (by omega) (ProductBasePoints n C C' E G) B (prod_Fx_productBasePoints T n hC hC' hEL hGL) hB (by rw [hs]; exact hsBs)
  have R := ThetaVarietyData.isRationalPeriodicFunction_mul _ (ThetaVarietyData.isRationalPeriodicFunction_mul _ (ThetaVarietyData.isRationalPeriodicFunction_mul _ R1 R2) R3) R4
  refine ⟨_, _, R, fun X hX => ⟨?_, ?_⟩⟩
  all_goals have hu : T.ThetaTranslateProduct C (X.1 + X.2) ≠ 0 := hFC _ (Finset.mem_image_of_mem _ hX)
  all_goals have hv : T.ThetaTranslateProduct C' (X.1 - X.2) ≠ 0 := hFC' _ (Finset.mem_image_of_mem _ hX)
  all_goals have hw : (∏ i, T.ϑ (X.1 + E) * T.ϑ (X.1 + (C i + C' i - E)) * (T.ϑ (X.2 + G) * T.ϑ (X.2 + (C i - C' i - G)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (mul_ne_zero (hE1 X hX) (hE2 X hX i)) (mul_ne_zero (hG1 X hX) (hG2 X hX i))
  · have hDn : (T.prod T).ThetaTranslateProduct (ProductBasePoints n C C' E G) X = ∏ i, T.ϑ (X.1 + E) * T.ϑ (X.1 + (C i + C' i - E)) * (T.ϑ (X.2 + G) * T.ϑ (X.2 + (C i - C' i - G))) := by
      have e := denominator_prod_eq_mul T T (ProductBasePoints n C C' E G) X
      rw [e]
      have e1 := prod_productBasePoints n C C' E G (fun q : T.M × T.M => T.ϑ (X.1 + q.1))
      have e2 := prod_productBasePoints n C C' E G (fun q : T.M × T.M => T.ϑ (X.2 + q.2))
      simp only at e1 e2
      unfold ThetaVarietyData.ThetaTranslateProduct
      rw [e1, e2]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e3 : (∏ i, T.ϑ (X.1 + X.2 + C i) * T.ϑ (X.1 - X.2 + C' i) / (T.ϑ (X.1 + E) * T.ϑ (X.1 + (C i + C' i - E)) * (T.ϑ (X.2 + G) * T.ϑ (X.2 + (C i - C' i - G))))) =
        T.ThetaTranslateProduct C (X.1 + X.2) * T.ThetaTranslateProduct C' (X.1 - X.2) / ∏ i, T.ϑ (X.1 + E) * T.ϑ (X.1 + (C i + C' i - E)) * (T.ϑ (X.2 + G) * T.ϑ (X.2 + (C i - C' i - G))) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]; rfl
    dsimp only
    rw [e3, hDn]
    exact mul_div_eq_prod_ratios hu hv hw
  · intro hd
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hw) hd

theorem prod_sections_of_theoremOfSquare (hSq : TheoremOfSquare) (hN : ThetaFunctionFirstStatement) (hP : ThetaProductStatement) : S5 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT _ L hL n A A' hn _ _
  exact ⟨fun f f' hf hf' => mul_mem_prod_sec T T' L n A A' f f' hf hf',
    fun f f' hf hf' => add_mul_sub_mem_prod_sec hSq hN hP hp hU T hT L hL n hn f f' hf hf'⟩

end PadicSections.G.ZarhinThetaJacobians
