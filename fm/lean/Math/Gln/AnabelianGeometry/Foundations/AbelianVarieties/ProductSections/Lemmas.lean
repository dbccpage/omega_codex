import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.NonvanishingBasePoints

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ThetaQuotientsDefs PadicSections.G.IntegerCombinationIdentity PadicSections.G.FixedIntegerCombinations PadicSections.G.IntegerCombinationProductMembership

theorem product_sections_of_mixed_sums_eq_zero (hQz : QuadraticProductRelation) (hC0 : C0) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) {r : ℕ} (B : Fin r → T.M) (ν : (Fin (r + 2) → ℤ) →₀ ℤ) (hB : ∀ j, T.IsFixedOverSubfield L (B j))
    (hν : ∀ v ∈ ν.support, ¬ (p : ℤ) ∣ v 0 ∨ (v 0 = 0 ∧ ¬ (p : ℤ) ∣ v 1))
    (a0 : (ν.sum fun v n => n * v 0) = 0) (a1 : (ν.sum fun v n => n * v 1) = 0)
    (b00 : (ν.sum fun v n => n * v 0 ^ 2) = 0) (b11 : (ν.sum fun v n => n * v 1 ^ 2) = 0)
    (b01 : (ν.sum fun v n => n * (v 0 * v 1)) = 0)
    (c0 : ∀ j : Fin r, (ν.sum fun v n => n * (v 0 * v j.succ.succ)) = 0)
    (c1 : ∀ j : Fin r, (ν.sum fun v n => n * (v 1 * v j.succ.succ)) = 0) :
    (T.prod T).IsRationalPeriodicFunction L
      (fun X : T.M × T.M => ∏ v ∈ ν.support with ν v < 0, T.ϑ (T.intLinearCombination v (Fin.cons X.1 (Fin.cons X.2 B))))
      (TwoVariableNet T ν B) := by
  obtain ⟨_, hCL, _, _⟩ := hC0 p K k Ω hp hU
  obtain ⟨hk0L, hfixL⟩ := hCL L hL
  have hK := insertZeros_k2 ν a0 a1 b00 b11 b01 c0 c1
  obtain ⟨Y1, Y2, hY1k, hY2k, hϑ₀⟩ := exists_galoisFixed_theta_intLinearCombination_ne_zero T hT B ν hν
  have hY1L : T.IsFixedOverSubfield L Y1 := isRationalPoint_mono_field T hk0L hY1k
  have hY2L : T.IsFixedOverSubfield L Y2 := isRationalPoint_mono_field T hk0L hY2k
  have hZ₀ : ∀ v, T.IsFixedOverSubfield L (T.intLinearCombination v (Fin.cons Y1 (Fin.cons Y2 B))) := fun v =>
    fx_intLinearCombination T L v _ (fx_finCons T L hY1L (fx_finCons T L hY2L hB))
  have hϑ₀L : ∀ v, T.ϑ (T.intLinearCombination v (Fin.cons Y1 (Fin.cons Y2 B))) ∈ L := fun v =>
    (hT.o6a L hL _ (hZ₀ v)).1
  have hg₀L : TwoVariableNet T ν B (Y1, Y2) ∈ L := fprod_mem ν _ L hϑ₀L
  have hg₀ : TwoVariableNet T ν B (Y1, Y2) ≠ 0 := by
    unfold TwoVariableNet Finsupp.prod
    exact Finset.prod_ne_zero_iff.2 fun v hv => zpow_ne_zero _ (hϑ₀ v hv)
  have hflB : ∀ j, T.fl (B j) ≤ L := fun j => pointField_le_of_isRationalPoint T L hfixL hT.o5f (hB j)
  have hflY1 : T.fl Y1 ≤ L := pointField_le_of_isRationalPoint T L hfixL hT.o5f hY1L
  have hflY2 : T.fl Y2 ≤ L := pointField_le_of_isRationalPoint T L hfixL hT.o5f hY2L
  have key : ∀ (X : T.M × T.M) (Q : (Fin (r + 4) → ℤ) → Ωˣ), IsQuadraticUnitsFunction Q →
      TwoVariableNet T ν B X = (ν.prod fun v n => (T.ϑ (T.intLinearCombination (InsertZerosMiddle v)
          (Fin.cons X.1 (Fin.cons X.2 (Fin.cons Y1 (Fin.cons Y2 B))))) / (Q (InsertZerosMiddle v) : Ω)) ^ n) *
        (ν.prod fun v n => (T.ϑ (T.intLinearCombination (InsertZerosFront v)
          (Fin.cons X.1 (Fin.cons X.2 (Fin.cons Y1 (Fin.cons Y2 B))))) / (Q (InsertZerosFront v) : Ω)) ^ n)⁻¹ *
        TwoVariableNet T ν B (Y1, Y2) := by
    intro X Q hQ
    simp only [intLinearCombination_insertZerosMiddle, intLinearCombination_insertZerosFront]
    exact ident ν (fun v => T.ϑ (T.intLinearCombination v (Fin.cons X.1 (Fin.cons X.2 B))))
      (fun v => T.ϑ (T.intLinearCombination v (Fin.cons Y1 (Fin.cons Y2 B))))
      (fun v => (Q (InsertZerosMiddle v) : Ω)) (fun v => (Q (InsertZerosFront v) : Ω)) (fun v => (Q _).ne_zero)
      (fun v => (Q _).ne_zero) (prod_insertZerosMiddle_eq_prod_insertZerosFront hQz Q hQ ν hK) hg₀
  refine ⟨fun X _ => ⟨?_, ?_, fun σ hσ => ?_⟩, fun s X hs hd => ?_⟩
  · obtain ⟨⟨Q, hQ, hQm⟩, _⟩ := hT.o7 (r + 4) (Fin.cons X.1 (Fin.cons X.2 (Fin.cons Y1 (Fin.cons Y2 B))) : Fin (r + 4) → T.M)
    have e1 : T.fl X.1 ≤ L ⊔ (T.prod T).fl X :=
      (le_sup_left : T.fl X.1 ≤ T.fl X.1 ⊔ T.fl X.2).trans le_sup_right
    have e2 : T.fl X.2 ≤ L ⊔ (T.prod T).fl X :=
      (le_sup_right : T.fl X.2 ≤ T.fl X.1 ⊔ T.fl X.2).trans le_sup_right
    have hsup : (⨆ j, T.fl ((Fin.cons X.1 (Fin.cons X.2 (Fin.cons Y1 (Fin.cons Y2 B))) : Fin (r + 4) → T.M) j)) ≤ L ⊔ (T.prod T).fl X := by
      refine iSup_le fun j => ?_
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_
        (fun j => Fin.cases ?_ (fun i => ?_) j) j) j) j
      · simp only [Fin.cons_zero]; exact e1
      · simp only [Fin.cons_zero, Fin.cons_succ]; exact e2
      · simp only [Fin.cons_zero, Fin.cons_succ]; exact hflY1.trans (le_sup_left : L ≤ L ⊔ (T.prod T).fl X)
      · simp only [Fin.cons_zero, Fin.cons_succ]; exact hflY2.trans (le_sup_left : L ≤ L ⊔ (T.prod T).fl X)
      · simp only [Fin.cons_succ]; exact (hflB i).trans (le_sup_left : L ≤ L ⊔ (T.prod T).fl X)
    rw [key X Q hQ]
    exact mul_mem (mul_mem (fprod_mem ν _ _ fun v => hsup (hQm _))
      (inv_mem (fprod_mem ν _ _ fun v => hsup (hQm _)))) ((le_sup_left : L ≤ L ⊔ (T.prod T).fl X) hg₀L)
  · intro y hy
    have hy' := AddSubgroup.mem_prod.1 hy
    show TwoVariableNet T ν B (X.1 + y.1, X.2 + y.2) = TwoVariableNet T ν B (X.1, X.2)
    rw [twoVariableNet_add_period_right T hT.o1 hT.o2 B ν a1 b11 b01 c1 _ _ _ hy'.2,
      twoVariableNet_add_period_left T hT.o1 hT.o2 B ν a0 b00 b01 c0 _ _ _ hy'.1]
  · obtain ⟨_, _, Qσ, hQσ, hϑσ⟩ := hT.o4 σ
    have hB' : (fun j => σ • (Fin.cons X.1 (Fin.cons X.2 B) : Fin (r + 2) → T.M) j) =
        Fin.cons (σ • X.1) (Fin.cons (σ • X.2) B) := by
      funext j
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => ?_) i) j
      · simp
      · simp
      · simpa using hB l σ hσ
    have e1 : TwoVariableNet T ν B (σ • X.1, σ • X.2) =
        (ν.prod fun v n => (Qσ (T.intLinearCombination v (Fin.cons X.1 (Fin.cons X.2 B))) : Ω) ^ n) *
          σ (TwoVariableNet T ν B X) := by
      unfold TwoVariableNet
      dsimp only
      rw [map_finsuppProd, ← Finsupp.prod_mul]
      refine Finsupp.prod_congr fun v _ => ?_
      rw [← hB', ← smul_intLinearCombination, hϑσ, mul_zpow, map_zpow₀]
    have hQ1 : (ν.prod fun v n => (Qσ (T.intLinearCombination v (Fin.cons X.1 (Fin.cons X.2 B))) : Ω) ^ n) = 1 := by
      have hq := prod_insertZerosMiddle_eq_prod_insertZerosFront hQz (fun w => Qσ (T.intLinearCombination w (Fin.cons X.1 (Fin.cons X.2 (Fin.cons Y1 (Fin.cons Y2 B))) : Fin (r + 4) → T.M)))
        (isQuadraticUnitsFunction_comp_intLinearCombination T _ Qσ hQσ) ν hK
      simp only [intLinearCombination_insertZerosMiddle, intLinearCombination_insertZerosFront] at hq
      rw [hq]
      unfold Finsupp.prod
      refine Finset.prod_eq_one fun v hv => ?_
      have e2 := hϑσ (T.intLinearCombination v (Fin.cons Y1 (Fin.cons Y2 B)))
      rw [hZ₀ v σ hσ, hσ _ (hϑ₀L v)] at e2
      have e3 : (Qσ (T.intLinearCombination v (Fin.cons Y1 (Fin.cons Y2 B))) : Ω) = 1 :=
        (mul_eq_right₀ (hϑ₀ v hv)).1 e2.symm
      show (Qσ (T.intLinearCombination v (Fin.cons Y1 (Fin.cons Y2 B))) : Ω) ^ ν v = 1
      rw [e3, one_zpow]
    show TwoVariableNet T ν B (σ • X.1, σ • X.2) = σ (TwoVariableNet T ν B X)
    rw [e1, hQ1, one_mul]
  · have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hs c (hk0L hc)
    obtain ⟨_, hred⟩ := hT.o7 (r + 4) (Fin.cons X.1 (Fin.cons X.2 (Fin.cons Y1 (Fin.cons Y2 B))) : Fin (r + 4) → T.M)
    obtain ⟨Q, Q', hQ, hQ', hTo⟩ := hred s hsk
    have hY : (fun j => T.red s ((Fin.cons X.1 (Fin.cons X.2 (Fin.cons Y1 (Fin.cons Y2 B))) : Fin (r + 4) → T.M) j)) = (Fin.cons (T.red s X.1) (Fin.cons (T.red s X.2) (Fin.cons Y1 (Fin.cons Y2 B))) : Fin (r + 4) → T.M) := by
      funext j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_
        (fun j => Fin.cases ?_ (fun i => ?_) j) j) j) j
      · simp
      · simp
      · simp only [Fin.cons_zero, Fin.cons_succ]; exact (hT.o6a L hL Y1 hY1L).2 s hs
      · simp only [Fin.cons_zero, Fin.cons_succ]; exact (hT.o6a L hL Y2 hY2L).2 s hs
      · simp only [Fin.cons_succ]; exact (hT.o6a L hL (B i) (hB i)).2 s hs
    rw [hY] at hTo
    have hdv : ∀ v ∈ ν.support, ν v < 0 →
        T.ϑ (T.intLinearCombination v (Fin.cons (T.red s X.1) (Fin.cons (T.red s X.2) B))) ≠ 0 := by
      intro v hv hneg
      exact (Finset.prod_ne_zero_iff.1 hd) v (Finset.mem_filter.2 ⟨hv, hneg⟩)
    show s.SpecializesTo₂ (TwoVariableNet T ν B X) (TwoVariableNet T ν B (T.red s X.1, T.red s X.2))
    rw [key X Q hQ, key (T.red s X.1, T.red s X.2) Q' hQ']
    dsimp only
    have hP2 : (ν.prod fun v n => (T.ϑ (T.intLinearCombination (InsertZerosFront v) (Fin.cons (T.red s X.1) (Fin.cons (T.red s X.2) (Fin.cons Y1 (Fin.cons Y2 B))) : Fin (r + 4) → T.M)) /
        (Q' (InsertZerosFront v) : Ω)) ^ n) ≠ 0 := by
      unfold Finsupp.prod
      refine Finset.prod_ne_zero_iff.2 fun v hv => zpow_ne_zero _ (div_ne_zero ?_ (Q' _).ne_zero)
      rw [intLinearCombination_insertZerosFront]; exact hϑ₀ v hv
    refine to_mul s (to_mul s (to_prod s ν _ _ fun v hv => ⟨hTo _, ?_⟩)
      (to_inv s (to_prod s ν _ _ fun v hv => ⟨hTo _, Or.inl ?_⟩) hP2)) (hs _ hg₀L)
    · by_cases hn : ν v < 0
      · left
        rw [intLinearCombination_insertZerosMiddle]
        exact div_ne_zero (hdv v hv hn) (Q' _).ne_zero
      · right; omega
    · rw [intLinearCombination_insertZerosFront]
      exact div_ne_zero (hϑ₀ v hv) (Q' _).ne_zero

end PadicSections.G.ZarhinThetaJacobians
