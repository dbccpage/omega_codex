import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.RationalityOfProducts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Part02

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaQuotientsDefs PadicSections.G.IntegerCombinationIdentity PadicSections.G.FixedIntegerCombinations PadicSections.G.IntegerCombinationProductMembership

def ThetaQuotientsWithBasePoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (r : ℕ) (B : Fin r → T.M) (ν : (Fin (r + 1) → ℤ) →₀ ℤ),
    (∀ j, T.IsFixedOverSubfield L (B j)) →
    (∃ X₀, T.IsFixedOverSubfield L X₀ ∧ ∀ v ∈ ν.support, T.ϑ (T.intLinearCombination v (Fin.cons X₀ B)) ≠ 0) →
    (ν.sum fun v n => n * v 0) = 0 → (ν.sum fun v n => n * v 0 ^ 2) = 0 →
    (∀ j : Fin r, (ν.sum fun v n => n * (v 0 * v j.succ)) = 0) →
    T.IsRationalPeriodicFunction L (fun X => ∏ v ∈ ν.support with ν v < 0, T.ϑ (T.intLinearCombination v (Fin.cons X B)))
      fun X => ν.prod fun v n => T.ϑ (T.intLinearCombination v (Fin.cons X B)) ^ n

theorem thetaQuotientsWithBasePoint_of (hQz : QuadraticProductRelation) (hC0 : C0) : ThetaQuotientsWithBasePoint := by
  have hK2 : LiftAnnihilatesDegreeTwo := PadicSections.G.ThetaQuotientsPart01.hk2
  have hLam : LatticeInvarianceStatement := PadicSections.G.ThetaQuotientsPart02.thetaQuotient_lambda_holds
  classical
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL r B ν hB hν h1 h2 h3
  obtain ⟨X₀, hX₀L, hϑ₀⟩ := hν
  obtain ⟨_, hCL, _, _⟩ := hC0 p K k Ω hp hU
  obtain ⟨hk0L, hfixL⟩ := hCL L hL
  have hK : K2 (lift ν) := hK2 r ν h1 h2 h3
  have hZ₀ : ∀ v, T.IsFixedOverSubfield L (T.intLinearCombination v (Fin.cons X₀ B)) := fun v => fx_intLinearCombination T L v _ (fx_finCons T L hX₀L hB)
  have hϑ₀L : ∀ v, T.ϑ (T.intLinearCombination v (Fin.cons X₀ B)) ∈ L := fun v => (hT.o6a L hL _ (hZ₀ v)).1
  have hg₀L : gf T ν B X₀ ∈ L := gf_mem_of_theta_mem T ν B X₀ L hϑ₀L
  have hg₀ : gf T ν B X₀ ≠ 0 := thetaProduct_ne_zero T ν B X₀ hϑ₀
  have hflB : ∀ j, T.fl (B j) ≤ L := fun j => pointField_le_of_isRationalPoint T L hfixL hT.o5f (hB j)
  have hflX₀ : T.fl X₀ ≤ L := pointField_le_of_isRationalPoint T L hfixL hT.o5f hX₀L
  have key : ∀ (X : T.M) (Q : (Fin (r + 2) → ℤ) → Ωˣ), IsQuadraticUnitsFunction Q →
      gf T ν B X = (ν.prod fun v n => (T.ϑ (T.intLinearCombination (i1 v) (Fin.cons X (Fin.cons X₀ B))) /
          (Q (i1 v) : Ω)) ^ n) *
        (ν.prod fun v n => (T.ϑ (T.intLinearCombination (i2 v) (Fin.cons X (Fin.cons X₀ B))) /
          (Q (i2 v) : Ω)) ^ n)⁻¹ * gf T ν B X₀ := by
    intro X Q hQ
    simp only [intLinearCombination_i1, intLinearCombination_i2]
    exact ident ν (fun v => T.ϑ (T.intLinearCombination v (Fin.cons X B))) (fun v => T.ϑ (T.intLinearCombination v (Fin.cons X₀ B)))
      (fun v => (Q (i1 v) : Ω)) (fun v => (Q (i2 v) : Ω)) (fun v => (Q (i1 v)).ne_zero)
      (fun v => (Q (i2 v)).ne_zero) (quadratic_prod_eq_of_lift hQz Q hQ ν hK) hg₀
  show T.IsRationalPeriodicFunction L _ (gf T ν B)
  refine ⟨fun X _ => ⟨?_, hLam K Ω T hT.o1 hT.o2 r B ν h1 h2 h3 X, fun σ hσ => ?_⟩,
    fun s X hs hd => ?_⟩
  ·
    obtain ⟨⟨Q, hQ, hQm⟩, _⟩ := hT.o7 (r + 2) (Fin.cons X (Fin.cons X₀ B))
    have hsup : (⨆ j, T.fl ((Fin.cons X (Fin.cons X₀ B) : Fin (r + 2) → T.M) j)) ≤ L ⊔ T.fl X := by
      refine iSup_le fun j => ?_
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
      · simpa using (le_sup_right : T.fl X ≤ L ⊔ T.fl X)
      · simpa using hflX₀.trans (le_sup_left : L ≤ L ⊔ T.fl X)
      · simpa using (hflB i).trans (le_sup_left : L ≤ L ⊔ T.fl X)
    rw [key X Q hQ]
    refine mul_mem (mul_mem (fprod_mem ν _ _ fun v => hsup (hQm _))
      (inv_mem (fprod_mem ν _ _ fun v => hsup (hQm _)))) ((le_sup_left : L ≤ L ⊔ T.fl X) hg₀L)
  ·
    obtain ⟨_, _, Qσ, hQσ, hϑσ⟩ := hT.o4 σ
    have hB' : (fun j => σ • (Fin.cons X B : Fin (r + 1) → T.M) j) = Fin.cons (σ • X) B := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simpa using hB i σ hσ
    have e1 : gf T ν B (σ • X) = (ν.prod fun v n => (Qσ (T.intLinearCombination v (Fin.cons X B)) : Ω) ^ n) *
        σ (gf T ν B X) := by
      unfold gf
      rw [map_finsuppProd, ← Finsupp.prod_mul]
      refine Finsupp.prod_congr fun v _ => ?_
      rw [← hB', ← smul_intLinearCombination, hϑσ, mul_zpow, map_zpow₀]
    have hQ1 : (ν.prod fun v n => (Qσ (T.intLinearCombination v (Fin.cons X B)) : Ω) ^ n) = 1 := by
      have hq := quadratic_prod_eq_of_lift hQz (fun w => Qσ (T.intLinearCombination w (Fin.cons X (Fin.cons X₀ B))))
        (isQuadraticUnitsFunction_comp_intLinearCombination T _ Qσ hQσ) ν hK
      simp only [intLinearCombination_i1, intLinearCombination_i2] at hq
      rw [hq]
      unfold Finsupp.prod
      refine Finset.prod_eq_one fun v hv => ?_
      have e2 := hϑσ (T.intLinearCombination v (Fin.cons X₀ B))
      rw [hZ₀ v σ hσ, hσ _ (hϑ₀L v)] at e2
      have e3 : (Qσ (T.intLinearCombination v (Fin.cons X₀ B)) : Ω) = 1 := by
        exact (mul_eq_right₀ (hϑ₀ v hv)).1 e2.symm
      show (Qσ (T.intLinearCombination v (Fin.cons X₀ B)) : Ω) ^ ν v = 1
      rw [e3, one_zpow]
    rw [e1, hQ1, one_mul]
  ·
    have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hs c (hk0L hc)
    obtain ⟨_, hred⟩ := hT.o7 (r + 2) (Fin.cons X (Fin.cons X₀ B))
    obtain ⟨Q, Q', hQ, hQ', hTo⟩ := hred s hsk
    have hY : (fun j => T.red s ((Fin.cons X (Fin.cons X₀ B) : Fin (r + 2) → T.M) j)) =
        Fin.cons (T.red s X) (Fin.cons X₀ B) := by
      funext j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
      · simp
      · simpa using (hT.o6a L hL X₀ hX₀L).2 s hs
      · simpa using (hT.o6a L hL (B i) (hB i)).2 s hs
    rw [hY] at hTo
    have hdv : ∀ v ∈ ν.support, ν v < 0 → T.ϑ (T.intLinearCombination v (Fin.cons (T.red s X) B)) ≠ 0 := by
      intro v hv hneg
      exact (Finset.prod_ne_zero_iff.1 hd) v (Finset.mem_filter.2 ⟨hv, hneg⟩)
    rw [key X Q hQ, key (T.red s X) Q' hQ']
    have hP2 : (ν.prod fun v n => (T.ϑ (T.intLinearCombination (i2 v) (Fin.cons (T.red s X) (Fin.cons X₀ B))) /
        (Q' (i2 v) : Ω)) ^ n) ≠ 0 := by
      unfold Finsupp.prod
      refine Finset.prod_ne_zero_iff.2 fun v hv => zpow_ne_zero _ (div_ne_zero ?_ (Q' _).ne_zero)
      rw [intLinearCombination_i2]; exact hϑ₀ v hv
    refine to_mul s (to_mul s (to_prod s ν _ _ fun v hv => ⟨hTo _, ?_⟩)
      (to_inv s (to_prod s ν _ _ fun v hv => ⟨hTo _, Or.inl ?_⟩) hP2)) (hs _ hg₀L)
    · by_cases hn : ν v < 0
      · left
        rw [intLinearCombination_i1]
        exact div_ne_zero (hdv v hv hn) (Q' _).ne_zero
      · right; omega
    · rw [intLinearCombination_i2]
      exact div_ne_zero (hϑ₀ v hv) (Q' _).ne_zero


end PadicSections.G.Mv
