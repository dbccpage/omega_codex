import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LocalConditionProduct

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_thetaLocalCondition_add (hH : ThetaZeroPlacesFinite) (hH1 : ThetaRatioIsValue) (p : ℕ) (K k Ω : Type) [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : Mor k C T π) (a a' : T.M) (D D' : C.Dv) (e e' : T.M → C.F)
    (c c' : C.CurvePlace₂ → T.M → Ωˣ) (hc : Kvc C T π a D e c) (hc' : Kvc C T π a' D' e' c') (b : T.M) :
    ∃ f : C.F, ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0 →
      ThetaLocalCondition C T V y (a + a') b (D + D') ((c V y : Ω) * (c' V y : Ω)) f := by
  by_cases hex : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) ≠ 0
  swap
  · exact ⟨0, fun V y hV hb => absurd ⟨V, y, hV, hb⟩ hex⟩
  obtain ⟨V₀, y₀, hV₀, hb₀⟩ := hex
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  have hdiv := hbase.2.2.1
  have hinf : Infinite C.CurvePlace₂ := hbase.2.2.2.2.1
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hF
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  have hgood : ∀ F : Finset T.M, ∃ β, ∀ X ∈ F, T.ϑ (X + β) ≠ 0 := by
    intro F
    obtain ⟨A, -, hA⟩ := hT.o11 F {1} (by
      intro n hn
      rw [Finset.mem_singleton] at hn
      subst hn
      exact fun hd => hp.not_dvd_one (by exact_mod_cast hd))
    exact ⟨A, fun X hX => by simpa using hA X hX 1 (Finset.mem_singleton_self 1)⟩
  have build : ∀ (V₁ : C.CurvePlace₂) (y₁ : T.M), π V₁ = ZarhinThetaJacobians.cl T y₁ → T.ϑ (y₁ + b) ≠ 0 →
      ∃ (β : T.M) (φ : C.F), (T.ϑ (y₀ + β) ≠ 0 ∧ T.ϑ (y₀ + (a + β)) ≠ 0 ∧
        T.ϑ (y₀ + (a' + β)) ≠ 0) ∧ (T.ϑ (y₁ + β) ≠ 0 ∧ T.ϑ (y₁ + (a + β)) ≠ 0 ∧
        T.ϑ (y₁ + (a' + β)) ≠ 0) ∧
        ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0 → T.ϑ (y + β) ≠ 0 →
          T.ϑ (y + (a + β)) ≠ 0 → T.ϑ (y + (a' + β)) ≠ 0 →
          ThetaLocalCondition C T V y (a + a') b (D + D') ((c V y : Ω) * (c' V y : Ω)) (e β * e' β * φ) := by
    intro V₁ y₁ hV₁ hb₁
    obtain ⟨β, hβ⟩ := hgood {y₁, y₁ + a, y₁ + a', y₀, y₀ + a, y₀ + a'}
    have g : ∀ X, X ∈ ({y₁, y₁ + a, y₁ + a', y₀, y₀ + a, y₀ + a'} : Finset T.M) →
        T.ϑ (X + β) ≠ 0 := hβ
    have r1 : T.ϑ (y₁ + (a + β)) ≠ 0 := by rw [← add_assoc]; exact g _ (by simp)
    have r2 : T.ϑ (y₁ + (a' + β)) ≠ 0 := by rw [← add_assoc]; exact g _ (by simp)
    have r3 : T.ϑ (y₀ + (a + β)) ≠ 0 := by rw [← add_assoc]; exact g _ (by simp)
    have r4 : T.ϑ (y₀ + (a' + β)) ≠ 0 := by rw [← add_assoc]; exact g _ (by simp)
    obtain ⟨φ, hφ⟩ := hH1 p K k Ω hp hU C hC h T hT π hπ 3 ![a + a' + b, β, β] ![b, a + β, a' + β]
      (by simp [Fin.sum_univ_three]; abel)
      ⟨V₁, y₁, hV₁, by
        simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        exact mul_ne_zero (mul_ne_zero hb₁ r1) r2⟩
    refine ⟨β, φ, ⟨g _ (by simp), r3, r4⟩, ⟨g _ (by simp), r1, r2⟩, ?_⟩
    intro V y hV hb q1 q2 q3
    have hd : T.ThetaTranslateProduct ![b, a + β, a' + β] y ≠ 0 := by
      simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact mul_ne_zero (mul_ne_zero hb q2) q3
    obtain ⟨hm, hv⟩ := hφ V y hV hd
    refine thetaLocalCondition_mul p K k Ω hp hU C hC T π a a' D D' e e' c c' hc hc' V y b β φ hV hb q1 q2 q3
      hm ?_
    rw [hv]
    simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  obtain ⟨β₀, φ₀, ⟨s1, s2, s3⟩, -, hP₀⟩ := build V₀ y₀ hV₀ hb₀
  refine ⟨e β₀ * e' β₀ * φ₀, fun V y hV hb => ?_⟩
  obtain ⟨β₁, φ₁, ⟨t1, t2, t3⟩, ⟨w1, w2, w3⟩, hP₁⟩ := build V y hV hb
  let Bad : T.M → Set C.CurvePlace₂ := fun x => {V | ∃ y, π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + x) = 0}
  have hBad : ∀ x, T.ϑ (y₀ + x) ≠ 0 → (Bad x).Finite :=
    fun x hx => hH p K k Ω hp hU C hC h T hT π hπ x ⟨V₀, y₀, hV₀, hx⟩
  have hfin : (Bad b ∪ Bad β₀ ∪ Bad (a + β₀) ∪ Bad (a' + β₀) ∪ Bad β₁ ∪ Bad (a + β₁) ∪
      Bad (a' + β₁) ∪ ((D + D').support : Set C.CurvePlace₂)).Finite :=
    ((((((((hBad b hb₀).union (hBad _ s1)).union (hBad _ s2)).union (hBad _ s3)).union
      (hBad _ t1)).union (hBad _ t2)).union (hBad _ t3)).union (D + D').support.finite_toSet)
  have heq : e β₁ * e' β₁ * φ₁ = e β₀ * e' β₀ * φ₀ := by
    apply eq_of_infinite_valuation_sub_lt_one C hu hdiv hfin.infinite_compl
    intro V' hV'
    obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (π V')
    have hV'' : π V' = ZarhinThetaJacobians.cl T y' := hy'.symm
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, Finset.mem_coe,
      Finsupp.mem_support_iff, not_not] at hV'
    obtain ⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩ := hV'
    have nz : ∀ x, V' ∉ Bad x → T.ϑ (y' + x) ≠ 0 := fun x hx hz => hx ⟨y', hV'', hz⟩
    obtain ⟨l0, c0⟩ := hP₀ V' y' hV'' (nz _ n1) (nz _ n2) (nz _ n3) (nz _ n4)
    obtain ⟨l1, c1⟩ := hP₁ V' y' hV'' (nz _ n1) (nz _ n5) (nz _ n6) (nz _ n7)
    rw [n8, neg_zero, zpow_zero] at l0 l1
    rw [n8] at c0 c1
    exact valuation_sub_lt_one_of_constCoeff_eq C (hu V') (hcf V').2.1 (hcf V').2.2.1 l0 l1 (c0.trans c1.symm)
  rw [← heq]
  exact hP₁ V y hV hb w1 w2 w3

end PadicSections.G.Mv
