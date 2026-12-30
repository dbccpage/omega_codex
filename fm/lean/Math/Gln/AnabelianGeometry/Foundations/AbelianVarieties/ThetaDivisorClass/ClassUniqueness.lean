import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.UnitsAreConstants
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ZeroFinitenessStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.LinearEquivalenceInvariance

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sub_mem_prin_of_hasThetaPullbackDatum (hH : ThetaZeroPlacesFinite) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : Mor k C T π) (a : T.M) (D D' : C.Dv)
    (hK : HasThetaPullbackDatum C T π a D) (hK' : HasThetaPullbackDatum C T π a D') : D - D' ∈ B.Prin Ω C.F := by
  obtain ⟨e, c, hc⟩ := hK
  obtain ⟨e₁, c₁, hc₁⟩ := hK'
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  have hdiv := hbase.2.2.1
  have hinf : Infinite C.CurvePlace₂ := hbase.2.2.2.2.1
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hF
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  have EX : ∀ (b : T.M) (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0 →
      T.ϑ (y + a + b) ≠ 0 →
      V.1.valuation (e b) = V.1.valuation (un C V) ^ (-D V) ∧
      V.1.valuation (e₁ b) = V.1.valuation (un C V) ^ (-D' V) ∧
      (D V = 0 → D' V = 0 → C.cf V (un C V) 0 (e₁ b / e b) = (c₁ V y : Ω) / (c V y : Ω)) := by
    intro b V y hV h1 h2
    obtain ⟨hf, hfc⟩ := hc V y b _ hV rfl h1
    obtain ⟨hg, hgc⟩ := hc₁ V y b _ hV rfl h1
    have hr : T.ϑ (y + a + b) / T.ϑ (y + b) ≠ 0 := div_ne_zero h2 h1
    have hfc' : C.cf V (un C V) (D V) (e b) ≠ 0 := by
      rw [hfc]; exact mul_ne_zero (Units.ne_zero _) hr
    have hgc' : C.cf V (un C V) (D' V) (e₁ b) ≠ 0 := by
      rw [hgc]; exact mul_ne_zero (Units.ne_zero _) hr
    refine ⟨valuation_eq_of_coeff_ne_zero C (hu V) (hcf V).2.2.1 hdiv hf hfc',
      valuation_eq_of_coeff_ne_zero C (hu V) (hcf V).2.2.1 hdiv hg hgc', fun z1 z2 => ?_⟩
    rw [z1] at hf hfc hfc'
    rw [z2] at hg hgc hgc'
    obtain ⟨-, hq0⟩ := valuation_div_eq_one_and_constCoeff C (hu V) (hcf V).1 (hcf V).2.1 (hcf V).2.2.1 hdiv
      hf hfc' hg hgc'
    have u1 := Units.ne_zero (c V y)
    have u2 := Units.ne_zero (c₁ V y)
    rw [hq0, hfc, hgc]
    field_simp
  let Bad : T.M → Set C.CurvePlace₂ := fun x => {V | ∃ y, π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + x) = 0}
  have hgood : ∀ F : Finset T.M, ∃ b, ∀ X ∈ F, T.ϑ (X + b) ≠ 0 := by
    intro F
    obtain ⟨A, -, hA⟩ := hT.o11 F {1} (by
      intro n hn
      rw [Finset.mem_singleton] at hn
      subst hn
      exact fun hd => hp.not_dvd_one (by exact_mod_cast hd))
    exact ⟨A, fun X hX => by simpa using hA X hX 1 (Finset.mem_singleton_self 1)⟩
  obtain ⟨V₀⟩ := (inferInstance : Nonempty C.CurvePlace₂)
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π V₀)
  have hy₀' : π V₀ = ZarhinThetaJacobians.cl T y₀ := hy₀.symm
  have hBad : ∀ x, T.ϑ (y₀ + x) ≠ 0 → (Bad x).Finite :=
    fun x hx => hH p K k Ω hp hU C hC h T hT π hπ x ⟨V₀, y₀, hy₀', hx⟩
  obtain ⟨b₀, hb₀⟩ := hgood {y₀, y₀ + a}
  have claim : ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y →
      V.1.valuation (e₁ b₀ / e b₀) = V.1.valuation (un C V) ^ ((D - D') V) := by
    intro V y hV
    obtain ⟨b, hb⟩ := hgood {y, y + a, y₀, y₀ + a}
    have e1 : e₁ b / e b = e₁ b₀ / e b₀ := by
      have hfin : (Bad b₀ ∪ Bad (a + b₀) ∪ Bad b ∪ Bad (a + b) ∪ (D.support : Set C.CurvePlace₂) ∪
          (D'.support : Set C.CurvePlace₂)).Finite := by
        refine (((((hBad b₀ ?_).union (hBad (a + b₀) ?_)).union (hBad b ?_)).union
          (hBad (a + b) ?_)).union D.support.finite_toSet).union D'.support.finite_toSet
        · exact hb₀ y₀ (by simp)
        · rw [← add_assoc]; exact hb₀ (y₀ + a) (by simp)
        · exact hb y₀ (by simp)
        · rw [← add_assoc]; exact hb (y₀ + a) (by simp)
      apply eq_of_infinite_valuation_sub_lt_one C hu hdiv hfin.infinite_compl
      intro V' hV'
      obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (π V')
      have hV'' : π V' = ZarhinThetaJacobians.cl T y' := hy'.symm
      simp only [Set.mem_compl_iff, Set.mem_union, not_or, Finset.mem_coe,
        Finsupp.mem_support_iff, not_not] at hV'
      obtain ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := hV'
      have g1 : T.ϑ (y' + b₀) ≠ 0 := fun hz => n1 ⟨y', hV'', hz⟩
      have g2 : T.ϑ (y' + a + b₀) ≠ 0 := fun hz => n2 ⟨y', hV'', by rw [← add_assoc]; exact hz⟩
      have g3 : T.ϑ (y' + b) ≠ 0 := fun hz => n3 ⟨y', hV'', hz⟩
      have g4 : T.ϑ (y' + a + b) ≠ 0 := fun hz => n4 ⟨y', hV'', by rw [← add_assoc]; exact hz⟩
      obtain ⟨a1, a2, a3⟩ := EX b₀ V' y' hV'' g1 g2
      obtain ⟨b1, b2, b3⟩ := EX b V' y' hV'' g3 g4
      have hv0 : V'.1.valuation (un C V') ≠ 0 := B.Voc_unif_ne_zero V' (hu V')
      have q1 : V'.1.valuation (e₁ b₀ / e b₀) ≤ 1 := by
        rw [map_div₀, a1, a2, n5, n6, neg_zero, zpow_zero, div_one]
      have q2 : V'.1.valuation (e₁ b / e b) ≤ 1 := by
        rw [map_div₀, b1, b2, n5, n6, neg_zero, zpow_zero, div_one]
      exact valuation_sub_lt_one_of_constCoeff_eq C (hu V') (hcf V').2.1 (hcf V').2.2.1 q1 q2
        ((a3 n5 n6).trans (b3 n5 n6).symm)
    rw [← e1]
    obtain ⟨b1, b2, -⟩ := EX b V y hV (hb y (by simp)) (hb (y + a) (by simp))
    have hv0 : V.1.valuation (un C V) ≠ 0 := B.Voc_unif_ne_zero V (hu V)
    rw [map_div₀, b1, b2, ← zpow_sub₀ hv0, Finsupp.sub_apply]
    congr 1; ring
  have hG0 : e₁ b₀ / e b₀ ≠ 0 := by
    intro hz
    have := claim V₀ y₀ hy₀'
    rw [hz, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero V₀ (hu V₀)) this.symm
  refine ⟨e₁ b₀ / e b₀, hG0, fun V t ht => ?_⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
  rw [claim V y hy.symm]
  have htt : V.1.valuation t = V.1.valuation (un C V) :=
    le_antisymm ((hu V).2 t ht.1) (ht.2 _ (hu V).1)
  rw [htt]

end PadicSections.G.Mv
