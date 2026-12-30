import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.LeadingCoefficient

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaMorphismSumExtensionProof

open ThetaCubeIdentity

theorem ext_of (hH : ThetaZeroPlacesFinite) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hGv : GenericValuesStatement) (hJ8L : J8L) : ThetaMorphismSumExtension.Ext := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ π' hπ' a D D' e e' c c' hc hc' b
  by_cases hex : ∃ (V : C.CurvePlace₂) (y y' : T.M), π V = ZarhinThetaJacobians.cl T y ∧ π' V = ZarhinThetaJacobians.cl T y' ∧
      T.ϑ (y + y' + b) ≠ 0
  swap
  · exact ⟨0, fun V y y' τ hV hV' _ hb => absurd ⟨V, y, y', hV, hV', hb⟩ hex⟩
  obtain ⟨V₀, y₀, y₀', hV₀, hV₀', hb₀⟩ := hex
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
  have hSum := MorphismAddition.mor_add hT hπ hπ'
  have build : ∀ (V₁ : C.CurvePlace₂) (y₁ y₁' : T.M), π V₁ = ZarhinThetaJacobians.cl T y₁ → π' V₁ = ZarhinThetaJacobians.cl T y₁' →
      T.ϑ (y₁ + y₁' + b) ≠ 0 → ∃ (β : T.M) (φ : C.F),
        (T.ϑ (y₀ + β) ≠ 0 ∧ T.ϑ (y₀ + (a + β)) ≠ 0 ∧ T.ϑ (y₀' + β) ≠ 0 ∧ T.ϑ (y₀' + (a + β)) ≠ 0) ∧
        (T.ϑ (y₁ + β) ≠ 0 ∧ T.ϑ (y₁ + (a + β)) ≠ 0 ∧ T.ϑ (y₁' + β) ≠ 0 ∧ T.ϑ (y₁' + (a + β)) ≠ 0) ∧
        ∀ (V : C.CurvePlace₂) (y y' : T.M), π V = ZarhinThetaJacobians.cl T y → π' V = ZarhinThetaJacobians.cl T y' → T.ϑ (y + y' + b) ≠ 0 →
          T.ϑ (y + β) ≠ 0 → T.ϑ (y + (a + β)) ≠ 0 → T.ϑ (y' + β) ≠ 0 → T.ϑ (y' + (a + β)) ≠ 0 →
          V.1.valuation (e β * e' β * φ) ≤ V.1.valuation (un C V) ^ (-(D V + D' V)) ∧
            C.cf V (un C V) (D V + D' V) (e β * e' β * φ) =
              (c V y : Ω) * c' V y' * (T.ϑ (y + y' + a + b) / T.ϑ (y + y' + b)) := by
    intro V₁ y₁ y₁' hV₁ hV₁' hb₁
    obtain ⟨β, hβ⟩ := hgood {y₁, y₁ + a, y₁', y₁' + a, y₀, y₀ + a, y₀', y₀' + a}
    have g : ∀ X, X ∈ ({y₁, y₁ + a, y₁', y₁' + a, y₀, y₀ + a, y₀', y₀' + a} : Finset T.M) →
        T.ϑ (X + β) ≠ 0 := hβ
    have r : ∀ z, z ∈ ({y₁, y₁', y₀, y₀'} : Finset T.M) → T.ϑ (z + (a + β)) ≠ 0 := by
      intro z hz
      rw [← add_assoc]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact g _ (by simp)
    have hd₁ : dn T a b β y₁ y₁' ≠ 0 := by
      unfold dn
      rw [add_assoc y₁ a β, add_assoc y₁' a β]
      exact mul_ne_zero (mul_ne_zero hb₁ (r _ (by simp))) (r _ (by simp))
    obtain ⟨φ, hφ⟩ := ThetaCubeFunction.phi hXt hJR hGv hJ8L p K k Ω hp hU C hC h T hT π π' hπ hπ' a b β
      ⟨V₁, y₁, y₁', hV₁, hV₁', hd₁⟩
    refine ⟨β, φ, ⟨g _ (by simp), r _ (by simp), g _ (by simp), r _ (by simp)⟩,
      ⟨g _ (by simp), r _ (by simp), g _ (by simp), r _ (by simp)⟩, ?_⟩
    intro V y y' hV hV' hb q1 q2 q3 q4
    have hd : dn T a b β y y' ≠ 0 := by
      unfold dn
      rw [add_assoc y a β, add_assoc y' a β]
      exact mul_ne_zero (mul_ne_zero hb q2) q4
    obtain ⟨hm, hv⟩ := hφ V y y' hV hV' hd
    exact ThetaCubeLocal.loc p K k Ω hp hU C hC T π π' a D D' e e' c c' hc hc' V y y' b β φ hV hV'
      q1 q3 hd hm hv
  obtain ⟨β₀, φ₀, ⟨s1, s2, s3, s4⟩, -, hP₀⟩ := build V₀ y₀ y₀' hV₀ hV₀' hb₀
  refine ⟨e β₀ * e' β₀ * φ₀, fun V y y' τ hV hV' hτ hb => ?_⟩
  subst hτ
  obtain ⟨β₁, φ₁, ⟨t1, t2, t3, t4⟩, ⟨w1, w2, w3, w4⟩, hP₁⟩ := build V y y' hV hV' hb
  let BadP : T.M → Set C.CurvePlace₂ := fun x => {V | ∃ y, π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + x) = 0}
  let BadQ : T.M → Set C.CurvePlace₂ := fun x => {V | ∃ y, π' V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + x) = 0}
  let BadS : Set C.CurvePlace₂ := {V | ∃ z, (π + π') V = ZarhinThetaJacobians.cl T z ∧ T.ϑ (z + b) = 0}
  have hSum0 : (π + π') V₀ = ZarhinThetaJacobians.cl T (y₀ + y₀') := by
    show π V₀ + π' V₀ = _; rw [hV₀, hV₀']; rfl
  have fP : ∀ x, T.ϑ (y₀ + x) ≠ 0 → (BadP x).Finite :=
    fun x hx => hH p K k Ω hp hU C hC h T hT π hπ x ⟨V₀, y₀, hV₀, hx⟩
  have fQ : ∀ x, T.ϑ (y₀' + x) ≠ 0 → (BadQ x).Finite :=
    fun x hx => hH p K k Ω hp hU C hC h T hT π' hπ' x ⟨V₀, y₀', hV₀', hx⟩
  have fS : BadS.Finite := hH p K k Ω hp hU C hC h T hT (π + π') hSum b ⟨V₀, y₀ + y₀', hSum0, hb₀⟩
  have hfin : (BadS ∪ BadP β₀ ∪ BadP (a + β₀) ∪ BadQ β₀ ∪ BadQ (a + β₀) ∪ BadP β₁ ∪ BadP (a + β₁) ∪
      BadQ β₁ ∪ BadQ (a + β₁) ∪ ((D + D').support : Set C.CurvePlace₂)).Finite :=
    (((((((((fS.union (fP _ s1)).union (fP _ s2)).union (fQ _ s3)).union (fQ _ s4)).union
      (fP _ t1)).union (fP _ t2)).union (fQ _ t3)).union (fQ _ t4)).union (D + D').support.finite_toSet)
  have heq : e β₁ * e' β₁ * φ₁ = e β₀ * e' β₀ * φ₀ := by
    apply eq_of_infinite_valuation_sub_lt_one C hu hdiv hfin.infinite_compl
    intro V' hV'
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (π V')
    obtain ⟨z', hz'⟩ := QuotientAddGroup.mk_surjective (π' V')
    have hz1 : π V' = ZarhinThetaJacobians.cl T z := hz.symm
    have hz2 : π' V' = ZarhinThetaJacobians.cl T z' := hz'.symm
    have hzs : (π + π') V' = ZarhinThetaJacobians.cl T (z + z') := by
      show π V' + π' V' = _; rw [hz1, hz2]; rfl
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, Finset.mem_coe,
      Finsupp.mem_support_iff, not_not] at hV'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩ := hV'
    have nP : ∀ x, V' ∉ BadP x → T.ϑ (z + x) ≠ 0 := fun x hx h0 => hx ⟨z, hz1, h0⟩
    have nQ : ∀ x, V' ∉ BadQ x → T.ϑ (z' + x) ≠ 0 := fun x hx h0 => hx ⟨z', hz2, h0⟩
    have nS : T.ϑ (z + z' + b) ≠ 0 := fun h0 => n0 ⟨z + z', hzs, h0⟩
    obtain ⟨l0, c0⟩ := hP₀ V' z z' hz1 hz2 nS (nP _ n1) (nP _ n2) (nQ _ n3) (nQ _ n4)
    obtain ⟨l1, c1⟩ := hP₁ V' z z' hz1 hz2 nS (nP _ n5) (nP _ n6) (nQ _ n7) (nQ _ n8)
    have h00 : D V' + D' V' = 0 := by rw [← Finsupp.add_apply]; exact n9
    rw [h00, neg_zero, zpow_zero] at l0 l1
    rw [h00] at c0 c1
    exact valuation_sub_lt_one_of_constCoeff_eq C (hu V') (hcf V').2.1 (hcf V').2.2.1 l0 l1 (c0.trans c1.symm)
  rw [← heq]
  exact hP₁ V y y' hV hV' hb w1 w2 w3 w4

end ThetaMorphismSumExtensionProof

end PadicSections.G.Mv
