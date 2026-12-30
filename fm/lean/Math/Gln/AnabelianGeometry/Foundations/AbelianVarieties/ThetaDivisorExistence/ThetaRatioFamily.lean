import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.AvoidingFiniteSets
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.GeometricExistence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_rational_forall_theta_add_ne_zero (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (F : Finset T.M) :
    ∃ β, T.IsFixedOverSubfield (k0 K k Ω) β ∧ ∀ X ∈ F, T.ϑ (X + β) ≠ 0 := by
  obtain ⟨A, hA0, hA⟩ := hT.o11 F {1} (by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact fun hd => hp.not_dvd_one (by exact_mod_cast hd))
  exact ⟨A, hA0, fun X hX => by simpa using hA X hX 1 (Finset.mem_singleton_self 1)⟩

theorem exists_thetaRatio_family (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (a : T.M) :
    ∃ b₁ : T.M, T.IsFixedOverSubfield (k0 K k Ω) b₁ ∧ ∃ (D : C.Dv) (e : T.M → C.F) (c : C.CurvePlace₂ → T.M → Ωˣ),
      Kvc C T π a D e c ∧ ∀ b : T.M, (∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧
        T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0) → ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y →
        T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0 → e b ∈ V.1 ∧
        C.vl V (e b) = T.ϑ (y + (a + b)) * T.ϑ (y + b₁) / (T.ϑ (y + b) * T.ϑ (y + (a + b₁))) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hF
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  obtain ⟨V₀, y₀, hV₀, -⟩ := exists_place_notMem_finite₂ p K k Ω hp hU C hC h T hT π hπ (Set.finite_empty (α := C.CurvePlace₂))
  obtain ⟨b₁, hb₁k, hb₁⟩ := exists_rational_forall_theta_add_ne_zero p K k Ω hp hU C hC h T hT π hπ {y₀, y₀ + a}
  have g1 : T.ϑ (y₀ + b₁) ≠ 0 := hb₁ _ (by simp)
  have g2 : T.ϑ (y₀ + (a + b₁)) ≠ 0 := by rw [← add_assoc]; exact hb₁ _ (by simp)
  have hrep : ∀ V : C.CurvePlace₂, ∃ y, π V = ZarhinThetaJacobians.cl T y := fun V => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
    exact ⟨y, hy.symm⟩
  choose yV hyV using hrep
  have hβ : ∀ V : C.CurvePlace₂, ∃ β : T.M, ∀ X ∈ ({yV V, yV V + a, y₀, y₀ + a} : Finset T.M),
      T.ϑ (X + β) ≠ 0 := fun V => exists_forall_theta_add_ne_zero p K k Ω hp hU C hC h T hT π hπ _
  choose β hβ using hβ
  have q1 : ∀ V, T.ϑ (y₀ + β V) ≠ 0 := fun V => hβ V _ (by simp)
  have q2 : ∀ V, T.ϑ (y₀ + (a + β V)) ≠ 0 := fun V => by rw [← add_assoc]; exact hβ V _ (by simp)
  have q3 : ∀ V, T.ϑ (yV V + β V) ≠ 0 := fun V => hβ V _ (by simp)
  have q4 : ∀ V, T.ϑ (yV V + (a + β V)) ≠ 0 := fun V => by
    rw [← add_assoc]; exact hβ V _ (by simp)
  have hψ : ∀ V : C.CurvePlace₂, ∃ ψ : C.F, ∀ (V' : C.CurvePlace₂) (y : T.M), π V' = ZarhinThetaJacobians.cl T y →
      T.ϑ (y + (a + b₁)) * T.ϑ (y + β V) ≠ 0 → ψ ∈ V'.1 ∧
      C.vl V' ψ = T.ϑ (y + b₁) * T.ϑ (y + (a + β V)) / (T.ϑ (y + (a + b₁)) * T.ϑ (y + β V)) :=
    fun V => exists_placeValue_eq_thetaRatio p K k Ω hp hU C hC h T hT π hπ b₁ (a + β V) (a + b₁) (β V) (by abel)
      ⟨V₀, y₀, hV₀, mul_ne_zero g2 (q1 V)⟩
  choose ψ hψ using hψ
  have hψ0 : ∀ V, ψ V ≠ 0 := by
    intro V h0
    obtain ⟨-, hv⟩ := hψ V V₀ y₀ hV₀ (mul_ne_zero g2 (q1 V))
    rw [h0, placeValue_map_zero] at hv
    exact div_ne_zero (mul_ne_zero g1 (q2 V)) (mul_ne_zero g2 (q1 V)) hv.symm
  choose Dψ hDψ using fun V => hdiv (ψ V) (hψ0 V)
  have hS : (ThetaVanishingPlaces C T π b₁ ∪ ThetaVanishingPlaces C T π (a + b₁)).Finite :=
    (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ b₁ V₀ y₀ hV₀ g1).union (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ (a + b₁) V₀ y₀ hV₀ g2)
  have hsupp : ∀ V, -(Dψ V V) ≠ 0 → V ∈ hS.toFinset := by
    intro V hne
    rw [Set.Finite.mem_toFinset]
    by_contra hVS
    rw [Set.mem_union, not_or] at hVS
    have z1 : T.ϑ (yV V + b₁) ≠ 0 := fun hz => hVS.1 ⟨yV V, hyV V, hz⟩
    have z2 : T.ϑ (yV V + (a + b₁)) ≠ 0 := fun hz => hVS.2 ⟨yV V, hyV V, hz⟩
    obtain ⟨hm, hv⟩ := hψ V V (yV V) (hyV V) (mul_ne_zero z2 (q3 V))
    have hv0 : C.vl V (ψ V) ≠ 0 := by
      rw [hv]; exact div_ne_zero (mul_ne_zero z1 (q4 V)) (mul_ne_zero z2 (q3 V))
    exact hne (by rw [divisor_apply_eq_zero_of_placeValue_ne_zero p K k Ω hp hU C hC hm hv0 (hDψ V), neg_zero])
  let D : C.Dv := Finsupp.onFinset hS.toFinset (fun V => -(Dψ V V)) hsupp
  have hD : ∀ V, D V = -(Dψ V V) := fun V => Finsupp.onFinset_apply
  have hval : ∀ V : C.CurvePlace₂, V.1.valuation (ψ V) = V.1.valuation (un C V) ^ (-D V) := by
    intro V; rw [hD, neg_neg]; exact hDψ V V (un C V) (hu V)
  have H1e : ∀ b : T.M, (∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧
      T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0) → ∃ φ : C.F, ∀ (V : C.CurvePlace₂) (y : T.M),
      π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0 → φ ∈ V.1 ∧
      C.vl V φ = T.ϑ (y + (a + b)) * T.ϑ (y + b₁) / (T.ϑ (y + b) * T.ϑ (y + (a + b₁))) :=
    fun b hb => exists_placeValue_eq_thetaRatio p K k Ω hp hU C hC h T hT π hπ (a + b) b₁ b (a + b₁) (by abel) hb
  let e : T.M → C.F := fun b => if hb : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧
      T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0 then (H1e b hb).choose else 0
  let u : C.CurvePlace₂ → T.M → Ω := fun V y =>
    C.cf V (un C V) (D V) (ψ V) * (T.ϑ (y + β V) / T.ϑ (y + (a + β V)))
  let c : C.CurvePlace₂ → T.M → Ωˣ := fun V y => if hc : u V y ≠ 0 then Units.mk0 _ hc else 1
  refine ⟨b₁, hb₁k, D, e, c, ?_, fun b hex => ?_⟩
  swap
  · intro V y hV hd
    have heb : e b = (H1e b hex).choose := dif_pos hex
    rw [heb]
    exact (H1e b hex).choose_spec V y hV hd
  intro V y b τ hV hτ hb
  subst hτ
  have w1 : T.ϑ (y + β V) ≠ 0 := theta_add_ne_zero_of_cl_eq p K k Ω hp hU C hC h T hT π hπ (hyV V) hV _ (q3 V)
  have w2 : T.ϑ (y + (a + β V)) ≠ 0 := theta_add_ne_zero_of_cl_eq p K k Ω hp hU C hC h T hT π hπ (hyV V) hV _ (q4 V)
  have hu0 : u V y ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero_of_valuation_eq C (hu V) (hcf V).2.2.1 (hval V)) (div_ne_zero w1 w2)
  have hcV : ((c V y : Ωˣ) : Ω) = u V y := by simp only [c, dif_pos hu0, Units.val_mk0]
  have hfb := thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ b V y hV hb
  have hfab := thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ (a + b₁) V₀ y₀ hV₀ g2
  obtain ⟨V₁, y₁, hV₁, hV₁S⟩ := exists_place_notMem_finite₂ p K k Ω hp hU C hC h T hT π hπ (hfb.union hfab)
  have hex : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0 :=
    ⟨V₁, y₁, hV₁, mul_ne_zero (fun hz => hV₁S (Or.inl ⟨y₁, hV₁, hz⟩))
      (fun hz => hV₁S (Or.inr ⟨y₁, hV₁, hz⟩))⟩
  have heb : e b = (H1e b hex).choose := dif_pos hex
  obtain ⟨φ', hφ'⟩ := exists_placeValue_eq_thetaRatio p K k Ω hp hU C hC h T hT π hπ (a + b) (β V) b (a + β V) (by abel)
    ⟨V, y, hV, mul_ne_zero hb w2⟩
  have hid : e b = ψ V * φ' := by
    rw [heb]
    exact thetaRatioValue_eq p K k Ω hp hU C hC T π a b b₁ (β V) _ (ψ V) φ' (H1e b hex).choose_spec
      (hψ V) hφ' (((hfb.union hfab).union (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ (β V) V₀ y₀ hV₀ (q1 V))).union
        (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ (a + β V) V₀ y₀ hV₀ (q2 V)))
  obtain ⟨hm', hv'⟩ := hφ' V y hV (mul_ne_zero hb w2)
  have hloc := localConditions_mul p K k Ω hp hU C hC T V y a b (β V) D (ψ V) φ' (hval V) hb w2 hm' hv'
  rw [hid, hcV]
  exact hloc

end PadicSections.G.Mv
