import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfinitelyManyCentres.EtaleCoordinate

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem fq_of_find_of_eq_neg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C : Cv K Ω}
    (π₁ π₂ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : π₂ = -π₁) (hF : Find C T π₁ π₂) : HasFiniteSumFibresAwayFromZero C C T π₁ π₂ := by
  intro y
  by_cases hy : y = 0
  · exact Or.inr hy
  · left
    refine (hF 1 one_ne_zero y).subset fun V hV => ⟨fun he => hy ?_, by simpa using hV⟩
    have : π₁ V.1 + π₂ V.2 = y := hV
    rw [← this, hπ, he]; simp

theorem constantValueAtDiagonalCentres_of (hT6 : T6) (hD0a : D0a) (hD1a : D1a) (hDe2 : DerivationStatementTwo) : ConstantValueAtDiagonalCentres := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀ ⟨s₀, V₀, hA₀, hup₀⟩ b hb
  have hC0 : C.IsCurveModel := hC'.1
  have : IsAlgClosed Ω := hU.2.2.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC0
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.1 W
  have h6 := hT6 p K k Ω hp hU h T hT' C C S hS' (fq_of_find_of_eq_neg S.π₁ S.π₂ hπ hF) hO x
  have hup : ∀ (s : Sp Ω) (V : C.CurvePlace₂), S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → S.Up (k0 K k Ω) x s := by
    intro s V hA
    refine ⟨hA.1, ?_⟩
    have hl : T.red s (S.rep x) - T.red s₀ (S.rep x) ∈ T.Λ := by
      have := T.Λ.sub_mem hA.2.2.2 hA₀.2.2.2
      simpa using this
    have e : T.red s (S.rep x) + S.b₀ = (T.red s₀ (S.rep x) + S.b₀) + (T.red s (S.rep x) - T.red s₀ (S.rep x)) := by abel
    rw [e, ThetaShiftCharacter.theta_shift T hT' _ _ hl]
    exact mul_ne_zero (mul_ne_zero (ThetaShiftCharacter.cx_ne_zero T _) (ThetaShiftCharacter.chi_ne T _ _)) hup₀.2
  have hbw : ∀ (s : Sp Ω) (V : C.CurvePlace₂), S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → b ∈ s.w := by
    intro s V hA
    have hR := (h6.2.2.1 s hA.1).1 (hup s V hA)
    exact mem_valuationSubring_of_isIntegral_subalgebra₂ s.w (S.Rx (k0 K k Ω) x) hR b hb.2
  by_cases hb0 : b = 0
  · refine ⟨0, fun s V hA => ?_⟩
    rw [hb0]; exact ⟨s.w.zero_mem, map_zero _⟩
  obtain ⟨s₁, hD⟩ := ((hD0a p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀).1 s₀ V₀ hA₀).1
  obtain ⟨j, f, hf0, hfL, hto⟩ := (hD0a p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀).2
    s₁ b hD hb.1 hb0
  have hG2 : G2 C C (k0 K k Ω) S.P₁ S.P₂ := hS'.2.2.2.2.2.1
  have ht0F : S.Δ₁.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl S.Δ₁.h₀)
  have ht0P : S.Δ₁.t₀ ∈ S.P₂.1 := ((genericValuesStatement_holds p K k Ω hp hU C hC0 (k0 K k Ω)).2 S.P₂).1.1 hG2.1 _ ht0F
  have hδ : s₁.SpecializesTo₂ (S.δ S.Δ₁.t₀) 0 := by
    have h1 := hD.2.2.1 _ ht0F ht0P
    have h2 := hD.1 _ (placeValue_mem_ptF C _ S.P₂ _ ht0F ht0P)
    have := ImplicitDifferentiationAtPlace.to_add s₁ h1 (ImplicitDifferentiationAtPlace.to_neg s₁ h2)
    simpa [Sf.δ, sub_eq_add_neg] using this
  have hvf : C.vl S.P₂ f ≠ 0 := value_ne_zero_at_genericPoint C hcj hun _ S.P₂ hG2.1 f hfL hf0
  have hvl0 : C.vl S.P₂ (0 : C.F) = 0 := by simpa using value_algebraMap₂ C S.P₂ 0
  obtain ⟨f₀, hf₀L, hto₀⟩ : ∃ f₀ ∈ C.FunctionSubfieldOver (k0 K k Ω), s₁.SpecializesTo₂ b (C.vl S.P₂ f₀) := by
    rcases lt_trichotomy j 0 with hj | hj | hj
    · exfalso
      obtain ⟨n, hn⟩ : ∃ n : ℕ, j = -((n + 1 : ℕ) : ℤ) := ⟨(-j - 1).toNat, by omega⟩
      have hbb := hbw s₁ S.P₂ hD.2
      have e : b / S.δ S.Δ₁.t₀ ^ j = b * S.δ S.Δ₁.t₀ ^ (n + 1) := by
        rw [hn, zpow_neg, zpow_natCast, div_inv_eq_mul]
      rw [e] at hto
      have h0 := SpecializationComposition.to_mul s₁ ⟨hbb, rfl⟩ (ImplicitDifferentiationAtPlace.to_pow s₁ hδ (n + 1))
      rw [zero_pow (Nat.succ_ne_zero n), mul_zero] at h0
      exact hvf (SpecializationComposition.to_unique s₁ hto h0)
    · refine ⟨f, hfL, ?_⟩
      simpa [hj] using hto
    · refine ⟨0, zero_mem _, ?_⟩
      obtain ⟨n, hn⟩ : ∃ n : ℕ, j = ((n + 1 : ℕ) : ℤ) := ⟨(j - 1).toNat, by omega⟩
      have hδ0 : S.δ S.Δ₁.t₀ ≠ 0 := by
        intro h0
        rw [hn, h0, zpow_natCast, zero_pow (Nat.succ_ne_zero n), div_zero] at hto
        exact hvf (SpecializationComposition.to_unique s₁ hto (ImplicitDifferentiationAtPlace.to_zero s₁))
      have e : b = (b / S.δ S.Δ₁.t₀ ^ j) * S.δ S.Δ₁.t₀ ^ (n + 1) := by
        rw [hn, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hδ0)]
      have h0 := SpecializationComposition.to_mul s₁ hto (ImplicitDifferentiationAtPlace.to_pow s₁ hδ (n + 1))
      rw [zero_pow (Nat.succ_ne_zero n), mul_zero, ← e] at h0
      rw [hvl0]; exact h0
  have hLd : S.IsLeadingCoefficient (k0 K k Ω) s₁ 0 b f₀ := ⟨hf₀L, by simpa using hto₀⟩
  have hD1 : ∀ V : C.CurvePlace₂, f₀ ∈ V.1 ∧ ∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → s.SpecializesTo₂ b (C.vl V f₀) := by
    intro V
    obtain ⟨τ, hτ⟩ := exists_etale_coordinate hDe2 hp hU C hC0 S.Δ₁ V
    have := hD1a p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀ s₁ V τ b 0 f₀ hD hτ hb.1
      (fun s hA => hbw s V hA) le_rfl hLd
    simpa using this
  have hmem : f₀ ∈ B.LSp (0 : C.Dv) := Submodule.subset_span (fun V t _ => by
    simpa using (V.1.valuation_le_one_iff _).2 (hD1 V).1)
  obtain ⟨c, hc⟩ := PoleOrderDivisor.const_of_mem_zero hC0.1 hmem
  refine ⟨c, fun s V hA => ?_⟩
  have := (hD1 V).2 s hA
  rwa [hc, value_algebraMap₂] at this

end PadicSections.G
