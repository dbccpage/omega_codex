import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.De
noncomputable section

theorem exists_valuationSubring_comap_eq₃ {N Ω : Type} [Field N] [Field Ω] [Algebra N Ω] (V : ValuationSubring N) :
    ∃ O : ValuationSubring Ω, O.comap (algebraMap N Ω) = V := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap N Ω).comp V.subtype)
  refine ⟨A, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
  rcases V.mem_or_inv_mem x with h1 | h1
  · exact h1
  by_cases hx0 : x = 0
  · rw [hx0]; exact V.zero_mem
  have hu : IsUnit (⟨x⁻¹, h1⟩ : V) := hl.map_nonunit _ (IsUnit.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext (by
    show algebraMap N Ω x⁻¹ * algebraMap N Ω x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one])))
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h2 : x⁻¹ * (y : N) = 1 := congrArg Subtype.val hy
  have h3 : (y : N) = x := by
    have := congrArg (x * ·) h2
    simpa [hx0] using this
  rw [← h3]
  exact y.2

variable {M N Ω : Type} [Field M] [Field N] [Field Ω] [Algebra M N] [Algebra M Ω] [Algebra N Ω]
  [IsScalarTower M N Ω] [Normal M N]

theorem restrictNormalHom_eq_one_of_fixes (η : Ω ≃ₐ[N] Ω) : AlgEquiv.restrictNormalHom (F := M) N (η.restrictScalars M) = 1 := by
  ext x
  apply (algebraMap N Ω).injective
  change algebraMap N Ω (((η.restrictScalars M).restrictNormal N) x) = algebraMap N Ω x
  rw [AlgEquiv.restrictNormal_commutes]
  simp

theorem exists_lift_preserving_valuationSubring [IsGalois M Ω] [IsGalois N Ω] (W : ValuationSubring N) (δ : N ≃ₐ[M] N)
    (hW : ∀ x : N, x ∈ W ↔ δ x ∈ W) :
    ∃ γ : Ω ≃ₐ[M] Ω, AlgEquiv.restrictNormalHom N γ = δ ∧
      ∃ O : ValuationSubring Ω, O.comap (algebraMap N Ω) = W ∧ ∀ z : Ω, z ∈ O ↔ γ z ∈ O := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₃ (Ω := Ω) W
  obtain ⟨δ', hδ'⟩ := AlgEquiv.restrictNormalHom_surjective (F := M) (K₁ := N) Ω δ
  have m1 : ∀ y : N, algebraMap N Ω y ∈ O ↔ y ∈ W := fun y => by rw [← hO]; rfl
  have e1 : ∀ x : N, δ' (algebraMap N Ω x) = algebraMap N Ω (δ x) := fun x => by
    rw [← hδ']
    change _ = algebraMap N Ω ((δ'.restrictNormal N) x)
    rw [AlgEquiv.restrictNormal_commutes]
  let O' : ValuationSubring Ω := O.comap (δ' : Ω →+* Ω)
  have h : ∀ x : N, algebraMap N Ω x ∈ O ↔ algebraMap N Ω x ∈ O' := by
    intro x
    rw [ValuationSubring.mem_comap]
    show _ ↔ δ' (algebraMap N Ω x) ∈ O
    rw [e1, m1, m1]
    exact hW x
  obtain ⟨η, hη⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois O O' h
  refine ⟨δ' * η.restrictScalars M, ?_, O, hO, fun z => ?_⟩
  · rw [map_mul, hδ', restrictNormalHom_eq_one_of_fixes, mul_one]
  · rw [hη z]
    rfl

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.De
