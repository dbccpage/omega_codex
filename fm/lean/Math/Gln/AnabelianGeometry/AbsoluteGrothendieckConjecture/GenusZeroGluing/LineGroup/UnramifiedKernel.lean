import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.MaximalRankQuotient

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
variable (l : ℕ) [Fact l.Prime] {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

def geN {n : ℕ} (y : Fin n → K) : Subgroup (Ω ≃ₐ[RatFunc K] Ω) where
  carrier := {γ | InL l K y γ}
  one_mem' := ⟨one_mem _, fun V _ _ _ _ => one_mem V⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun V h1 h2 h3 h4 =>
    mul_mem (ha.2 V h1 h2 h3 h4) (hb.2 V h1 h2 h3 h4)⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun V h1 h2 h3 h4 => inv_mem (ha.2 V h1 h2 h3 h4)⟩

omit [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem aut_algebraMap_constant (τ : Ω ≃ₐ[RatFunc K] Ω) (c : K) [IsScalarTower K (RatFunc K) Ω] :
    τ (algebraMap K Ω c) = algebraMap K Ω c := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) Ω, τ.commutes]

omit [IsAlgClosure (RatFunc K) Ω] in
theorem isAlgebraic_aut_apply (τ : Ω ≃ₐ[RatFunc K] Ω) {z : Ω} (hz : IsAlgebraic K z) : IsAlgebraic K (τ z) :=
  hz.algHom ((τ.restrictScalars K).toAlgHom)

theorem ge_geo_conj (τ : Ω ≃ₐ[RatFunc K] Ω) {γ : Ω ≃ₐ[RatFunc K] Ω} (h : γ ∈ Geo K Ω) :
    τ * γ * τ⁻¹ ∈ Geo K Ω := fun z hz => by
  have hs : τ⁻¹ z = τ.symm z := rfl
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs, h _ (isAlgebraic_aut_apply τ.symm hz), AlgEquiv.apply_symm_apply]

theorem ge_out_conj {n : ℕ} {y : Fin n → K} {γ : Ω ≃ₐ[RatFunc K] Ω} (h : Out K y γ) (τ : Ω ≃ₐ[RatFunc K] Ω) :
    Out K y (τ * γ * τ⁻¹) := by
  obtain ⟨O, a, hA, hne, hI⟩ := h
  have hs : ∀ z, τ⁻¹ z = τ.symm z := fun _ => rfl
  have hx : ∀ b : Ω, IsAlgebraic K b → algebraMap (RatFunc K) Ω RatFunc.X - b ≠ 0 := fun b hb e => by
    apply transcendental_lineCoordinate K Ω
    show IsAlgebraic K (algebraMap (RatFunc K) Ω RatFunc.X)
    rw [sub_eq_zero.1 e]; exact hb
  refine ⟨O.comap (τ.symm : Ω →+* Ω), τ a, ⟨isAlgebraic_aut_apply τ hA.1, fun c => ?_, ?_⟩, fun c hc => ?_,
    fun z hz => ?_, fun z => ?_⟩
  · show τ.symm (algebraMap K Ω c) ∈ O
    rw [aut_algebraMap_constant]; exact hA.2.1 c
  · have h2 := hA.2.2
    rw [ValuationSubring.mem_nonunits_iff, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ O (hx a hA.1)] at h2
    rw [ValuationSubring.mem_nonunits_iff, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ _ (hx _ (isAlgebraic_aut_apply τ hA.1)), ValuationSubring.mem_comap]
    have e : (τ.symm : Ω →+* Ω) (algebraMap (RatFunc K) Ω RatFunc.X - τ a)⁻¹ =
        (algebraMap (RatFunc K) Ω RatFunc.X - a)⁻¹ := by
      show τ.symm _ = _
      rw [map_inv₀, map_sub, AlgEquiv.commutes, AlgEquiv.symm_apply_apply]
    rw [e]; exact h2
  · apply hne c
    have := congrArg τ.symm hc
    rwa [AlgEquiv.symm_apply_apply, aut_algebraMap_constant] at this
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs, hI.1 _ (isAlgebraic_aut_apply τ.symm hz), AlgEquiv.apply_symm_apply]
  · show τ.symm z ∈ O ↔ τ.symm (τ (γ (τ⁻¹ z))) ∈ O
    rw [AlgEquiv.symm_apply_apply, hs]
    exact hI.2 _

end
end AbsoluteGrothendieck.GenusZeroProLGluing
