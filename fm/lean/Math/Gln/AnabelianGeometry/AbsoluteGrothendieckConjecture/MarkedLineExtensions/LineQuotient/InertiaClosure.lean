import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Topology
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

def InertiaElementsOutside {n : ℕ} (y : Fin n → K) : Set (Ω ≃ₐ[RatFunc K] Ω) :=
  {γ | ∃ (O : ValuationSubring Ω) (a : Ω), IsPlaceOverPoint K O a ∧ (∀ c : Fin n, a ≠ algebraMap K Ω (y c)) ∧ Ine K O γ}

def N0 {n : ℕ} (y : Fin n → K) : Subgroup (Ω ≃ₐ[RatFunc K] Ω) :=
  (Subgroup.normalClosure (InertiaElementsOutside (Ω := Ω) y)).topologicalClosure

instance {n : ℕ} (y : Fin n → K) : (N0 (Ω := Ω) y).Normal := Subgroup.is_normal_topologicalClosure _

theorem cl_K (τ : Ω ≃ₐ[RatFunc K] Ω) (c : K) : τ (algebraMap K Ω c) = algebraMap K Ω c := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) Ω, τ.commutes]

theorem cl_alg (τ : Ω ≃ₐ[RatFunc K] Ω) {z : Ω} (hz : IsAlgebraic K z) : IsAlgebraic K (τ z) :=
  hz.algHom ((τ.restrictScalars K).toAlgHom)

theorem X_sub_ne_zero_of_isAlgebraic₂ {a : Ω} (ha : IsAlgebraic K a) : algebraMap (RatFunc K) Ω RatFunc.X - a ≠ 0 := by
  intro h
  apply transcendental_lineCoordinate K Ω
  show IsAlgebraic K (algebraMap (RatFunc K) Ω RatFunc.X)
  rw [sub_eq_zero.1 h]; exact ha

theorem conj_mem_outsideInertia {n : ℕ} {y : Fin n → K} {γ : Ω ≃ₐ[RatFunc K] Ω} (h : γ ∈ InertiaElementsOutside y) (τ : Ω ≃ₐ[RatFunc K] Ω) :
    τ * γ * τ⁻¹ ∈ InertiaElementsOutside y := by
  obtain ⟨O, a, hA, hne, hI⟩ := h
  have hs : ∀ z, τ⁻¹ z = τ.symm z := fun _ => rfl
  refine ⟨O.comap (τ.symm : Ω →+* Ω), τ a, ⟨cl_alg τ hA.1, fun c => ?_, ?_⟩, fun c hc => ?_, fun z hz => ?_, fun z => ?_⟩
  · show τ.symm (algebraMap K Ω c) ∈ O
    rw [cl_K]; exact hA.2.1 c
  · have h2 := hA.2.2
    have h0 := X_sub_ne_zero_of_isAlgebraic₂ (K := K) hA.1
    have h0' := X_sub_ne_zero_of_isAlgebraic₂ (K := K) (cl_alg τ hA.1)
    rw [ValuationSubring.mem_nonunits_iff, valuation_lt_one_iff_inv_not_mem₃ O h0] at h2
    rw [ValuationSubring.mem_nonunits_iff, valuation_lt_one_iff_inv_not_mem₃ _ h0', ValuationSubring.mem_comap]
    have e : (τ.symm : Ω →+* Ω) (algebraMap (RatFunc K) Ω RatFunc.X - τ a)⁻¹ =
        (algebraMap (RatFunc K) Ω RatFunc.X - a)⁻¹ := by
      show τ.symm _ = _
      rw [map_inv₀, map_sub, AlgEquiv.commutes, AlgEquiv.symm_apply_apply]
    rw [e]; exact h2
  · apply hne c
    have := congrArg τ.symm hc
    rwa [AlgEquiv.symm_apply_apply, cl_K] at this
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs, hI.1 _ (cl_alg τ.symm hz), AlgEquiv.apply_symm_apply]
  · show τ.symm z ∈ O ↔ τ.symm (τ (γ (τ⁻¹ z))) ∈ O
    rw [AlgEquiv.symm_apply_apply, hs]
    exact hI.2 _

theorem normalClosure_outsideInertia_le {n : ℕ} {y : Fin n → K} (H : Subgroup (Ω ≃ₐ[RatFunc K] Ω)) (hS : InertiaElementsOutside y ⊆ (H : Set (Ω ≃ₐ[RatFunc K] Ω))) :
    Subgroup.normalClosure (InertiaElementsOutside (Ω := Ω) y) ≤ H := by
  refine Subgroup.closure_le _ |>.2 fun g hg => ?_
  obtain ⟨b, hb, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hg
  obtain ⟨c, rfl⟩ := isConj_iff.1 hc
  exact hS (conj_mem_outsideInertia hb c)

theorem cl_le {n : ℕ} {y : Fin n → K} (H : Subgroup (Ω ≃ₐ[RatFunc K] Ω)) (hH : IsClosed (H : Set (Ω ≃ₐ[RatFunc K] Ω)))
    (hS : InertiaElementsOutside y ⊆ (H : Set (Ω ≃ₐ[RatFunc K] Ω))) : N0 (Ω := Ω) y ≤ H :=
  Subgroup.topologicalClosure_minimal _ (normalClosure_outsideInertia_le H hS) hH

theorem outsideInertia_subset_closure {n : ℕ} {y : Fin n → K} : InertiaElementsOutside y ⊆ (N0 (Ω := Ω) y : Set (Ω ≃ₐ[RatFunc K] Ω)) := fun _ h =>
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure h)

theorem cl_closed {n : ℕ} (y : Fin n → K) : IsClosed (N0 (Ω := Ω) y : Set (Ω ≃ₐ[RatFunc K] Ω)) :=
  Subgroup.isClosed_topologicalClosure _

theorem cl_geo {n : ℕ} (y : Fin n → K) : N0 (Ω := Ω) y ≤ Geo K Ω :=
  cl_le _ ge_geo_closed fun _ ⟨_, _, _, _, h⟩ => h.1

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
