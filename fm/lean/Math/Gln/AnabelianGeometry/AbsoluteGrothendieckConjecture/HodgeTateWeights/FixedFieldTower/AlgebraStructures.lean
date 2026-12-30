import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.SemidirectAction

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F}
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] {π : (Ω ≃ₐ[M] Ω) →* F}

instance algebraRatFuncKernelFixedField : Algebra (RatFunc (Qb p)) (kernelFixedField π) :=
  ((algebraMap M (kernelFixedField π)).comp (algebraMap (RatFunc (Qb p)) M)).toAlgebra

instance algebraConstantsKernelFixedField : Algebra (Qb p) (kernelFixedField π) := ((algebraMap M (kernelFixedField π)).comp (algebraMap (Qb p) M)).toAlgebra

instance isScalarTowerKernelFixedField : IsScalarTower (Qb p) (RatFunc (Qb p)) (kernelFixedField π) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap M (kernelFixedField π) (algebraMap (Qb p) M c) =
      algebraMap M (kernelFixedField π) (algebraMap (RatFunc (Qb p)) M (algebraMap (Qb p) (RatFunc (Qb p)) c))
    rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M c]

theorem coe_algebraMap_ratFunc_kernelFixedField (r : RatFunc (Qb p)) :
    ((algebraMap (RatFunc (Qb p)) (kernelFixedField π) r : kernelFixedField π) : Ω) = algebraMap M Ω (algebraMap (RatFunc (Qb p)) M r) :=
  rfl

theorem coe_algebraMap_const_kernelFixedField (c : Qb p) :
    ((algebraMap (Qb p) (kernelFixedField π) c : kernelFixedField π) : Ω) = algebraMap M Ω (algebraMap (Qb p) M c) := rfl

theorem coe_algebraMap_base_kernelFixedField (m : M) : ((algebraMap M (kernelFixedField π) m : kernelFixedField π) : Ω) = algebraMap M Ω m := rfl

variable {s : G1 →* RingAut Ω} (hs : CurveSurfaceGroup.Sec p M s) (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1) (hπ : Function.Surjective π)

theorem semidirectFixedFieldAction_algebraMap_const (e : F ⋊[ρ1] G1) (c : Qb p) : semidirectFixedFieldAction hs.2.1 hc hπ e (algebraMap (Qb p) (kernelFixedField π) c) =
    algebraMap (Qb p) (kernelFixedField π) (((e.right : G1) : padicAbsGaloisGroup p) c) := by
  apply Subtype.ext
  rw [semidirectFixedFieldAction_val, coe_algebraMap_const_kernelFixedField, coe_algebraMap_const_kernelFixedField, hs.1, AlgEquiv.commutes]

theorem semidirectFixedFieldAction_algebraMap_ratFunc (e : F ⋊[ρ1] G1) (he : e.right = 1) (r : RatFunc (Qb p)) :
    semidirectFixedFieldAction hs.2.1 hc hπ e (algebraMap (RatFunc (Qb p)) (kernelFixedField π) r) = algebraMap (RatFunc (Qb p)) (kernelFixedField π) r := by
  apply Subtype.ext
  rw [semidirectFixedFieldAction_val, coe_algebraMap_ratFunc_kernelFixedField, he, semilinear_action_one_apply, AlgEquiv.commutes]

theorem isClosed_ker_algEquivHom_of_continuous [TopologicalSpace F] [T1Space F] (hcont : Continuous π) : IsClosed (π.ker : Set (Ω ≃ₐ[M] Ω)) := by
  have := (isClosed_singleton (x := (1 : F))).preimage hcont
  convert this using 1
  ext x
  simp [MonoidHom.mem_ker]

theorem map_eq_one_of_fixes_kernelFixedField [TopologicalSpace F] [T1Space F] [IsGalois M Ω] (hcont : Continuous π) {γ : Ω ≃ₐ[M] Ω}
    (h : ∀ z ∈ kernelFixedField π, γ z = z) : π γ = 1 := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨π.ker, isClosed_ker_algEquivHom_of_continuous hcont⟩ : ClosedSubgroup (Ω ≃ₐ[M] Ω))
  have h1 : γ ∈ (kernelFixedField π).fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 h
  rw [e] at h1
  exact h1

theorem semidirectFixedFieldAction_injective [TopologicalSpace F] [T1Space F] [IsGalois M Ω] (hcont : Continuous π) :
    Function.Injective (semidirectFixedFieldAction hs.2.1 hc hπ) := by
  rw [injective_iff_map_eq_one]
  intro e he
  have h1 : ∀ z : kernelFixedField π, kernelQuotientLift hπ e.left (s e.right z) = z := fun z => by
    have := congrArg (fun f : RingAut (kernelFixedField π) => ((f z : kernelFixedField π) : Ω)) he
    rw [semidirectFixedFieldAction_val] at this
    exact this
  have hr : e.right = 1 := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro c
    have := h1 (algebraMap (Qb p) (kernelFixedField π) c)
    rw [coe_algebraMap_const_kernelFixedField, hs.1, AlgEquiv.commutes] at this
    exact (algebraMap (Qb p) M).injective ((algebraMap M Ω).injective this)
  have hl : e.left = 1 := by
    have := map_eq_one_of_fixes_kernelFixedField hcont (γ := kernelQuotientLift hπ e.left) fun z hz => by
      have := h1 ⟨z, hz⟩
      rwa [hr, semilinear_action_one_apply] at this
    rwa [kernelQuotientLift_pi] at this
  exact SemidirectProduct.ext (by rw [hl]; rfl) (by rw [hr]; rfl)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
