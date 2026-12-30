import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.AlgebraStructures

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F}
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [IsGalois M Ω] {π : (Ω ≃ₐ[M] Ω) →* F}
  {s : G1 →* RingAut Ω} (hs : CurveSurfaceGroup.Sec p M s) (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1) (hπ : Function.Surjective π)

theorem exists_open_semidirectFixedFieldAction_apply_eq (hcont : Continuous π) (z : kernelFixedField π) : ∃ (N : Subgroup F) (U : Subgroup (padicAbsGaloisGroup p)),
    IsOpen (N : Set F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : F ⋊[ρ1] G1, e.left ∈ N →
      ((e.right : G1) : padicAbsGaloisGroup p) ∈ U → semidirectFixedFieldAction hs.2.1 hc hπ e z = z := by
  obtain ⟨U, hU, hU2⟩ := hs.2.2 (z : Ω)
  let E : IntermediateField M Ω := IntermediateField.adjoin M {(z : Ω)}
  haveI : FiniteDimensional M E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  refine ⟨E.fixingSubgroup.map π, U, ?_, hU, fun e he hu => ?_⟩
  · rw [Subgroup.coe_map]
    exact MonoidHom.isOpenMap_of_sigmaCompact π hπ hcont _ (IntermediateField.fixingSubgroup_isOpen E)
  · obtain ⟨h, hh, hhe⟩ := Subgroup.mem_map.1 he
    apply Subtype.ext
    rw [semidirectFixedFieldAction_val, hU2 _ hu, apply_eq_of_mem_kernelFixedField_of_map_eq π (γ' := h) (by rw [kernelQuotientLift_pi, hhe]) z.2]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (IntermediateField.mem_adjoin_simple_self M _)

theorem geometric_fixed_mem_span_finset [FiniteDimensional (RatFunc (Qb p)) M] : ∃ B : Finset (kernelFixedField π), ∀ z : kernelFixedField π,
    (∀ e : F ⋊[ρ1] G1, e.right = 1 → semidirectFixedFieldAction hs.2.1 hc hπ e z = z) →
      z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (kernelFixedField π)) := by
  classical
  let b := Module.finBasis (RatFunc (Qb p)) M
  refine ⟨Finset.univ.image fun i => algebraMap M (kernelFixedField π) (b i), fun z hz => ?_⟩
  have h1 : (z : Ω) ∈ (⊥ : IntermediateField M Ω) := by
    rw [InfiniteGalois.mem_bot_iff_fixed]
    intro γ
    have := congrArg Subtype.val (hz (SemidirectProduct.inl (π γ)) (SemidirectProduct.right_inl _))
    rw [semidirectFixedFieldAction_val, SemidirectProduct.left_inl, SemidirectProduct.right_inl, semilinear_action_one_apply] at this
    rw [← apply_eq_of_mem_kernelFixedField_of_map_eq π (kernelQuotientLift_pi hπ (π γ)) z.2]
    exact this
  obtain ⟨m, hm⟩ := IntermediateField.mem_bot.1 h1
  have hz' : z = algebraMap M (kernelFixedField π) m := Subtype.ext hm.symm
  rw [hz', ← b.sum_repr m, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : algebraMap M (kernelFixedField π) (b.repr m i • b i) = b.repr m i • algebraMap M (kernelFixedField π) (b i) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
