import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial IntermediateField

theorem splitting_field_primitive_element : HilbertianFields.SplittingFieldPrimitiveElement := by
  intro F _ H hH
  classical
  let S : Set (AlgebraicClosure F) := ⋃ h ∈ H, h.rootSet (AlgebraicClosure F)
  have fS : S.Finite := Set.Finite.biUnion H.finite_toSet fun h _ => h.rootSet_finite _
  have sS : ∀ y ∈ S, IsSeparable F y := by
    intro y hy
    obtain ⟨h, hh, hy⟩ := Set.mem_iUnion₂.1 hy
    exact (hH h hh).of_dvd (minpoly.dvd F y (aeval_eq_zero_of_mem_rootSet hy))
  have : Finite S := fS.to_subtype
  have : FiniteDimensional F (adjoin F S) := finiteDimensional_adjoin fun y hy => (sS y hy).isIntegral
  have : Algebra.IsSeparable F (adjoin F S) := (isSeparable_adjoin_iff_isSeparable F _).2 sS
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F (adjoin F S)
  have e : F⟮(θ : AlgebraicClosure F)⟯ = adjoin F S := by
    have := congrArg IntermediateField.lift hθ
    rwa [lift_adjoin_simple, lift_top] at this
  refine ⟨θ, isSeparable_of_mem_isSeparable F _ θ.2, fun d Ω _ _ d0 irr h hh x hx => ?_⟩
  generalize hη : algebraMap F (AlgebraicClosure F) d * (θ : AlgebraicClosure F) = η at irr
  have iη : IsIntegral F η := Algebra.IsIntegral.isIntegral η
  have le : adjoin F S ≤ F⟮η⟯ := by
    rw [← e, adjoin_simple_le_iff]
    have : (θ : AlgebraicClosure F) = algebraMap F _ d⁻¹ * η := by
      rw [← hη, ← mul_assoc, ← map_mul, inv_mul_cancel₀ d0, map_one, one_mul]
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self F η)
  let φ : AlgebraicClosure F →ₐ[F] AlgebraicClosure Ω := IsAlgClosed.lift
  have im : φ '' h.rootSet (AlgebraicClosure F) = h.rootSet (AlgebraicClosure Ω) := (IsAlgClosed.splits _).image_rootSet φ
  have hx' : algebraMap Ω (AlgebraicClosure Ω) x ∈ h.rootSet (AlgebraicClosure Ω) :=
    mem_rootSet.2 ⟨(hH h hh).ne_zero, by rw [aeval_algebraMap_apply, hx, map_zero]⟩
  rw [← im] at hx'
  obtain ⟨y, hy, ey⟩ := hx'
  have m1 : y ∈ F⟮η⟯.toSubalgebra := le (subset_adjoin F S (Set.mem_iUnion₂.2 ⟨h, hh, hy⟩))
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic iη.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at m1
  obtain ⟨q₀, hq₀⟩ := m1
  obtain ⟨q, hq, dq⟩ : ∃ q : F[X], aeval η q = y ∧ q.degree < (minpoly F η).degree :=
    ⟨q₀ %ₘ minpoly F η, (minpoly.aeval_modByMonic_minpoly q₀ η).trans hq₀, degree_modByMonic_lt _ (minpoly.monic iη)⟩
  have mp : (minpoly F η).map (algebraMap F Ω) = minpoly Ω (φ η) :=
    minpoly.eq_of_irreducible_of_monic irr (by rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
      ((minpoly.monic iη).map _)
  have z : q.map (algebraMap F Ω) - C x = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (minpoly.dvd Ω (φ η) ?_) ?_
    · rw [map_sub, aeval_map_algebraMap, aeval_algHom_apply, hq, ey, aeval_C, sub_self]
    · rw [← mp, degree_map]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ (degree_C_le.trans_lt (minpoly.degree_pos iη)))
      rwa [degree_map]
  have := congrArg (fun r => Polynomial.coeff r 0) (sub_eq_zero.1 z)
  simp only [coeff_map, coeff_C_zero] at this
  exact mem_bot.2 ⟨_, this⟩

end HilbertianFields.HilbertianProofs
