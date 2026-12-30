import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

private theorem normalizedFactor_eq_X_sub_C {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {q p : Polynomial k}
    (hp : p ∈ (UniqueFactorizationMonoid.normalizedFactors q).toFinset) :
    Polynomial.X - Polynomial.C (-p.coeff 0) = p := by
  have hp' := Multiset.mem_toFinset.mp hp
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp'
  have hmon : p.Monic := p1_monic_of_mem hp'
  have hdeg : p.natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  conv_rhs => rw [hmon.eq_X_add_C hdeg]
  rw [map_neg, sub_neg_eq_add]

theorem rg0_holds : RationalResidueSumZero := by
  unfold RationalResidueSumZero ForAllBaseFields
  intro k _ _ _ u
  set T := (UniqueFactorizationMonoid.normalizedFactors u.denom).toFinset with hT
  set S : Finset k := T.image (fun p => -p.coeff 0) with hS
  have hmem : ∀ x : k, rs u (some x) ≠ 0 → x ∈ S := by
    intro x hx
    have hd : (Polynomial.X - Polynomial.C x) ∣ u.denom := by
      by_contra h
      exact hx (res_eq_zero_of_not_dvd_thm (Polynomial.monic_X_sub_C x)
        (Polynomial.irreducible_X_sub_C x) u h)
    obtain ⟨q, hq, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      u.denom_ne_zero (Polynomial.irreducible_X_sub_C x) hd
    have heq : Polynomial.X - Polynomial.C x = q :=
      Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C x) (p1_monic_of_mem hq) hass
    rw [hS, Finset.mem_image]
    refine ⟨q, Multiset.mem_toFinset.mpr hq, ?_⟩
    rw [← heq]
    simp
  have hsupp : Function.support (rs u) ⊆ ↑(insert none (S.image some)) := by
    intro z hz
    cases z with
    | none => simp
    | some x =>
      have := hmem x hz
      simp [this]
  refine ⟨(Finset.finite_toSet _).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_insert (by simp),
    Finset.sum_image (by simp)]
  have hsum : ∑ x ∈ S, rs u (some x) = ∑ p ∈ T, res p u := by
    rw [hS, Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      show res (Polynomial.X - Polynomial.C (-p.coeff 0)) u = res p u
      rw [normalizedFactor_eq_X_sub_C hp]
    · intro p hp q hq hpq
      rw [← normalizedFactor_eq_X_sub_C hp, ← normalizedFactor_eq_X_sub_C hq]
      simp only at hpq
      rw [hpq]
  rw [hsum, add_comm]
  exact sum_res_add_resInfty_thm u

end ProPGrothendieck.NodalCurveReduction
