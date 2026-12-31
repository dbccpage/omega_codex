import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.TateInvariants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants


namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem tate_coeff_eq_zero_of_fixed_by_open_subgroup_atEveryPrime (hp3 : 2 ≤ p) {V : Subgroup (padicInertiaSubgroup p)} (hV : IsOpen (V : Set (padicInertiaSubgroup p)))
    (G : padicComplexPowerSeries p (d + 1 + e)) (hG : ∀ σ ∈ V, coordinateGaloisTwist σ G = G) (I : Fin (d + 1 + e) →₀ ℕ)
    (hI : ∃ j : Fin (d + 1), I (Fin.castAdd e j) ≠ 0) : coeff I G = 0 := by
  obtain ⟨j, hj⟩ := hI
  refine GaussFieldAbelConverse.Ch.eq_zero_of_tateTwist_invariant_atEveryPrime hp3 V hV (m := ((∑ j : Fin (d + 1), I (Fin.castAdd e j) : ℕ) : ℤ))
    (Nat.cast_ne_zero.2 fun h => hj (Finset.sum_eq_zero_iff.1 h j (Finset.mem_univ _))) _ fun σ hσ => ?_
  conv_rhs => rw [← hG σ hσ, coordinateGaloisTwist, coeff_rescale, coeff_map]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_add (a := d + 1) (b := e), zpow_natCast,
    Units.val_pow_eq_pow_val, map_pow]
  simp only [cyclotomicEigenvalue, Fin.append_left, Fin.append_right, one_pow, Finset.prod_const_one, mul_one,
    Finset.prod_pow_eq_pow_sum, GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
  rfl

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
