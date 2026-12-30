import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.ExponentialSumRing

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

open Classical in
def specializationFactors (a : Fin m → ℕ∞) : Fin (m + 1) → CC := Fin.cons 1 fun i => if a i = ⊤ then 0 else 1

theorem specialize_eq_twist (a : Fin m → ℕ∞) (f : PS m CC) : sp a f = tw (RingHom.id CC) (specializationFactors a) f := by
  ext I
  rw [coeff_seriesTwist, RingHom.id_apply, Fin.prod_univ_succ]
  simp only [specializationFactors, Fin.cons_zero, Fin.cons_succ, one_pow, one_mul]
  change sp a f I = _
  unfold sp
  split_ifs with H
  · rw [Finset.prod_eq_one, one_mul]
    intro i _
    by_cases hi : a i = ⊤
    · simp [hi, H i hi]
    · simp [hi]
  · push_neg at H
    obtain ⟨i, hi, hI⟩ := H
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hI]), zero_mul]

def specializeRingHom (a : Fin m → ℕ∞) : PS m CC →+* PS m CC := seriesTwistRingHom (RingHom.id CC) (specializationFactors a)

theorem specializeRingHom_apply (a : Fin m → ℕ∞) (f : PS m CC) : specializeRingHom a f = sp a f := (specialize_eq_twist a f).symm

theorem specialize_mul (a : Fin m → ℕ∞) (f g : PS m CC) : sp a (f * g) = sp a f * sp a g := by
  simp only [← specializeRingHom_apply, map_mul]

theorem specialize_add (a : Fin m → ℕ∞) (f g : PS m CC) : sp a (f + g) = sp a f + sp a g := by
  simp only [← specializeRingHom_apply, map_add]

theorem specialize_euler (a : Fin m → ℕ∞) (w : Fin (m + 1) → ℤ) (f : PS m CC) : sp a (WeightedEulerOperator w f) = WeightedEulerOperator w (sp a f) := by
  rw [specialize_eq_twist, specialize_eq_twist, twist_seriesEuler_comm]

theorem specializationFactors_fix (γ : CC →+* CC) (a : Fin m → ℕ∞) (i : Fin (m + 1)) : γ (specializationFactors a i) = specializationFactors a i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [specializationFactors]
  · simp only [specializationFactors, Fin.cons_succ]; split_ifs <;> simp

theorem specialize_twist (a : Fin m → ℕ∞) (γ : CC →+* CC) (u : Fin (m + 1) → CC) (f : PS m CC) :
    sp a (tw γ u f) = tw γ u (sp a f) := by
  rw [specialize_eq_twist, specialize_eq_twist]
  ext I
  simp only [coeff_seriesTwist, RingHom.id_apply, map_mul, map_prod, map_pow, specializationFactors_fix]
  ring

theorem specialize_eq_rescale (a : Fin m → ℕ∞) (g : PS m CC) : sp a g = MvPowerSeries.rescale (specializationFactors a) g := by
  rw [specialize_eq_twist]
  ext I
  rw [coeff_seriesTwist, MvPowerSeries.coeff_rescale, Finsupp.prod_fintype _ _ (fun i => pow_zero _), RingHom.id_apply]

theorem specializationFactors_mul_eq_zb [CharZero CC] (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (a : Fin m → ℕ∞) (e : Fin h → ℤ_[p]) :
    (fun i => specializationFactors a i * (RingHom.id CC) (β i e)) = fun i => zb a β i e := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [specializationFactors, zb]
  · simp only [specializationFactors, zb, Fin.cons_succ, RingHom.id_apply]; split_ifs <;> simp

theorem specialize_leafRestriction [CharZero CC] (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (a : Fin m → ℕ∞)
    (f : padicComplexPowerSeries p h) : sp a (onL io β f) = onL io (zb a β) f := by
  rw [specialize_eq_rescale, MvPowerSeries.rescale_eq_subst, onL, onL,
    MvPowerSeries.subst_comp_subst_apply (onL_hs β) (MvPowerSeries.HasSubst.smul_X _)]
  refine congrArg (fun Y => MvPowerSeries.subst Y _) (funext fun l => ?_)
  rw [← MvPowerSeries.rescale_eq_subst, ← specialize_eq_rescale, ← specializeRingHom_apply, map_sub, map_one, specializeRingHom, seriesTwistRingHom_apply,
    twist_expSeries, specializationFactors_mul_eq_zb]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
