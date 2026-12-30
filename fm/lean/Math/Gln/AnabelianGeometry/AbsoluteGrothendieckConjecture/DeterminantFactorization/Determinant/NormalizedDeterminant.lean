import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.PrincipalUnitLogarithms
namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top MvPowerSeries
  Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

def normalizedDet {d : ℕ} (w : ℤ) (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d)) (σ : padicInertiaSubgroup p) :
    padicIntMvPowerSeries p d :=
  C (((inertiaCyclotomicChar p σ ^ (-w) : ℤ_[p]ˣ) : ℤ_[p])) * (U σ).det

section
variable {d : ℕ} (w : ℤ) {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d)}

theorem det_eq_C_cyclotomicChar_pow_mul_normalizedDet (σ : padicInertiaSubgroup p) :
    (U σ).det = C ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * normalizedDet w U σ := by
  rw [normalizedDet, ← mul_assoc, ← map_mul, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, map_one, one_mul]

theorem normalizedDet_one (hM : isSemilinearModuleData p H a U) : normalizedDet w U 1 = 1 := by
  simp [normalizedDet, semilinearModuleData_seriesMatrix_one hM]

theorem normalizedDeterminant_cocycle (hPU : GroupRingSubstitutionRules p) (hM : isSemilinearModuleData p H a U) :
    ∀ σ ∈ H, ∀ τ ∈ H, normalizedDet w U (σ * τ) = normalizedDet w U σ * push p (a σ) (normalizedDet w U τ) := by
  intro σ hσ τ hτ
  obtain ⟨R, hR⟩ := (hPU.2 d d (a σ)).1
  have hm : (U τ).map (galoisSubst p a σ) = R.toRingHom.mapMatrix (U τ) := by
    ext i j
    simp only [Matrix.map_apply, RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hR]
    rfl
  have hdτ : ((U τ).map (galoisSubst p a σ)).det = push p (a σ) (U τ).det := by
    rw [hm, ← RingHom.map_det, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hR]
  have hC : ∀ r : ℤ_[p], push p (a σ) (C r) = C r := fun r => by
    rw [← mul_one (C r), ← smul_eq_C_mul, AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_smul_of_rules hPU, AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_apply_one_of_rules hPU]
  simp only [normalizedDet]
  rw [hM.2.2.2.1 σ hσ τ hτ, Matrix.det_mul, hdτ, AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_mul_of_rules hPU, hC]
  simp only [map_mul, mul_zpow, Units.val_mul]
  ring

theorem normalizedDet_cont (hPC : SubstitutionJointContinuity p) (hM : isSemilinearModuleData p H a U) : Cont p H (normalizedDet w U) := by
  intro I
  have hχ : Continuous fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) := by
    have hu : Continuous fun σ : padicInertiaSubgroup p => inertiaCyclotomicChar p σ := by
      refine Units.continuous_iff.mpr ⟨inertiaCyclotomicChar_cont, ?_⟩
      refine ((inertiaCyclotomicChar_cont (p := p)).comp continuous_inv).congr fun σ => ?_
      simp [map_inv]
    exact Units.continuous_val.comp (hu.zpow (-w))
  have hC : ∀ J, ContinuousOn
      (fun σ => coeff J (C ((inertiaCyclotomicChar p σ ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) : padicIntMvPowerSeries p d)) H := by
    intro J
    simp only [coeff_C]
    split_ifs
    · exact hχ.continuousOn
    · exact continuousOn_const
  exact continuousOn_coeff_mul_inertia hPC H hC (CC_det hPC H U fun i j J => semilinearModuleData_continuousOn_coeff hPC hM i j J) I

theorem c_ev (hEV : GroupRingEvaluationRules p) (ξ : Fin d → ℂ_[p]) (n : ℕ) (hξ : ∀ i, ξ i ^ p ^ n = 1)
    (σ : padicInertiaSubgroup p) :
    ev p ξ (normalizedDet w U σ) = padicIntToComplexPadic p ((inertiaCyclotomicChar p σ ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) *
      (Matrix.of fun i j => ev p ξ (U σ i j)).det := by
  obtain ⟨E, hE1, hE2, -⟩ := ((hEV d).2.2 n ξ hξ).1
  rw [normalizedDet, ← hE1, map_mul, hE2, RingHom.map_det]
  congr 2
  ext i j
  simp [hE1]
end

end
end AbsoluteGrothendieck.DeterminantFactorization.De
