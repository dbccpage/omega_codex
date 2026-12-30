import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.EulerOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.TateTwistCocycle

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem coeff_X_mul_pderiv₄ {h : ℕ} (k : Fin h) (g : padicComplexPowerSeries p h) (I : Fin h →₀ ℕ) :
    coeff I (X k * pderiv (R := ℂ_[p]) k g) = (I k : ℂ_[p]) * coeff I g := by
  classical
  by_cases h0 : I k = 0
  · rw [X_def, coeff_monomial_mul, if_neg (by rw [Finsupp.single_le_iff]; omega), h0]; simp
  · obtain ⟨J, rfl⟩ : ∃ J, I = Finsupp.single k 1 + J := ⟨I - Finsupp.single k 1,
      (add_tsub_cancel_of_le (by rw [Finsupp.single_le_iff]; omega)).symm⟩
    rw [X_def, coeff_add_monomial_mul, coeff_pderiv, add_comm J]
    simp [mul_comm, add_comm]

theorem coeff_euler₂ (G : padicComplexPowerSeries p (d + 1 + e)) (I : Fin (d + 1 + e) →₀ ℕ) :
    coeff I (partialEulerOperator₂ G) = ((∑ j : Fin (d + 1), I (Fin.castAdd e j) : ℕ) : ℂ_[p]) * coeff I G := by
  simp only [partialEulerOperator₂, map_sum, coeff_X_mul_pderiv₄, Nat.cast_sum, Finset.sum_mul]

def coordinateGaloisTwistRingHom (σ : padicInertiaSubgroup p) : padicComplexPowerSeries p (d + 1 + e) →+* padicComplexPowerSeries p (d + 1 + e) :=
  (rescale (cyclotomicEigenvalue d e σ)).comp (map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ))

theorem sig_eq_s (σ : padicInertiaSubgroup p) (G : padicComplexPowerSeries p (d + 1 + e)) : coordinateGaloisTwist σ G = coordinateGaloisTwistRingHom σ G := rfl

theorem euler_sig_comm (σ : padicInertiaSubgroup p) (G : padicComplexPowerSeries p (d + 1 + e)) : partialEulerOperator₂ (coordinateGaloisTwist σ G) = coordinateGaloisTwist σ (partialEulerOperator₂ G) := by
  ext I
  simp only [coeff_euler₂, coordinateGaloisTwist, coeff_rescale, coeff_map, map_mul, map_natCast]
  ring

theorem euler_C_mul_rescale (q : ℂ_[p]) (G : padicComplexPowerSeries p (d + 1 + e)) :
    partialEulerOperator₂ (C q * rescale (fun _ => (p : ℂ_[p])) G) = C q * rescale (fun _ => (p : ℂ_[p])) (partialEulerOperator₂ G) := by
  ext I
  simp only [coeff_euler₂, coeff_rescale, coeff_C_mul]
  ring

theorem sig_C_inv_mul_rescale (σ : padicInertiaSubgroup p) (G : padicComplexPowerSeries p (d + 1 + e)) :
    coordinateGaloisTwist σ (C (p : ℂ_[p])⁻¹ * rescale (fun _ => (p : ℂ_[p])) G) =
      C (p : ℂ_[p])⁻¹ * rescale (fun _ => (p : ℂ_[p])) (coordinateGaloisTwist σ G) := by
  ext I
  rw [coordinateGaloisTwist, coeff_rescale, coeff_map, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_rescale, coordinateGaloisTwist, coeff_rescale,
    coeff_map]
  simp only [map_mul, map_inv₀, map_natCast, Finsupp.prod, map_prod, map_pow]
  ring

theorem euler_add₂ (G G' : padicComplexPowerSeries p (d + 1 + e)) : partialEulerOperator₂ (G + G') = partialEulerOperator₂ G + partialEulerOperator₂ G' := by
  ext I; simp only [coeff_euler₂, map_add, mul_add]

theorem euler_sub₂ (G G' : padicComplexPowerSeries p (d + 1 + e)) : partialEulerOperator₂ (G - G') = partialEulerOperator₂ G - partialEulerOperator₂ G' := by
  ext I; simp only [coeff_euler₂, map_sub, mul_sub]

theorem euler_sum₂ {N : ℕ} (G : Fin N → padicComplexPowerSeries p (d + 1 + e)) : partialEulerOperator₂ (∑ i, G i) = ∑ i, partialEulerOperator₂ (G i) := by
  ext I; simp only [coeff_euler₂, map_sum, Finset.mul_sum]

theorem Lx_eq_sum_of_up_eq_zero {x : Fin (d + 1 + e) → ℤ_[p]} (hu : ∀ l, up l (toV p x) = 0) :
    linearFormInCoordinates c up x = ∑ j, C (c j (toV p x)) * X (Fin.castAdd e j) := by
  rw [linearFormInCoordinates, Fin.sum_univ_add (a := d + 1) (b := e)]
  simp only [appendedLinearForms, Fin.append_left, Fin.append_right, hu, map_zero, zero_mul, Finset.sum_const_zero, add_zero]

theorem euler_comp_Lx {x : Fin (d + 1 + e) → ℤ_[p]} (hu : ∀ l, up l (toV p x) = 0)
    (g : MvPowerSeries (Fin 1) ℂ_[p]) :
    partialEulerOperator₂ (oneVarSubst g (linearFormInCoordinates c up x)) = oneVarSubst (X 0 * pderiv (R := ℂ_[p]) 0 g) (linearFormInCoordinates c up x) := by
  have hL : constantCoeff (linearFormInCoordinates c up x) = 0 := by simp [linearFormInCoordinates]
  have hs := hasSubst_of_constantCoeff_zero (a := fun _ : Fin 1 => linearFormInCoordinates c up x) fun _ => hL
  have h1 : partialEulerOperator₂ (linearFormInCoordinates c up x) = linearFormInCoordinates c up x := by
    rw [Lx_eq_sum_of_up_eq_zero hu, euler_sum₂]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialEulerOperator₂, Finset.sum_eq_single j (fun k _ hk => by
      rw [pderiv_C_mul_padicComplex, pderiv_X_of_ne (fun h => hk (Fin.castAdd_injective _ _ h).symm)]; simp) (by simp),
      pderiv_C_mul_padicComplex, pderiv_X_self]
    ring
  rw [oneVarSubst, oneVarSubst, subst_mul hs, subst_X hs]
  conv_rhs => enter [1]; rw [← h1]
  simp only [partialEulerOperator₂, pderiv_subst_chain_rule₃ (fun _ : Fin 1 => hL), Fin.sum_univ_one, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sig_comp_Lx {x : Fin (d + 1 + e) → ℤ_[p]} (hu : ∀ l, up l (toV p x) = 0) {σ : padicInertiaSubgroup p}
    (hc : ∀ j, σ • c j (toV p x) = c j (toV p x)) (g : MvPowerSeries (Fin 1) ℂ_[p]) :
    coordinateGaloisTwist σ (oneVarSubst g (linearFormInCoordinates c up x)) = oneVarSubst (oneVarGaloisTwist σ g) (linearFormInCoordinates c up x) := by
  have hL : constantCoeff (linearFormInCoordinates c up x) = 0 := by simp [linearFormInCoordinates]
  have hs := hasSubst_of_constantCoeff_zero (a := fun _ : Fin 1 => linearFormInCoordinates c up x) fun _ => hL
  have h1 : coordinateGaloisTwist σ (linearFormInCoordinates c up x) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * linearFormInCoordinates c up x := by
    rw [Lx_eq_sum_of_up_eq_zero hu, coordinateGaloisTwist, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_C, map_X, rescale_eq_subst, subst_mul (HasSubst.smul_X _), subst_C, subst_X (HasSubst.smul_X _),
      Pi.smul_apply', smul_eq_C_mul, cyclotomicEigenvalue, Fin.append_left]
    change C (σ • c j (toV p x)) * _ = _
    rw [hc]; ring
  rw [coordinateGaloisTwist, rescale_eq_subst] at h1
  rw [coordinateGaloisTwist, oneVarSubst, map_subst hs, rescale_eq_subst, subst_comp_subst_apply (hs.map _) (HasSubst.smul_X _), oneVarSubst,
    oneVarGaloisTwist, rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) hs]
  congr 1
  funext i
  rw [h1, Pi.smul_apply', subst_smul hs, subst_X hs, smul_eq_C_mul]
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
