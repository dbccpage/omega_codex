import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.HomomorphismExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.FunctionSpace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.ConstantTermRepresentation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement


namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.CtxAtEveryPrime p} (M : CurveHodgeTateWeights.WeightOneQuotientModuleAtEveryPrime X)

def abelianizationCoordAtEveryPrime (v : X.F) (r : Fin M.R) : ℤ_[p] := constantCoeff (M.D v r)

theorem abelianizationCoord_mul_atEveryPrime {v y : X.F} (hv : v ∈ M.V) (hy : y ∈ M.V) (r : Fin M.R) :
    abelianizationCoordAtEveryPrime M (v * y) r = abelianizationCoordAtEveryPrime M v r + abelianizationCoordAtEveryPrime M y r := by
  show constantCoeff (M.D (v * y) r) = constantCoeff (M.D v r) + constantCoeff (M.D y r)
  rw [M.isFoxDerivationMatrix₄.1 v hv y hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, one_mul]

theorem abelianizationCoord_gen_atEveryPrime (r s : Fin M.R) : abelianizationCoordAtEveryPrime M (M.b r) s = (Pi.single r (1 : ℤ_[p]) : Fin M.R → ℤ_[p]) s := by
  show constantCoeff (M.D (M.b r) s) = _
  rw [M.isFoxDerivationMatrix₄.2.1 r]
  rcases eq_or_ne s r with rfl | h
  · simp
  · rw [Pi.single_eq_of_ne h]
    rw [Pi.single_eq_of_ne (by simpa [Fin.ext_iff] using h), map_zero]

theorem abelianizationCoord_lc_atEveryPrime (k : ℕ) (r : Fin M.R) :
    IsLocallyConstant fun y : M.V => PadicInt.toZModPow k (abelianizationCoordAtEveryPrime M y r) := by
  let q : padicIntMvPowerSeries p (M.d + 1 + 0) ⧸ padicSeriesMaximalIdeal p (M.d + 1 + 0) ^ k →+* ZMod (p ^ k) :=
    Ideal.Quotient.lift _ ((PadicInt.toZModPow k).comp constantCoeff) fun x hx => by
      show PadicInt.toZModPow k (constantCoeff x) = 0
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact pow_dvd_constantCoeff_of_mem_ideal_pow hx
  exact (M.isFoxDerivationMatrix₄.2.2.2.1 k r).comp q

theorem abelianizationCoord_cont_atEveryPrime (r : Fin M.R) : Continuous fun y : M.V => abelianizationCoordAtEveryPrime M y r :=
  CleanQuotientHodgeTate.cl_cont_of_lc p _ fun k => abelianizationCoord_lc_atEveryPrime M k r

theorem abelianizationCoord_ab_atEveryPrime (v : M.V) (r : Fin M.R) :
    (rankOneBaseCp p).ι (abelianizationCoordAtEveryPrime M v r) = (rankOneBaseCp p).ι (padicAbelianization M.free v r) := by
  have h := CleanQuotientHodgeTate.cl_expand p X.proP M.V_open M.free (fun v : M.V => (rankOneBaseCp p).ι (abelianizationCoordAtEveryPrime M v r))
    ⟨(rankOneBaseCp p).ι_cont.comp (abelianizationCoord_cont_atEveryPrime M r), fun u v => by
      show (rankOneBaseCp p).ι (abelianizationCoordAtEveryPrime M ((u : X.F) * v) r) = _
      rw [abelianizationCoord_mul_atEveryPrime M u.2 v.2, map_add]⟩ v
  rw [h]
  simp only [abelianizationCoord_gen_atEveryPrime, Pi.single_apply]
  simp

theorem abelianizationCoord_act_atEveryPrime (σ : X.H0) (hσ : (σ : padicInertiaSubgroup p) ∈ M.act.G) {y : X.F} (hy : y ∈ M.V) (r : Fin M.R) :
    abelianizationCoordAtEveryPrime M (X.ρ σ y) r = ∑ s, (M.U σ).map constantCoeff r s * abelianizationCoordAtEveryPrime M y s := by
  show constantCoeff (M.D (X.ρ σ y) r) = _
  rw [M.isFoxDerivationMatrix₄.2.2.2.2 σ hσ y hy]
  simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, constantCoeff_inertia_subst, Matrix.map_apply]
  rfl

def homOfCoordsAtEveryPrime (c : Fin M.R → ℂ_[p]) : M.V → ℂ_[p] := fun u => ∑ r, c r * (rankOneBaseCp p).ι (padicAbelianization M.free u r)

theorem homOfCoords_hom_atEveryPrime (c : Fin M.R → ℂ_[p]) : isContinuousHomToCp p M.V (homOfCoordsAtEveryPrime M c) := by
  refine ⟨continuous_finsetSum _ fun r _ => continuous_const.mul ((rankOneBaseCp p).ι_cont.comp
    ((continuous_apply r).comp (CleanQuotientHodgeTate.cl_ab_cont p M.free))), fun u v => ?_⟩
  simp only [homOfCoordsAtEveryPrime, padicAbelianization_mul, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem homOfCoords_eig_atEveryPrime (H' : Subgroup (padicInertiaSubgroup p)) (hH' : H' ≤ M.act.G) (k : ℤ) (c : Fin M.R → ℂ_[p])
    (hc : ∀ σ ∈ H', ∀ j, ∑ i, c i * repMatrixComplexPadic p (fun σ => (M.U σ).map constantCoeff) σ i j =
      cyclotomicCharPow p σ k * (σ • c j)) :
    isCyclotomicEigenHom p X.ρ M.V H' k (homOfCoordsAtEveryPrime M c) := by
  refine ⟨homOfCoords_hom_atEveryPrime M c, fun σ hσ u h => ?_⟩
  have e1 : ∀ r, (rankOneBaseCp p).ι (padicAbelianization M.free ⟨X.ρ σ u, h⟩ r) =
      ∑ s, (rankOneBaseCp p).ι ((M.U σ).map constantCoeff r s) * (rankOneBaseCp p).ι (padicAbelianization M.free u s) := by
    intro r
    rw [← abelianizationCoord_ab_atEveryPrime M ⟨X.ρ σ u, h⟩ r]
    show (rankOneBaseCp p).ι (abelianizationCoordAtEveryPrime M (X.ρ σ u) r) = _
    rw [abelianizationCoord_act_atEveryPrime M σ (hH' hσ) u.2 r, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, abelianizationCoord_ab_atEveryPrime]
  have L : homOfCoordsAtEveryPrime M c ⟨X.ρ σ u, h⟩ = ∑ s, (∑ i, c i * repMatrixComplexPadic p (fun σ => (M.U σ).map constantCoeff) σ i s) *
      (rankOneBaseCp p).ι (padicAbelianization M.free u s) := by
    simp only [homOfCoordsAtEveryPrime, e1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by simp only [repMatrixComplexPadic, padicIntToComplexPadic]; ring
  have Rr : (σ : padicInertiaSubgroup p) • homOfCoordsAtEveryPrime M c u = ∑ s, (σ : padicInertiaSubgroup p) • c s * (rankOneBaseCp p).ι (padicAbelianization M.free u s) := by
    have e : ∀ x : ℂ_[p], (σ : padicInertiaSubgroup p) • x = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ x :=
      fun x => rfl
    rw [homOfCoordsAtEveryPrime, e, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, ← e, ← e, HodgeTateAction.ht_fix]
  rw [L, Rr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [hc σ hσ s]; ring

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
