import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.PolydiscAction

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology MvPowerSeries
noncomputable section

theorem curvature_gauge_change {A : Type} [CommRing A] {m : ℕ} (g h gj gk hj hk gjk : A)
    (c cj ck cjk Cj Ck Pj Pk Qkj Qjk Dkj Djk : Matrix (Fin m) (Fin m) A)
    (Aj : g • (c * Pj) = h • (Cj * c + g • cj - gj • c)) (Ak : g • (c * Pk) = h • (Ck * c + g • ck - gk • c))
    (Bkj : gk • (c * Pj) + g • (c * Qkj + ck * Pj) = hk • (Cj * c + g • cj - gj • c) +
      h • (Cj * ck + Dkj * c + (g • cjk + gk • cj) - (gj • ck + gjk • c)))
    (Bjk : gj • (c * Pk) + g • (c * Qjk + cj * Pk) = hj • (Ck * c + g • ck - gk • c) +
      h • (Ck * cj + Djk * c + (g • cjk + gj • ck) - (gk • cj + gjk • c))) :
    (g * g) • (c * (h • Qkj - hk • Pj - (h • Qjk - hj • Pk) + (Pk * Pj - Pj * Pk))) =
      (h * h) • ((g • Dkj - gk • Cj - (g • Djk - gj • Ck) + (Ck * Cj - Cj * Ck)) * c) := by
  have a1 := congrArg (· * Pj) Ak
  have a2 := congrArg (· * Pk) Aj
  have a3 := congrArg (Ck * ·) Aj
  have a4 := congrArg (Cj * ·) Ak
  simp only [mul_add, mul_sub, add_mul, sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] at *
  linear_combination (norm := module) (g * h) • Bkj - (g * hk + 2 * h * gk) • Aj + g • a1 + h • a3 -
    ((g * h) • Bjk - (g * hj + 2 * h * gj) • Ak + g • a2 + h • a4)

variable {p : ℕ} [Fact p.Prime] {h l m n : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p])

theorem dth_map_sum {ι : Type} (t : Finset ι) (f : ι → padicComplexPowerSeries p h) :
    auxiliaryDerivationDatum p φ (∑ i ∈ t, f i) = ∑ i ∈ t, auxiliaryDerivationDatum p φ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using dth_C_eq_zero φ 0
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dth_map_add, ih]

theorem dth_map_sub (f g : padicComplexPowerSeries p h) : auxiliaryDerivationDatum p φ (f - g) = auxiliaryDerivationDatum p φ f - auxiliaryDerivationDatum p φ g := by
  rw [eq_sub_iff_add_eq, ← dth_map_add, sub_add_cancel]

theorem matrix_map_dth_mul (A : Matrix (Fin l) (Fin m) (padicComplexPowerSeries p h)) (B : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p h)) :
    (A * B).map (auxiliaryDerivationDatum p φ) = A * B.map (auxiliaryDerivationDatum p φ) + A.map (auxiliaryDerivationDatum p φ) * B := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, dth_map_sum, dth_mul_leibniz, Finset.sum_add_distrib,
    mul_comm (B _ _)]

theorem matrix_map_dth_smul (a : padicComplexPowerSeries p h) (B : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p h)) :
    (a • B).map (auxiliaryDerivationDatum p φ) = a • B.map (auxiliaryDerivationDatum p φ) + auxiliaryDerivationDatum p φ a • B := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, dth_mul_leibniz, mul_comm (B _ _)]

theorem matrix_map_dth_add (A B : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p h)) :
    (A + B).map (auxiliaryDerivationDatum p φ) = A.map (auxiliaryDerivationDatum p φ) + B.map (auxiliaryDerivationDatum p φ) :=
  Matrix.ext fun _ _ => dth_map_add φ _ _

theorem matrix_map_dth_sub (A B : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p h)) :
    (A - B).map (auxiliaryDerivationDatum p φ) = A.map (auxiliaryDerivationDatum p φ) - B.map (auxiliaryDerivationDatum p φ) :=
  Matrix.ext fun _ _ => dth_map_sub φ _ _

theorem matrix_map_dth_comm (ψ : padicRationalSpace p h →+ ℂ_[p]) (A : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p h)) :
    (A.map (auxiliaryDerivationDatum p φ)).map (auxiliaryDerivationDatum p ψ) = (A.map (auxiliaryDerivationDatum p ψ)).map (auxiliaryDerivationDatum p φ) :=
  Matrix.ext fun _ _ => dth_dth_comm ψ φ _

def scaledCurvatureMatrix (φ ψ : padicRationalSpace p h →+ ℂ_[p]) (g : padicComplexPowerSeries p h) (Cj Ck : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p h)) :
    Matrix (Fin m) (Fin m) (padicComplexPowerSeries p h) :=
  g • Cj.map (auxiliaryDerivationDatum p ψ) - auxiliaryDerivationDatum p ψ g • Cj - (g • Ck.map (auxiliaryDerivationDatum p φ) - auxiliaryDerivationDatum p φ g • Ck) + (Ck * Cj - Cj * Ck)

theorem scaledCurvatureMatrix_gauge (ψ : padicRationalSpace p h →+ ℂ_[p]) (s : padicComplexPowerSeries p h →+* padicComplexPowerSeries p h) (χ : ℂ_[p])
    (hφ : ∀ f, auxiliaryDerivationDatum p φ (s f) = C χ * s (auxiliaryDerivationDatum p φ f)) (hψ : ∀ f, auxiliaryDerivationDatum p ψ (s f) = C χ * s (auxiliaryDerivationDatum p ψ f))
    (g : padicComplexPowerSeries p h) (c Cj Ck : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p h))
    (Aj : g • (c * ((C χ : padicComplexPowerSeries p h) • Cj.map s)) = s g • (Cj * c + g • c.map (auxiliaryDerivationDatum p φ) - auxiliaryDerivationDatum p φ g • c))
    (Ak : g • (c * ((C χ : padicComplexPowerSeries p h) • Ck.map s)) = s g • (Ck * c + g • c.map (auxiliaryDerivationDatum p ψ) - auxiliaryDerivationDatum p ψ g • c)) :
    (g * g) • (c * ((C χ * C χ : padicComplexPowerSeries p h) • (scaledCurvatureMatrix φ ψ g Cj Ck).map s)) =
      (s g * s g) • (scaledCurvatureMatrix φ ψ g Cj Ck * c) := by
  have Bkj := congrArg (fun M : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p h) => M.map (auxiliaryDerivationDatum p ψ)) Aj
  have Bjk := congrArg (fun M : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p h) => M.map (auxiliaryDerivationDatum p φ)) Ak
  simp only [matrix_map_dth_smul _ g, matrix_map_dth_smul _ (s g), matrix_map_dth_smul _ (auxiliaryDerivationDatum p φ g), matrix_map_dth_smul _ (auxiliaryDerivationDatum p ψ g), matrix_map_dth_mul,
    matrix_map_dth_add, matrix_map_dth_sub] at Bkj Bjk
  rw [matrix_map_dth_comm ψ φ c, dth_dth_comm φ ψ g] at Bjk
  have := curvature_gauge_change g (s g) _ _ _ _ _ c _ _ _ Cj Ck _ _ _ _ _ _ Aj Ak
    (by rw [add_comm, Bkj, add_comm]) (by rw [add_comm, Bjk, add_comm])
  rw [scaledCurvatureMatrix, ← this]
  congr 2
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul,
    map_add, map_sub, map_mul, map_sum, dth_mul_leibniz, dth_C_eq_zero, hφ, hψ, mul_add, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

end
end AbsoluteGrothendieck.TransportRankOne.Fl
