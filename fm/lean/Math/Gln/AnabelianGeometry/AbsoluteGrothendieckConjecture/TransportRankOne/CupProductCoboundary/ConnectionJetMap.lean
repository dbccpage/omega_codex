import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.JetVanishing

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}

def thetaLinearMap₂ (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) :
    (Fin R → PowerSeries CC) →ₗ[CC] (Fin R → PowerSeries CC) where
  toFun := ThetaConnection T
  map_add' v w := by
    funext r
    simp only [ThetaConnection, Pi.add_apply, map_add, Matrix.mulVec_add]
    ring
  map_smul' c w := by
    funext r
    have e : c • w = (C c : PowerSeries CC) • w := by
      funext i; simp [smul_eq_C_mul]
    have hd : ∀ f : PowerSeries CC, derivative (R := CC) (C c * f) = C c * derivative (R := CC) f := fun f => by
      rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
    show X * derivative (R := CC) ((c • w) r) + T.mulVec (c • w) r = c • (X * derivative (R := CC) (w r) + T.mulVec w r)
    rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, hd]
    ring

def coeffShiftLinearMap : (Fin R → PowerSeries CC) →ₗ[CC] (Fin R → PowerSeries CC) where
  toFun w r := mk fun n => coeff (n + 1) (w r)
  map_add' v w := by funext r; ext n; simp
  map_smul' c w := by funext r; ext n; simp

def dividedConnection (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) :
    (Fin R → PowerSeries CC) →ₗ[CC] (Fin R → PowerSeries CC) :=
  coeffShiftLinearMap ∘ₗ (thetaLinearMap₂ T - LinearMap.id)

theorem coeff_dividedConnection (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (w : Fin R → PowerSeries CC) (r : Fin R)
    (n : ℕ) : coeff n (dividedConnection T w r) = coeff (n + 1) (ThetaConnection T w r - w r) := by
  simp [dividedConnection, coeffShiftLinearMap, thetaLinearMap₂]

theorem dividedConnection_eq_smul_of_Th_eq (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) {y : CC} {w : Fin R → PowerSeries CC}
    (hw : ∀ r, ThetaConnection T w r = (1 + C y * X) * w r) : dividedConnection T w = y • w := by
  funext r
  ext n
  rw [coeff_dividedConnection, hw r, map_sub, coeff_succ_one_add_C_mul_X_mul]
  simp

def oneJetMap (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) :
    (Fin R → PowerSeries CC) →ₗ[CC] (Fin R ⊕ Fin R → CC) where
  toFun w := Sum.elim (fun r => coeff 0 (w r)) fun r => coeff 1 (w r) - coeff 0 (dividedConnection T w r)
  map_add' v w := by
    funext i
    rcases i with r | r <;> simp [map_add] <;> ring
  map_smul' c w := by
    funext i
    rcases i with r | r <;> simp [map_smul] <;> ring

theorem oneJetMap_inl (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (w : Fin R → PowerSeries CC) (r : Fin R) :
    oneJetMap T w (Sum.inl r) = coeff 0 (w r) := rfl

theorem oneJetMap_inr (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (w : Fin R → PowerSeries CC) (r : Fin R) :
    oneJetMap T w (Sum.inr r) = coeff 1 (w r) - coeff 0 (dividedConnection T w r) := rfl

theorem eigensection_eq_zero_of_oneJetMap_eq_zero (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) {x : CC}
    (hT : T.map constantCoeff * T.map constantCoeff = T.map constantCoeff)
    {w : Fin R → PowerSeries CC} (hw : ∀ r, ThetaConnection T w r = (1 + C x * X) * w r) (h : oneJetMap T w = 0) : w = 0 := by
  have hl : ∀ r, coeff 0 (w r) = 0 := fun r => by
    have := congrFun h (Sum.inl r)
    rwa [oneJetMap_inl] at this
  refine eigensection_eq_zero_of_coeff_zero_one T hT w hw hl fun r => ?_
  have h1 := congrFun h (Sum.inr r)
  rw [oneJetMap_inr, dividedConnection_eq_smul_of_Th_eq T hw] at h1
  have h0 : constantCoeff (w r) = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hl r
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, coeff_C, Pi.zero_apply] at h1
  simpa [h0] using h1

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
