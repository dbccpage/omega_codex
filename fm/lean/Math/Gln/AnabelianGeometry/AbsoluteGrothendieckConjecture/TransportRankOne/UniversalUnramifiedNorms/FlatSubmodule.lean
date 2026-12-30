import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.CoefficientDerivation

namespace AbsoluteGrothendieck.TransportRankOne.S0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sz_sub {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {d e R m : ℕ}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {T t u E La g a a' C}
    (hF : Flat p (d := d) (e := e) (R := R) (m := m) c T t u E La g a a' C)
    (β : (Fin (d + 1 + e) → ℤ_[p]) → CC) (θ : Fin (d + 1) → CC) (j : padicComplexPowerSeries p (d + 1 + e) →+* PowerSeries CC)
    (ht : ∀ l, j (t l) = PowerSeries.C (θ l) * PowerSeries.X) (hu : ∀ l, j (u l) = 0)
    (hE : ∀ f, j (senDerivation₂ p d e c t f) = PowerSeries.X * PowerSeries.derivative (R := CC) (j f))
    (hg : j (iA p g) ≠ 0) (hZ : ∀ f, Hol β (j (iA p f)))
    (hC : ∀ r r', Hol β ((∑ l, (PowerSeries.C (θ l) : PowerSeries CC) • (C l).map j) r r')) :
    Sub p β (T.map j) ((E.map (iA p)).map j) ((La.map (iA p)).map j) (j (iA p g))
      (∑ l, (PowerSeries.C (θ l) : PowerSeries CC) • (C l).map j) := by
  obtain ⟨-, -, h3, -, h5, h6, -⟩ := hF
  let J : padicIntMvPowerSeries p (d + 1 + e) →+* PowerSeries CC := j.comp (MvPowerSeries.map (rankOneBaseCp p).ι)
  refine ⟨hg, hZ g, fun _ _ => hZ _, fun _ _ => hZ _, hC, ?_, fun r' => ?_⟩
  · show La.map J * E.map J = J g • (1 : Matrix (Fin m) (Fin m) _)
    rw [← Matrix.map_mul, h3]
    ext i k : 2
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply]
    split_ifs <;> simp
  · funext r
    have h7 := congrArg j (congrFun (congrFun h5 r) r')
    have h8 : ∀ l, j (iA p g) * j (a l r r') = ∑ k, j (iA p (E r k)) * j (C l k r') := by
      intro l
      have := congrArg j (congrFun (congrFun (h6 l) r) r')
      simpa only [Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.mul_apply, map_sum, Matrix.map_apply] using this
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum, map_mul, hE,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ht, hu, zero_mul, Finset.sum_const_zero, add_zero] at h7
    simp only [ThetaConnection, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
      Matrix.sum_apply, Matrix.smul_apply]
    rw [h7, Finset.mul_sum]
    have : ∀ l, j (iA p g) * (PowerSeries.C (θ l) * PowerSeries.X * j (a l r r')) =
        ∑ k, PowerSeries.X * (j (iA p (E r k)) * (PowerSeries.C (θ l) * j (C l k r'))) := by
      intro l
      rw [mul_left_comm, h8, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [this, Finset.mul_sum]
    exact Finset.sum_comm

theorem sz_cm {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {d e R m : ℕ}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {T t u E La g a a' C}
    (hF : Flat p (d := d) (e := e) (R := R) (m := m) c T t u E La g a a' C)
    (θ : Fin (d + 1) → CC) (j : padicComplexPowerSeries p (d + 1 + e) →+* PowerSeries CC)
    (ht : ∀ l, j (t l) = PowerSeries.C (θ l) * PowerSeries.X)
    (hE : ∀ f, j (senDerivation₂ p d e c t f) = PowerSeries.X * PowerSeries.derivative (R := CC) (j f))
    (Dk : CC → CC) (k : Fin (d + 1))
    (hD : ∀ f, CoefficientwiseDerivation₂ Dk (j f) = PowerSeries.C (θ k) * PowerSeries.X * j (auxiliaryDerivationDatum p (c k) f))
    (hS : ∀ f : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e), CoefficientwiseDerivation₂ Dk (∑ l, PowerSeries.C (θ l) * j (f l)) =
      PowerSeries.C (θ k) * j (f k) + ∑ l, PowerSeries.C (θ l) * CoefficientwiseDerivation₂ Dk (j (f l)))
    (Γ Ck : Matrix (Fin m) (Fin m) (PowerSeries CC))
    (hΓ : Γ = ∑ l, (PowerSeries.C (θ l) : PowerSeries CC) • (C l).map j)
    (hCk : Ck = (PowerSeries.C (θ k) : PowerSeries CC) • (C k).map j) :
    j (iA p g) • Γ.map (CoefficientwiseDerivation₂ Dk) - CoefficientwiseDerivation₂ Dk (j (iA p g)) • Γ + (PowerSeries.X : PowerSeries CC) • (Ck * Γ - Γ * Ck) -
      (j (iA p g) • ((PowerSeries.X : PowerSeries CC) • Ck).map (PowerSeries.derivative (R := CC)) -
        (PowerSeries.derivative (R := CC) (j (iA p g)) * PowerSeries.X) • Ck) = 0 := by
  have hd : ∀ f, PowerSeries.derivative (R := CC) (j f) = ∑ l, PowerSeries.C (θ l) * j (auxiliaryDerivationDatum p (c l) f) := by
    intro f
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := CC))
    rw [← hE, sz_E_eq, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, ht]; ring
  have h := sz_comm (fun l => (PowerSeries.C (θ l) : PowerSeries CC)) PowerSeries.X (j (iA p g))
    (fun l => j (auxiliaryDerivationDatum p (c l) (iA p g))) (fun l => (C l).map j) (fun l l' => ((C l').map (auxiliaryDerivationDatum p (c l))).map j) k
    (fun l => by
      have := congrArg (fun M : Matrix (Fin m) (Fin m) _ => M.map j) (hF.2.2.2.2.2.2 l k)
      refine Matrix.ext fun r r' => ?_
      have h2 := congrFun (congrFun this r) r'
      simpa only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, map_add, map_sub, map_mul, map_sum, Matrix.zero_apply, map_zero] using h2)
  rw [← h, hD, hd, hΓ, hCk]
  congr 3
  · congr 1
    refine Matrix.ext fun r r' => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hS, hD,
      mul_assoc]
  · refine Matrix.ext fun r r' => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_C, hd, mul_zero, add_zero, mul_one]
    rw [add_comm, mul_assoc]

end
end AbsoluteGrothendieck.TransportRankOne.S0
