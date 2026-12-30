import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionLogarithm

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {d e : ℕ}

theorem beta_single (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC)
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (i : Fin (d + 1 + e)) :
    beta p io t c (Pi.single i 1) = ∑ j, t j * io (c j (Pi.single i 1)) := by
  unfold beta
  rw [toV_single_one₂]

theorem beta_eq_sum_mul_beta_single (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC)
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (hc : ∀ j, Continuous (c j))
    (a : Fin (d + 1 + e) → ℤ_[p]) :
    beta p io t c a = ∑ i, io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (a i)) * beta p io t c (Pi.single i 1) := by
  simp_rw [beta_single]
  unfold beta
  simp_rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c _) (hc _) (toV p a), map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (a i) = algebraMap ℚ_[p] ℂ_[p] (toV p a i) := rfl
  rw [this]
  ring

theorem senJet_key {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) (k : Fin (d + 1 + e)) :
    ∑ i, io (linearFormMatrixInv c up k i) * beta p io t c (Pi.single i 1) =
      ∑ j, t j * io ((1 : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]) k (Fin.castAdd e j)) := by
  rw [← linearFormMatrixInv_mul_linearFormMatrix hHT]
  simp_rw [beta_single, Matrix.mul_apply, linearFormMatrix_left, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem onS_Y {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) (k : Fin (d + 1 + e)) :
    onS io (beta p io t c) (invMatrixLogCoordinate c up k) =
      PowerSeries.C (∑ j, t j * io ((1 : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]) k (Fin.castAdd e j))) *
        PowerSeries.X := by
  rw [← senJet_key hHT io t k, invMatrixLogCoordinate, ← restrictionToSigmaHom_apply, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, restrictionToSigmaHom_apply, restrictionToSigmaHom_apply, onS_C, onS_log, map_mul]
  ring

theorem onS_th {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    {th0 : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up th0 u) (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) (j : Fin (d + 1)) :
    onS io (beta p io t c) (th0 j) = PowerSeries.C (t j) * PowerSeries.X := by
  rw [th_eq_logCoordinate_castAdd₂ hHT hL, onS_Y hHT]
  congr 2
  rw [Finset.sum_eq_single j]
  · rw [Matrix.one_apply_eq, map_one, mul_one]
  · intro b _ hb
    rw [Matrix.one_apply_ne (fun hh => hb (Fin.castAdd_injective _ _ hh).symm), map_zero, mul_zero]
  · simp

theorem onS_u {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    {th0 : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up th0 u) (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) (l : Fin e) :
    onS io (beta p io t c) (u l) = 0 := by
  rw [u_eq_logCoordinate_natAdd₂ hHT hL, onS_Y hHT]
  have : ∀ j : Fin (d + 1), (1 : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p])
      (Fin.natAdd (d + 1) l) (Fin.castAdd e j) = 0 := fun j =>
    Matrix.one_apply_ne (fun hh => by
      have := congrArg Fin.val hh
      simp at this
      omega)
  simp [this]

theorem onS_E {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    {th0 : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up th0 u) (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) (f : padicComplexPowerSeries p (d + 1 + e)) :
    onS io (beta p io t c) (senDerivation₂ p d e c th0 f) =
      PowerSeries.X * PowerSeries.derivative (R := CC) (onS io (beta p io t c) f) := by
  rw [onS_deriv, senDerivation₂, ← restrictionToSigmaHom_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_add, map_one, map_sum, restrictionToSigmaHom_apply, onS_X, onS_C]
  simp only [onS_th hHT hL io t, beta_single]
  have hs : ∑ x, PowerSeries.C (io (c x (Pi.single i 1))) * (PowerSeries.C (t x) * PowerSeries.X) =
      PowerSeries.X * PowerSeries.C (∑ j, t j * io (c j (Pi.single i 1))) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  rw [hs]
  ring

theorem restrictionToSigmaRingHom_of_jets : RestrictionToSigmaRingHom p := by
  intro d e c up CC _ _ io t
  refine ⟨⟨restrictionToSigmaHom io (beta p io t c), fun f => restrictionToSigmaHom_apply _ _ f, fun a => by rw [restrictionToSigmaHom_apply, onS_C]⟩,
    fun f => onS_invA io _ f, fun hc a => beta_eq_sum_mul_beta_single io t c hc a, fun act th0 u hHT hL =>
      ⟨fun j => onS_th hHT hL io t j, fun l => onS_u hHT hL io t l, fun f => onS_E hHT hL io t f⟩⟩

end
end AbsoluteGrothendieck.W71.Sn
