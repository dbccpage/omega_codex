import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.Main

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC CC1 : Type} [NontriviallyNormedField CC] [CharZero CC] [NontriviallyNormedField CC1] [CharZero CC1]
  (γ : CC →+* CC1) (c : CC1)

def mapRescaleRingHom : PowerSeries CC →+* PowerSeries CC1 := (PowerSeries.rescale c).comp (PowerSeries.map γ)

theorem coeff_rescaleMap (f : PowerSeries CC) (n : ℕ) :
    PowerSeries.coeff n (mapRescaleRingHom γ c f) = c ^ n * γ (PowerSeries.coeff n f) := by
  simp only [mapRescaleRingHom, RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map]

theorem rescaleMap_es (y : CC) : mapRescaleRingHom γ c (es y) = es (c * γ y) := by
  ext n
  simp only [coeff_rescaleMap, es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_mul, map_pow, mul_pow]
  rw [mul_assoc]
  congr 2
  simp

theorem rescaleMap_C (a : CC) : mapRescaleRingHom γ c (PowerSeries.C a) = PowerSeries.C (γ a) := by
  ext n
  rw [coeff_rescaleMap, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [map_zero, mul_zero]

theorem rescaleMap_X : mapRescaleRingHom γ c PowerSeries.X = PowerSeries.C c * PowerSeries.X := by
  ext n
  rw [coeff_rescaleMap, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X]
  split_ifs with h
  · rw [h, pow_one, map_one]
  · rw [map_zero, mul_zero, mul_zero]

theorem rescaleMap_X_mul_derivative (f : PowerSeries CC) : mapRescaleRingHom γ c (PowerSeries.X * PowerSeries.derivative (R := CC) f) =
    PowerSeries.X * PowerSeries.derivative (R := CC1) (mapRescaleRingHom γ c f) := by
  ext n
  rw [coeff_rescaleMap]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, coeff_rescaleMap, map_mul, map_add, map_natCast, map_one, mul_assoc]

theorem rescaleMap_rescaleMap_of_rightInverse (γ' : CC1 →+* CC) (c' : CC) (h1 : ∀ a, γ (γ' a) = a) (h2 : c * γ c' = 1) (f : PowerSeries CC1) :
    mapRescaleRingHom γ c (mapRescaleRingHom γ' c' f) = f := by
  ext n
  rw [coeff_rescaleMap, coeff_rescaleMap, map_mul, map_pow, h1, ← mul_assoc, ← mul_pow, h2, one_pow, one_mul]

theorem rescaleMap_injective (hc : c ≠ 0) : Function.Injective (mapRescaleRingHom γ c) := by
  intro f g h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  rw [coeff_rescaleMap, coeff_rescaleMap] at this
  exact γ.injective (mul_left_cancel₀ (pow_ne_zero n hc) this)

theorem hol_rescaleMap {h h1 : ℕ} (β : (Fin h → ℤ_[p]) → CC) (β1 : (Fin h1 → ℤ_[p]) → CC1)
    (q : (Fin h → ℤ_[p]) ≃ (Fin h1 → ℤ_[p])) (hγ : ∀ a, ‖γ a‖ = ‖a‖) (hc : ‖c‖ = 1)
    (hβ : ∀ a, β1 (q a) = c * γ (β a)) {f : PowerSeries CC} (hf : Hol β f) : Hol β1 (mapRescaleRingHom γ c f) := by
  intro r hr
  obtain ⟨T, g, e, hg⟩ := hf r hr
  refine ⟨T.map q.toEmbedding, fun b => mapRescaleRingHom γ c (g (q.symm b)), ?_, fun b hb => ?_⟩
  · rw [Finset.sum_map, e, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, map_mul, rescaleMap_es, hβ]
  · have := hg _ (Finset.mem_map_equiv.mp hb)
    unfold Conv at this ⊢
    simpa only [coeff_rescaleMap, norm_mul, norm_pow, hc, one_pow, one_mul, hγ] using this

theorem Th_map_rescaleMap {R : ℕ} (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (w : Fin R → PowerSeries CC) (i : Fin R) :
    ThetaConnection (T.map (mapRescaleRingHom γ c)) (fun r => mapRescaleRingHom γ c (w r)) i = mapRescaleRingHom γ c (ThetaConnection T w i) := by
  simp only [ThetaConnection, map_add, rescaleMap_X_mul_derivative, Matrix.mulVec, dotProduct, map_sum, map_mul (mapRescaleRingHom γ c) (T i _),
    Matrix.map_apply]

theorem rescaleMap_subst {h : ℕ} (Y : Fin h → PowerSeries CC) (hY : MvPowerSeries.HasSubst Y)
    (g : MvPowerSeries (Fin h) CC) : mapRescaleRingHom γ c (MvPowerSeries.subst Y g) =
      MvPowerSeries.subst (fun i => mapRescaleRingHom γ c (Y i)) (MvPowerSeries.map γ g) := by
  have e : ∀ f : PowerSeries CC, mapRescaleRingHom γ c f =
      MvPowerSeries.subst ((fun _ : Unit => c) • MvPowerSeries.X) (MvPowerSeries.map γ f) := fun f => by
    rw [← MvPowerSeries.rescale_eq_subst, ← PowerSeries.rescale_eq]; rfl
  simp only [e]
  rw [MvPowerSeries.map_subst hY,
    MvPowerSeries.subst_comp_subst_apply (hY.map γ) (MvPowerSeries.HasSubst.smul_X _)]
end
