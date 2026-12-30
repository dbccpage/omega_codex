import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.GeneralTorsionPointValues

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m q : ℕ} (hS : TorsionTranslationRingHom p) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
  {g sg : padicComplexPowerSeries p h} (h0 : evZ p ζ g ≠ 0) {E Y b : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p h)}
  {W : Matrix (Fin R) (Fin q) (padicComplexPowerSeries p h)} {La : Matrix (Fin m) (Fin R) (padicComplexPowerSeries p h)}
  {La' : Matrix (Fin q) (Fin R) (padicComplexPowerSeries p h)} {Q : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
  {cc : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p h)}
attribute [local irreducible] evZ
include hS hζ h0

theorem evZ_mul_entry_eq_zero (hE : ∀ i j, E i j ∈ polydiscFunctionSubring p h) (hW : ∀ i j, W i j ∈ polydiscFunctionSubring p h) (hQ : ∀ i j, Q i j ∈ polydiscFunctionSubring p h)
    (hb : ∀ i j, b i j ∈ polydiscFunctionSubring p h) (h1 : Q * E = 0) (h2 : Q * W = 0)
    (h3 : ∀ y, ∃ z z', ((evZ p ζ g)⁻¹ • b.map (evZ p ζ)).mulVec y =
      (E.map (evZ p ζ)).mulVec z + (W.map (evZ p ζ)).mulVec z') (r : Fin R) (r' : Fin m) :
    evZ p ζ ((Q * b) r r') = 0 := by
  have hz : ∀ {n : ℕ}, (0 : Matrix (Fin R) (Fin n) (padicComplexPowerSeries p h)).map (evZ p ζ) = 0 :=
    Matrix.ext fun _ _ => evZ_zero hS hζ
  obtain ⟨z, z', h4⟩ := h3 (Pi.single r' 1)
  have h5 := congrArg (Q.map (evZ p ζ)).mulVec h4
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← matrix_map_evZ_mul hS hζ hQ hE,
    ← matrix_map_evZ_mul hS hζ hQ hW, h1, h2, hz, hz, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, Matrix.mul_smul,
    ← matrix_map_evZ_mul hS hζ hQ hb, Matrix.mulVec_single_one] at h5
  exact (mul_eq_zero.1 (congrFun h5 r)).resolve_left (inv_ne_zero h0)

theorem torsionPoint_twisted_eq_mulVec_add_mulVec (σ : padicInertiaSubgroup p) {χ : ℂ_[p]} (hg : g ∈ polydiscFunctionSubring p h) (hsg : sg ∈ polydiscFunctionSubring p h)
    (hv : evZ p ζ sg = σ • evZ p ζ g) (hE : ∀ i j, E i j ∈ polydiscFunctionSubring p h) (hW : ∀ i j, W i j ∈ polydiscFunctionSubring p h)
    (hLa : ∀ i j, La i j ∈ polydiscFunctionSubring p h) (hLa' : ∀ i j, La' i j ∈ polydiscFunctionSubring p h) (hQ : ∀ i j, Q i j ∈ polydiscFunctionSubring p h)
    (hY : ∀ i j, Y i j ∈ polydiscFunctionSubring p h) (hb : ∀ i j, b i j ∈ polydiscFunctionSubring p h) (hc : ∀ i j, cc i j ∈ polydiscFunctionSubring p h)
    (h1 : g • (1 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) = Q + E * La + W * La')
    (h2 : g • (C χ : padicComplexPowerSeries p h) • (Q * Y) = sg • (b * cc)) (y : Fin m → ℂ_[p]) :
    ∃ z z', χ • (Y.map (evZ p ζ)).mulVec (fun j => σ • ((evZ p ζ g)⁻¹ • y) j) -
      ((evZ p ζ g)⁻¹ • b.map (evZ p ζ)).mulVec (((evZ p ζ g)⁻¹ • cc.map (evZ p ζ)).mulVec fun j => σ • y j) =
      (E.map (evZ p ζ)).mulVec z + (W.map (evZ p ζ)).mulVec z' := by
  have h3 : (g • (1 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h))).map (evZ p ζ) = (Q + E * La + W * La').map (evZ p ζ) := by rw [h1]
  rw [map_evZ_smul_one₂ hS hζ, ev_addM hS hζ (M := Q + E * La) (fun i j => add_mem (hQ i j) (matrix_mul_apply_mem hE hLa i j))
    (matrix_mul_apply_mem hW hLa'), ev_addM hS hζ hQ (matrix_mul_apply_mem hE hLa), matrix_map_evZ_mul hS hζ hE hLa, matrix_map_evZ_mul hS hζ hW hLa'] at h3
  have h4 : (g • (C χ : padicComplexPowerSeries p h) • (Q * Y)).map (evZ p ζ) = (sg • (b * cc)).map (evZ p ζ) := by rw [h2]
  rw [ev_smulM hS hζ hg (M := (C χ : padicComplexPowerSeries p h) • (Q * Y)) (fun i j => mul_mem (C_mem_polydiscFunctionSubring χ) (matrix_mul_apply_mem hQ hY i j)),
    ev_smulM hS hζ (C_mem_polydiscFunctionSubring χ) (matrix_mul_apply_mem hQ hY), evZ_C₂ hS hζ, matrix_map_evZ_mul hS hζ hQ hY,
    ev_smulM hS hζ hsg (matrix_mul_apply_mem hb hc), matrix_map_evZ_mul hS hζ hb hc, hv] at h4
  have hi : σ • (evZ p ζ g)⁻¹ = (σ • evZ p ζ g)⁻¹ := map_inv₀ (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _
  have hy : σ • evZ p ζ g ≠ 0 := (map_ne_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).2 h0
  have e : (fun j => σ • ((evZ p ζ g)⁻¹ • y) j) = (σ • evZ p ζ g)⁻¹ • fun j => σ • y j := funext fun j => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, inertia_smul_mul₅, hi]
  rw [e]
  exact exists_chi_smul_sub_eq_mulVec_add_mulVec h0 hy h3 h4 _

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
