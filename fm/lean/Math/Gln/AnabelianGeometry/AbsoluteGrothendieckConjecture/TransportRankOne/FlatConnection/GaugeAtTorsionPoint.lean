import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.WeightZeroVectors

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} (hS : TorsionTranslationRingHom p) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
attribute [local irreducible] evZ

theorem exists_smul_mulVec_sub_eq_mulVec {K : Type} [Field K] {dg g χ : K} {Y a E : Matrix (Fin R) (Fin m) K} {cc dc : Matrix (Fin m) (Fin m) K}
    (h0 : g ≠ 0) (h7 : dg • (E * (g⁻¹ • cc)) + (g * χ) • Y = a * cc + E * dc) (y : Fin m → K) :
    ∃ b, χ • Y.mulVec y - a.mulVec ((g⁻¹ • cc).mulVec y) = E.mulVec b := by
  refine ⟨(g⁻¹ • (dc - dg • g⁻¹ • cc)).mulVec y, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec]
  congr 1
  apply smul_right_injective _ h0
  simp only [Matrix.mul_smul, Matrix.mul_sub, smul_sub, smul_inv_smul₀ h0, mul_smul] at h7 ⊢
  linear_combination (norm := module) h7

include hS hζ

theorem exists_gauge_mulVec_evZ {dg g : padicComplexPowerSeries p h} {χ : ℂ_[p]} {X Y a E : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p h)}
    {cc dc : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p h)} (hdg : dg ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h)
    (hX : ∀ i j, X i j ∈ polydiscFunctionSubring p h) (hY : ∀ i j, Y i j ∈ polydiscFunctionSubring p h) (ha : ∀ i j, a i j ∈ polydiscFunctionSubring p h)
    (hE : ∀ i j, E i j ∈ polydiscFunctionSubring p h) (hc : ∀ i j, cc i j ∈ polydiscFunctionSubring p h) (hd : ∀ i j, dc i j ∈ polydiscFunctionSubring p h)
    (h1 : dg • X + (g * C χ) • Y = a * cc + E * dc)
    (h6 : X.map (evZ p ζ) = E.map (evZ p ζ) * ((evZ p ζ g)⁻¹ • cc.map (evZ p ζ))) (h0 : evZ p ζ g ≠ 0)
    (y : Fin m → ℂ_[p]) : ∃ b, χ • (Y.map (evZ p ζ)).mulVec y -
      (a.map (evZ p ζ)).mulVec (((evZ p ζ g)⁻¹ • cc.map (evZ p ζ)).mulVec y) = (E.map (evZ p ζ)).mulVec b := by
  have hgc := mul_mem hg (C_mem_polydiscFunctionSubring (h := h) χ)
  have h7 : (dg • X + (g * C χ) • Y).map (evZ p ζ) = (a * cc + E * dc).map (evZ p ζ) := by rw [h1]
  have m1 : ∀ i k, (dg • X) i k ∈ polydiscFunctionSubring p h := fun i k => mul_mem hdg (hX i k)
  have m2 : ∀ i k, ((g * C χ) • Y) i k ∈ polydiscFunctionSubring p h := fun i k => mul_mem hgc (hY i k)
  rw [ev_addM hS hζ m1 m2, ev_smulM hS hζ hdg hX, ev_smulM hS hζ hgc hY,
    ev_addM hS hζ (matrix_mul_apply_mem ha hc) (matrix_mul_apply_mem hE hd), matrix_map_evZ_mul hS hζ ha hc, matrix_map_evZ_mul hS hζ hE hd, h6,
    evZ_mul hS hζ hg (C_mem_polydiscFunctionSubring χ), evZ_C₂ hS hζ χ] at h7
  exact exists_smul_mulVec_sub_eq_mulVec h0 h7 y

theorem evZ_smul_sub_mul_eq_zero {g : padicComplexPowerSeries p h} {a E : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p h)}
    {La : Matrix (Fin m) (Fin R) (padicComplexPowerSeries p h)} (hg : g ∈ polydiscFunctionSubring p h) (ha : ∀ i j, a i j ∈ polydiscFunctionSubring p h)
    (hE : ∀ i j, E i j ∈ polydiscFunctionSubring p h) (hL : ∀ i j, La i j ∈ polydiscFunctionSubring p h)
    (h1 : La.map (evZ p ζ) * E.map (evZ p ζ) = evZ p ζ g • (1 : Matrix (Fin m) (Fin m) ℂ_[p])) (r : Fin R)
    (r' : Fin m) (b : Fin m → ℂ_[p])
    (hb : (a.map (evZ p ζ)).mulVec (Pi.single r' 1) = (E.map (evZ p ζ)).mulVec b) :
    evZ p ζ ((g • a - E * (La * a)) r r') = 0 := by
  have h8 : (E.map (evZ p ζ)).mulVec ((La.map (evZ p ζ)).mulVec ((a.map (evZ p ζ)).mulVec (Pi.single r' 1))) =
      evZ p ζ g • (a.map (evZ p ζ)).mulVec (Pi.single r' 1) := by
    rw [hb, Matrix.mulVec_mulVec b, h1, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← matrix_map_evZ_mul hS hζ hL ha,
    ← matrix_map_evZ_mul hS hζ hE (matrix_mul_apply_mem hL ha), ← Matrix.smul_mulVec, ← ev_smulM hS hζ hg ha,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h8
  rw [Matrix.sub_apply, evZ_sub hS hζ (show (g • a) r r' ∈ polydiscFunctionSubring p h from mul_mem hg (ha r r'))
    (matrix_mul_apply_mem hE (matrix_mul_apply_mem hL ha) r r'), sub_eq_zero]
  exact (congrFun h8 r).symm

theorem curvature_evZ_gauge_rule (σ : padicInertiaSubgroup p) (s : padicComplexPowerSeries p h → padicComplexPowerSeries p h) (hs : ∀ f ∈ polydiscFunctionSubring p h, s f ∈ polydiscFunctionSubring p h)
    (h3 : ∀ f ∈ polydiscFunctionSubring p h, evZ p ζ (s f) = σ • evZ p ζ f) {g : padicComplexPowerSeries p h} {χ : ℂ_[p]}
    {cc Ω : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p h)} (hg : g ∈ polydiscFunctionSubring p h) (hc : ∀ i j, cc i j ∈ polydiscFunctionSubring p h)
    (hΩ : ∀ i j, Ω i j ∈ polydiscFunctionSubring p h) (h0 : evZ p ζ g ≠ 0)
    (h1 : (g * g) • (cc * ((C χ * C χ : padicComplexPowerSeries p h) • Ω.map s)) = (s g * s g) • (Ω * cc)) :
    χ ^ 2 • (((evZ p ζ g)⁻¹ • cc.map (evZ p ζ)) *
      (((evZ p ζ g)⁻¹ * (evZ p ζ g)⁻¹) • Ω.map (evZ p ζ)).map fun a => σ • a) =
      (((evZ p ζ g)⁻¹ * (evZ p ζ g)⁻¹) • Ω.map (evZ p ζ)) * ((evZ p ζ g)⁻¹ • cc.map (evZ p ζ)) := by
  have h8 : ((g * g) • (cc * ((C χ * C χ : padicComplexPowerSeries p h) • Ω.map s))).map (evZ p ζ) =
      ((s g * s g) • (Ω * cc)).map (evZ p ζ) := by rw [h1]
  have hx := C_mem_polydiscFunctionSubring (h := h) χ
  have hsΩ : ∀ i k, Ω.map s i k ∈ polydiscFunctionSubring p h := fun i k => hs _ (hΩ i k)
  have hsg := hs _ hg
  have hxΩ : ∀ i k, ((C χ * C χ : padicComplexPowerSeries p h) • Ω.map s) i k ∈ polydiscFunctionSubring p h :=
    fun i k => mul_mem (mul_mem hx hx) (hsΩ i k)
  have e1 : (Ω.map s).map (evZ p ζ) = (Ω.map (evZ p ζ)).map fun a => σ • a := Matrix.ext fun i k => h3 _ (hΩ i k)
  rw [ev_smulM hS hζ (mul_mem hg hg) (matrix_mul_apply_mem hc hxΩ), ev_smulM hS hζ (mul_mem hsg hsg) (matrix_mul_apply_mem hΩ hc),
    matrix_map_evZ_mul hS hζ hc hxΩ, matrix_map_evZ_mul hS hζ hΩ hc, ev_smulM hS hζ (mul_mem hx hx) hsΩ, e1,
    evZ_mul hS hζ hx hx, evZ_C₂ hS hζ, evZ_mul hS hζ hsg hsg, evZ_mul hS hζ hg hg, h3 _ hg] at h8
  generalize evZ p ζ g = y at h8 h0
  have hi : σ • y⁻¹ = (σ • y)⁻¹ := map_inv₀ (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) y
  have hy : σ • y ≠ 0 := (map_ne_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).2 h0
  have e2 : ((y⁻¹ * y⁻¹) • Ω.map (evZ p ζ)).map (fun a => σ • a) =
      ((σ • y)⁻¹ * (σ • y)⁻¹) • (Ω.map (evZ p ζ)).map fun a => σ • a := by
    refine Matrix.ext fun i k => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, inertia_smul_mul₅, hi]
  rw [e2]
  generalize σ • y = y' at h8 hy
  apply smul_right_injective _ (mul_ne_zero (mul_ne_zero hy hy) (mul_ne_zero h0 (mul_ne_zero h0 h0)))
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h8 ⊢
  convert h8 using 2 <;> field_simp

end
end AbsoluteGrothendieck.TransportRankOne.Fl
