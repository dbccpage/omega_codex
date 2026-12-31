import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.HeckeEigenvalues
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.HeckeOrbits
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeCosetValues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem val_out {u : Pl k} {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {j : ℕ} (hj : j ≤ m)
    {h : GL (Fin m) (u.adicCompletion k) ⧸ KO u m}
    (hh : h ∈ MulAction.orbit (KO u m) ((blockScalarDiagonal j ϖ : GL (Fin m) _) : _ ⧸ KO u m)) :
    Valued.v (GeneralLinearGroup.det h.out).val = WithZero.exp (-(j : ℤ)) := by
  obtain ⟨κ₁, e⟩ := hh
  have e1 : ((κ₁.val * blockScalarDiagonal j ϖ : GL (Fin m) (u.adicCompletion k)) : _ ⧸ KO u m) = (h.out : _ ⧸ KO u m) := by
    rw [QuotientGroup.out_eq']; exact e
  have h2 := QuotientGroup.eq.1 e1
  set κ₂ := (κ₁.val * blockScalarDiagonal j ϖ)⁻¹ * h.out with hκ₂
  have e2 : h.out = κ₁.val * blockScalarDiagonal j ϖ * κ₂ := by rw [hκ₂, mul_inv_cancel_left]
  rw [e2, map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
    GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_of_mem_integralGL _ κ₁.2, GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_of_mem_integralGL _ h2,
    GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_dia_uniformizer hj hϖ]
  simp

theorem key (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) {u : Pl k} (Ξ : G k m → ℂ) {χ : (Ad k)ˣ →* ℂ} {e : ℂ} (s : ℂ)
    (hχ : IsUnramifiedWithValueAt χ u e) (g : G k m) (y : GL (Fin m) (u.adicCompletion k)) (j : ℤ)
    (hy : Valued.v (GeneralLinearGroup.det y).val = WithZero.exp (-j)) :
    tw Ξ χ (g * finitePlaceEmbedding u y) * exp ((s - 1 / 2) * lnd (g * finitePlaceEmbedding u y)) =
      (halfShiftedNormPower u e s ^ j * (χ (GeneralLinearGroup.det g) * exp ((s - 1 / 2) * lnd g))) * Ξ (g * finitePlaceEmbedding u y) := by
  have h1 : χ (GeneralLinearGroup.det (finitePlaceEmbedding u y : G k m)) = e ^ j := by
    rw [GeneralLinearForms.Proofs₂.PairIntegralUnequalRank.det_jFin]; exact hχ _ j hy
  have h2 : lnd (finitePlaceEmbedding u y : G k m) = -j * Real.log (q u) := by
    rw [GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_localEmbed hc hl, ← GeneralLinearGroup.val_det_apply, (((hb k).nrm u _).2.1 j).1 hy, Real.log_zpow]
    push_cast; ring
  have h3 : exp ((s - 1 / 2) * ((-j * Real.log (q u) : ℝ) : ℂ)) = exp (-(s - 1 / 2) * Real.log (q u)) ^ j := by
    rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  unfold GammaMultiplicativity.tw halfShiftedNormPower
  rw [map_mul, map_mul, h1, GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_mul₄ hl, h2, mul_zpow, ← h3]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → SymmetricFunctions.St_cos → NumberFieldPlaces.St_q1 → TwistedSphericalHeckeEigenvalues := by
  intro hb hc hl _ hq k _ _ u m ϖ Ξ b χ e s h hϖ hS hχ
  refine ⟨fun x hx g => ?_, fun j hj => ?_⟩
  · beta_reduce
    rw [map_mul, ← mul_assoc, key hb hc hl Ξ s hχ (h * finitePlaceEmbedding u g) x 0 (GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_of_mem_integralGL x hx), hS.2.1 x hx]
    unfold GammaMultiplicativity.tw; simp; ring
  · funext g
    have hq0 : ((√(q u) : ℝ) : ℂ) ^ (j * (m - j)) ≠ 0 := by
      apply pow_ne_zero
      have := (hq k).1 u
      exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
    have hH := hS.2.2 ϖ hϖ j hj (h * finitePlaceEmbedding u g)
    unfold hecke at hH
    have e1 : (∑ᶠ t ∈ MulAction.orbit (KO u m) ((blockScalarDiagonal j ϖ : GL (Fin m) _) : _ ⧸ KO u m),
        tw Ξ χ (h * finitePlaceEmbedding u (g * t.out)) * exp ((s - 1 / 2) * lnd (h * finitePlaceEmbedding u (g * t.out)))) =
        (halfShiftedNormPower u e s ^ (j : ℤ) * (χ (GeneralLinearGroup.det (h * finitePlaceEmbedding u g)) * exp ((s - 1 / 2) * lnd (h * finitePlaceEmbedding u g)))) •
        ∑ᶠ t ∈ MulAction.orbit (KO u m) ((blockScalarDiagonal j ϖ : GL (Fin m) _) : _ ⧸ KO u m), Ξ (h * finitePlaceEmbedding u g * finitePlaceEmbedding u t.out) := by
      simp_rw [smul_finsum]
      refine finsum_mem_congr rfl fun t ht => ?_
      rw [map_mul, ← mul_assoc, key hb hc hl Ξ s hχ (h * finitePlaceEmbedding u g) t.out j (val_out hϖ hj ht), smul_eq_mul]
    have e2 : (b.map (halfShiftedNormPower u e s * ·)).esymm j = halfShiftedNormPower u e s ^ j * b.esymm j := by
      have := Multiset.pow_smul_esymm (halfShiftedNormPower u e s) j b
      simpa [smul_eq_mul] using this.symm
    unfold NormalisedHeckeOperator₂
    beta_reduce
    rw [e1, hH, e2, Pi.smul_apply, smul_eq_mul, smul_eq_mul, zpow_natCast]
    unfold GammaMultiplicativity.tw
    push_cast
    field_simp

end GeneralLinearForms.Proofs₂.SatakeCosetValues
