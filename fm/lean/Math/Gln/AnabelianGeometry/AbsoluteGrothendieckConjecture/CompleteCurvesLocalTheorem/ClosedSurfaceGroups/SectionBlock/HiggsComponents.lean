import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.SaturationKernel

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g R : ℕ} {G : GaussField₂ p g}

theorem higgs_components_equivariant {R' : ℕ} (hε : isCompatibleRootsOfUnity p (eps p)) (hH : EtaExistsUnique p) {B : G.De → Fin R → PowerSeries G.CC}
    {N : Fin g → Fin R → PowerSeries G.CC} (h1 : hasHiggsComponents B N) {B' : G.De → Fin R' → PowerSeries G.CC}
    {N' : Fin g → Fin R' → PowerSeries G.CC} (h1' : hasHiggsComponents B' N') {σ : RingAut G.CC} {u : padicAbsGaloisGroup p} (hσ : G.IsIsometricAutomorphismOver σ u)
    (U : Matrix (Fin R') (Fin R) (PowerSeries G.CC)) (hU : ∀ (δ : G.De) i k, mapSeriesCoeffs δ (U i k) = U i k)
    (m : Fin R' → PowerSeries G.CC) (h2 : G.HoldsOnOpenGaussSubgroup fun δ => ∀ δ' : G.De, (∀ a, δ'.1 (σ a) = σ (δ.1 a)) → ∀ r,
      B' δ' r = (U *ᵥ fun l => rescaleMapHom σ (G.io (chi p u)) (B δ l)) r - (mapSeriesCoeffs δ' (m r) - m r)) (j : Fin g) :
    (U *ᵥ fun l => rescaleMapHom σ (G.io (chi p u)) (N j l)) = (C (G.io (chi p u)) : PowerSeries G.CC) • N' j := by
  set χ := G.io (chi p u) with hχ
  let A := rescaleMapHom (σ : G.CC →+* G.CC) χ
  have χ0 : χ ≠ 0 := norm_pos_iff.mp (by rw [hχ, G.io_norm, norm_chi_eq_one]; exact one_pos)
  have e0 : (C χ : PowerSeries G.CC) * C χ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ χ0, map_one]
  have hA : ∀ {n f}, (X : PowerSeries G.CC) ^ n ∣ f → X ^ n ∣ A f := fun {n f} hf => X_pow_dvd_iff.mpr fun k hk => by
    rw [A_coeff, X_pow_dvd_iff.mp hf k hk, map_zero, mul_zero]
  have h3 : hasHiggsComponents B' fun j => (C χ⁻¹ : PowerSeries G.CC) • (U *ᵥ fun l => A (N j l)) := by
    obtain ⟨Y, hY⟩ := h1
    refine ⟨(U *ᵥ fun l => A (Y l)) - m, fun n => gaussField_eventually_mono (eventually_exists_conj₂ hσ (gaussField_eventually_and (hY n) h2)) ?_⟩
    rintro δ' ⟨δ, e, h4, h5⟩ r
    have c1 : ∀ f, mapSeriesCoeffs δ' (A f) = A (mapSeriesCoeffs δ f) := fun f => PowerSeries.ext fun k => by
      rw [coeff_map, A_coeff, A_coeff, coeff_map, map_mul, map_pow]
      exact congrArg₂ (· * ·) (congrArg (· ^ k) (δ'.2.2 _ (pointMap_io_mem_FF G _))) (e _)
    have c2 : mapSeriesCoeffs δ' (C χ⁻¹) = C χ⁻¹ := by
      rw [map_C]
      exact congrArg C (δ'.2.2 _ (G.FF.inv_mem (pointMap_io_mem_FF G _)))
    have c3 : ∀ k, (C (G.zp (G.κ k δ')) : PowerSeries G.CC) = C χ * A (C (G.zp (G.κ k δ))) := fun k => by
      rw [rescaleMapHom_C, ← map_mul, kappa_conj_eq_cyclotomicChar_mul hε hσ e k, map_mul]
      refine congrArg (fun t => C (χ * t)) ?_
      refine ((hσ.2.1 _).trans (congrArg G.io ?_)).symm
      rw [← GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
      exact congrFun (PadicInt.denseRange_natCast.equalizer (g := fun a => galoisExtendCompletion u ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι a))
        ((galoisExtendCompletion_continuous u).comp (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
        (funext fun n => by simp)) _
    refine ⟨fun k => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, map_mul, map_sum, c1, c2, hU, ← mul_sub,
        ← Finset.sum_sub_distrib, ← map_sub]
      exact (Finset.dvd_sum fun l _ => (hA ((h4 l).1 k)).mul_left _).mul_left _
    · have : B' δ' r - ∑ k, ((C χ⁻¹ : PowerSeries G.CC) • (U *ᵥ fun l => A (N k l))) r * C (G.zp (G.κ k δ')) -
          (mapSeriesCoeffs δ' (((U *ᵥ fun l => A (Y l)) - m) r) - ((U *ᵥ fun l => A (Y l)) - m) r) =
          ∑ l, U r l * A (B δ l - ∑ k, N k l * C (G.zp (G.κ k δ)) - (mapSeriesCoeffs δ (Y l) - Y l)) := by
        have c4 : ∀ k, ((C χ⁻¹ : PowerSeries G.CC) • (U *ᵥ fun l => A (N k l))) r * C (G.zp (G.κ k δ')) =
            ∑ l, U r l * (A (N k l) * A (C (G.zp (G.κ k δ)))) := fun k => by
          simp only [c3, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul]
          linear_combination ((∑ l, U r l * A (N k l)) * A (C (G.zp (G.κ k δ)))) * e0
        rw [h5 δ' e r, Finset.sum_congr rfl fun k _ => c4 k, Finset.sum_comm]
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, map_sub, map_sum, map_mul, c1, hU, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum, A]
        ring
      rw [this]
      exact Finset.dvd_sum fun l _ => (hA (h4 l).2).mul_left _
  have h6 := congrArg (fun v => (C χ : PowerSeries G.CC) • v) (congrFun (HS_uniq hH h1' h3) j)
  simp only [smul_smul, e0, one_smul] at h6
  exact h6.symm

theorem higgs_components_smul {B : G.De → Fin R → PowerSeries G.CC} {N : Fin g → Fin R → PowerSeries G.CC}
    (h1 : hasHiggsComponents B N) (γ : PowerSeries G.CC) (hγ : ∀ δ : G.De, mapSeriesCoeffs δ γ = γ) :
    hasHiggsComponents (fun δ => γ • B δ) fun j => γ • N j := by
  have := HS_lin h1 (γ • (1 : Matrix (Fin R) (Fin R) (PowerSeries G.CC))) fun δ i k => by
    simp [Matrix.one_apply, apply_ite (mapSeriesCoeffs δ), hγ]
  simpa only [smul_mulVec, one_mulVec] using this

theorem constantCoeffForm_coboundary_of_higgs_eq_zero (Q : Matrix (Fin R) (Fin R) (PowerSeries G.CC)) (a : Fin R → G.CC) (m : ℕ)
    (hQ : ∀ (δ : G.De) i k, mapSeriesCoeffs δ (Q i k) = Q i k) (ha : ∀ (δ : G.De) r, δ.1 (a r) = a r)
    (hk : ∀ v, (∀ r, seriesVanishesToOrder m ((Q *ᵥ v) r)) → constantCoeffForm₂ a v = 0) {b : G.De → Fin R → PowerSeries G.CC}
    (hS : hasHiggsComponents (fun δ => Q *ᵥ b δ) fun _ => 0) : ∃ u : G.CC, G.HoldsOnOpenGaussSubgroup fun δ => constantCoeffForm₂ a (b δ) = δ.1 u - u := by
  let ι : Fin (R * (m + 1)) → Fin R × Fin (m + 1) := finProdFinEquiv.symm
  let L : Fin (R * (m + 1)) → (Fin R → PowerSeries G.CC) →ₗ[G.CC] G.CC := fun t =>
    LinearMap.proj (ι t) ∘ₗ vectorJetTruncation m ∘ₗ Q.mulVecLin.restrictScalars G.CC
  have hL : ∀ t v, L t v = coeff (ι t).2 ((Q *ᵥ v) (ι t).1) := fun _ _ => rfl
  obtain ⟨κ, _, c, lam, hlam, huniq⟩ := exists_subfamily_unique_coefficients L (constantCoeffForm₂ a) (mem_span_of_iInf_ker_le_ker fun v hv =>
    hk v fun r i hi => by
      have h1 := (Submodule.mem_iInf _).1 hv (finProdFinEquiv (r, ⟨i, Nat.lt_succ_of_le hi⟩))
      rw [LinearMap.mem_ker, hL] at h1
      simpa [ι] using h1)
  have hl : ∀ v, constantCoeffForm₂ a v = ∑ t, lam t * L (c t) v := fun v => by
    rw [← hlam]
    simp
  have hfix : ∀ (δ : G.De) t, δ.1 (lam t) = lam t := fun δ t => by
    refine (huniq 1 (fun t => δ.1 (lam t)) (LinearMap.ext fun v => ?_) t).trans (one_mul _)
    obtain ⟨v', rfl⟩ : ∃ v' : Fin R → PowerSeries G.CC, v = fun r => mapSeriesCoeffs δ (v' r) :=
      ⟨fun r => mapSeriesCoeffs δ⁻¹ (v r), funext fun r => PowerSeries.ext fun n => by
        rw [coeff_map, coeff_map]
        exact (δ.1.apply_symm_apply _).symm⟩
    have h1 : ∀ t, L t (fun r => mapSeriesCoeffs δ (v' r)) = δ.1 (L t v') := fun t => by
      rw [hL, hL, show (Q *ᵥ fun r => mapSeriesCoeffs δ (v' r)) (ι t).1 = mapSeriesCoeffs δ ((Q *ᵥ v') (ι t).1) by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hQ], coeff_map]
      rfl
    have h2 : constantCoeffForm₂ a (fun r => mapSeriesCoeffs δ (v' r)) = δ.1 (constantCoeffForm₂ a v') := by
      simp only [constantCoeffForm_apply₂, map_sum, map_mul, ha, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
      rfl
    rw [one_smul, h2, hl]
    simp [h1]
  obtain ⟨Y, hY⟩ := hS
  refine ⟨∑ t, lam t * coeff (ι (c t)).2 (Y (ι (c t)).1), gaussField_eventually_mono (hY (m + 1)) fun δ hδ => ?_⟩
  rw [hl, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 := X_pow_dvd_iff.mp (hδ (ι (c t)).1).2 _ (ι (c t)).2.2
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, map_sub, coeff_map] at h1
  rw [map_mul, hfix, hL, sub_eq_zero.mp h1, mul_sub]
  rfl

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
