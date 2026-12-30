import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.LiftedSeries

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

noncomputable section

theorem charpolyApproxAtRadius_succ (hred : reductionModSmallExists) (hlc : liftedSeriesReductionPolynomial) (hiv : charpolyLatticeReductionModSmall) (hnag : tateNagataSubstitution)
    (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (g : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (a : C') (ha : ‖a‖ = r)
    (n m : ℕ) [Fact (∀ i : Fin (g + 1), 0 < (fun _ : Fin (g + 1) => r) i)]
    (X : gaussPointOperatorData (C' := C') (fun _ : Fin (g + 1) => r) n m) (hε0 : 0 < X.ε0) (hε1 : X.ε0 < 1)
    (hc0 : ∃ c0 : C', ‖c0‖ = X.ε0) (b : Fin m → (Fin n → tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)))
    (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r))))
    (hst : X.IsStable b A) (k : ℕ) :
    ∃ (q : MvPowerSeries (Fin (g + 1)) C') (hq : q ∈ polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)),
      polyradiusGaussNorm (fun _ : Fin (g + 1) => r) q ≤ 1 ∧
      ‖algebraMap (polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) (tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r))
          ⟨q, hq⟩ - (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r))‖ ≤ X.ε0 := by
  set ε : NNReal := ⟨X.ε0, X.ε0_nn⟩ with hεdef
  haveI : Fact ((ε : ℝ) < 1) := ⟨hε1⟩
  have hεpos : 0 < ε := NNReal.coe_pos.1 hε0
  obtain ⟨ψ, hker, hrep, hlift⟩ := hred C' (g + 1) r a ha ε hεpos
  have hψF : ∀ (F : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r))
      (hF : ‖algebraMap (polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r))
        (tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) F‖ ≤ 1)
      (P : MvPolynomial (Fin (g + 1)) (unitBallModSmall C' ε)),
      (∀ I, P.coeff I = rescaledCoeffClass ε a (F : MvPowerSeries (Fin (g + 1)) C') I) →
      ψ ⟨_, hF⟩ = algebraMap _ _ P := by
    intro F hF P hP
    obtain ⟨P', hP', hψ⟩ := hrep F hF
    rw [hψ]
    congr 1
    ext I
    rw [hP, hP']
  have hnorm1 : ∀ F : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r),
      polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (F : MvPowerSeries (Fin (g + 1)) C') ≤ 1 →
      ‖algebraMap (polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r))
        (tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) F‖ ≤ 1 := by
    intro F hF; rw [norm_algebraMap_tateGaussField_eq_gaussNorm]; exact hF
  have hc1 : ‖(A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r))‖ ≤ 1 :=
    (A.charpoly.coeff k).2
  obtain ⟨⟨bb, ⟨qq, hqq⟩⟩, hfrac⟩ := IsLocalization.mk'_surjective (contentOneSubmonoid (unitBallModSmall C' ε) (g + 1))
    (ψ ⟨_, hc1⟩)
  obtain ⟨N, hN, hCP⟩ := CPc_pos (unitBallModSmall C' ε) (unitBallModSmall_nil ε hεpos) g qq hqq
  obtain ⟨τ, hτ, hτred⟩ := hnag C' g r hr a ha ε N hN
  have hst' := transportOperatorData_stable τ hτ X b A hst
  obtain ⟨f, t, ht, hf1, ht1, hft⟩ :=
    hiv C' g r hr hr1 ⟨a, ha⟩ n m (transportOperatorData τ hτ X) hε0 hε1 hc0 _ _ hst' k
  rw [transportOperatorData_charpoly] at hft
  have hTc : ‖gaussFieldAut τ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r))‖ ≤ 1 := by
    rw [gaussFieldAut_norm τ hτ]; exact hc1
  obtain ⟨Fb, hFb1, hFb⟩ := hlift bb
  obtain ⟨Fq, hFq1, hFq⟩ := hlift qq
  have hψFb := hψF Fb (hnorm1 Fb hFb1) bb hFb
  have hψFq := hψF Fq (hnorm1 Fq hFq1) qq hFq
  have hmk : ψ ⟨_, hc1⟩ * algebraMap _ _ qq = algebraMap _ _ bb := by
    rw [← hfrac]; exact IsLocalization.mk'_spec _ _ _
  have hsmall1 : ‖(A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) *
      algebraMap _ _ Fq - algebraMap _ _ Fb‖ ≤ ε := by
    have h0 : ψ (⟨_, hc1⟩ * ⟨_, hnorm1 Fq hFq1⟩ - ⟨_, hnorm1 Fb hFb1⟩) = 0 := by
      rw [map_sub, map_mul, hψFq, hψFb, hmk, sub_self]
    have h1 := (hker _).1 h0
    simpa only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub] using h1
  have hτ1 : ∀ F : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r),
      polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (F : MvPowerSeries (Fin (g + 1)) C') ≤ 1 →
      polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (τ F : MvPowerSeries (Fin (g + 1)) C') ≤ 1 := by
    intro F hF; rw [hτ]; exact hF
  have hsmall2 : ‖gaussFieldAut τ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) *
      algebraMap _ _ (τ Fq) - algebraMap _ _ (τ Fb)‖ ≤ ε := by
    rw [← gaussFieldAut_alg, ← gaussFieldAut_alg, ← map_mul, ← map_sub, gaussFieldAut_norm τ hτ]
    exact hsmall1
  have hψτFq := hψF (τ Fq) (hnorm1 _ (hτ1 Fq hFq1)) _ (hτred Fq qq hFq1 hFq)
  have hψτFb := hψF (τ Fb) (hnorm1 _ (hτ1 Fb hFb1)) _ (hτred Fb bb hFb1 hFb)
  have hab : ψ ⟨_, hTc⟩ * algebraMap _ _ (nagataPolySubst (unitBallModSmall C' ε) N qq) =
      algebraMap _ _ (nagataPolySubst (unitBallModSmall C' ε) N bb) := by
    have h0 : ψ (⟨_, hTc⟩ * ⟨_, hnorm1 _ (hτ1 Fq hFq1)⟩ - ⟨_, hnorm1 _ (hτ1 Fb hFb1)⟩) = 0 :=
      (hker _).2 (by simpa only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub] using hsmall2)
    rw [map_sub, map_mul, hψτFq, hψτFb, sub_eq_zero] at h0
    exact h0
  obtain ⟨TT, hTT, hl1, hTTc⟩ := hlc C' g r hr a ha ε hεpos t ht ht1
  have hl1' := hnorm1 ⟨seriesAddFirstVar t, ht⟩ hl1
  have hψl := hψF ⟨seriesAddFirstVar t, ht⟩ hl1' _ hTTc
  obtain ⟨Pf, -, hψf⟩ := hrep f (hnorm1 f hf1)
  have hft2 : ‖gaussFieldAut τ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) *
      algebraMap (polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) (tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r))
        ⟨seriesAddFirstVar t, ht⟩ -
      algebraMap (polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) (tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) f‖
      ≤ (ε : ℝ) := hft
  have hIn : hasTailContentOneDenom (unitBallModSmall C' ε) (ψ ⟨_, hTc⟩) := by
    refine ⟨Pf, TT, hTT, ?_⟩
    have h0 : ψ (⟨_, hTc⟩ * ⟨_, hl1'⟩ - ⟨_, hnorm1 f hf1⟩) = 0 :=
      (hker _).2 (by simpa only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub] using hft2)
    rw [map_sub, map_mul, hψl, hψf, sub_eq_zero] at h0
    exact h0
  obtain ⟨cp, hcp⟩ := hCP _ bb hab hIn
  obtain ⟨Fc, hFc1, hFc⟩ := hlift cp
  have hψFc := hψF Fc (hnorm1 Fc hFc1) cp hFc
  have hsmall3 : ‖gaussFieldAut τ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) -
      algebraMap _ _ Fc‖ ≤ ε := by
    have h0 : ψ (⟨_, hTc⟩ - ⟨_, hnorm1 Fc hFc1⟩) = 0 := by
      rw [map_sub, hψFc, ← hcp, sub_self]
    have h1 := (hker _).1 h0
    simpa only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub] using h1
  refine ⟨(τ.symm Fc : MvPowerSeries (Fin (g + 1)) C'), (τ.symm Fc).2, ?_, ?_⟩
  · rw [τsymm_gauss τ hτ]; exact hFc1
  · rw [← gaussFieldAut_norm τ hτ, map_sub]
    change ‖gaussFieldAut τ (algebraMap _ _ (τ.symm Fc)) - _‖ ≤ _
    rw [gaussFieldAut_alg, RingEquiv.apply_symm_apply, norm_sub_rev]
    exact hsmall3

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
