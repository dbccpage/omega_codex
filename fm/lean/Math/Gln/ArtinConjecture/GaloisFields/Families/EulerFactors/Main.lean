import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.EulerFactors.TraceRatioLimit
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix Finset
open scoped Classical Pointwise TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf)
set_option maxHeartbeats 800000

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.n_join_holds : ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.N_join := by
  unfold ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.N_join
  intro hPTr hPLoc hPBd
  unfold TwistedEulerOfTraceFormula
  intro _ hUp hCT hIns hO hS hDn hFk
  unfold TwistedEulerPolynomialRational AllF
  intro B D c 𝔊 φ0 𝓕 w η mm hpw hS0 hlev hm0 hηm hker hroots hinert
  obtain ⟨H, C, rfl, h0, h9, hT⟩ := hCT B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨ar, ε, r, hL⟩ := hIns.llc.2.2.1
  obtain ⟨θ0, hθ0, ⟨i0, Φ0, g0, hi0, hΦ0, hg0⟩, hloc⟩ :=
    hPLoc hUp hIns hO hS hFk B D c C.loci φ0 𝓕 w η hpw hS0 hlev ar ε r hL
  have fk := (hFk B D c H C 𝓕.can h0).2 φ0 𝓕
  have dens : ∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0 := fk.2.2.2.2.2.2.2.2.2.1
  have hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w := by
    obtain ⟨v, hv, hnn⟩ := hlev
    have := 𝓕.ok.1.1 v hnn
    exact ⟨v, ⟨Finset.mem_coe.mpr this.1, this.2⟩, hv⟩
  have hcl : ∃ χ x Fs, 𝓕.Appr χ x Fs := by
    obtain ⟨χ, x, Fs, hA, -⟩ := dens 1 one_ne_zero
    exact ⟨χ, x, Fs, hA⟩
  have hRm : ∀ m : Fin D.N → ℤ, ∃ Rn Rd : 𝓕.TT, Rd ≠ 0 ∧ (StrictAnti m → ∀ χ x Fs, 𝓕.Appr χ x Fs →
      ∀ U, SplitsParameterEventually r θ0 Fs U → ∃ val, IsRegularWithValue x Rn Rd val ∧
        Tendsto (fun n => MonomialOrbitSum (Wθ θ0) (αU Φ0 (U n)) m) NatHyperfilter₂ (𝓝 val)) := by
    intro m
    by_cases hm : StrictAnti m
    · obtain ⟨Rn, Rd, hRd, h⟩ := perM C 𝓕 w r θ0 Φ0 m (hT w hw hpw hlev ar ε r hL θ0 Φ0 m hθ0 hΦ0 hm)
        (hPTr hUp hO hS hDn hFk B D c H C φ0 𝓕 h0 h9) hcl
      exact ⟨Rn, Rd, hRd, fun _ => h⟩
    · exact ⟨0, 1, one_ne_zero, fun h => absurd h hm⟩
  choose Rn Rd hRd hR using hRm
  let J : Finset (Fin D.N) := univ.filter fun j =>
    ∀ u g', LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i0 u g' → θ0 j u * galoisCharacterValue η g' = 1
  have hJ : ∀ s ∈ Wθ θ0, ∀ j, s j ∈ J ↔ j ∈ J := by
    intro s hs j
    have hs' : ∀ j u, LocalCorrespondence.LF.deg u = 0 → θ0 (s j) u = θ0 j u := (Finset.mem_filter.mp hs).2
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h u g' hu hg; rw [← hs' j u hu]; exact h u g' hu hg
    · intro h u g' hu hg; rw [hs' j u hu]; exact h u g' hu hg
  have hW1 : (Wθ θ0).Nonempty := ⟨1, by simp [Wθ]⟩
  let Pr : (Fin D.N → LocalCorrespondence.WD (lf w) 1) → (Ql B.p)[X] := fun U =>
    ∏ j ∈ J, (1 - Polynomial.C (B.iC.symm ((U j).ρ Φ0 0 0 * galoisCharacterValue η g0)) * X)
  have pt : ∀ χ x Fs, 𝓕.Appr χ x Fs → ∃ (U : ℕ → Fin D.N → LocalCorrespondence.WD (lf w) 1) (L : (Fin D.N → ℤ) → Ql B.p),
      (∀ᶠ n in NatHyperfilter₂, EulTw B w (Fs n) η (Pr (U n))) ∧ (∀ᶠ n in NatHyperfilter₂, ∀ j, αU Φ0 (U n) j ≠ 0) ∧
      (∃ Cb : ℝ, 0 < Cb ∧ ∀ᶠ n in NatHyperfilter₂, ∀ j, Cb⁻¹ ≤ ‖αU Φ0 (U n) j‖ ∧ ‖αU Φ0 (U n) j‖ ≤ Cb) ∧
      ∀ m, StrictAnti m → IsRegularWithValue x (Rn m) (Rd m) (L m) ∧
        Tendsto (fun n => MonomialOrbitSum (Wθ θ0) (αU Φ0 (U n)) m) NatHyperfilter₂ (𝓝 (L m)) := by
    intro χ x Fs hA
    let Q : ℕ → (Fin D.N → LocalCorrespondence.WD (lf w) 1) → Prop := fun n U =>
      (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r w (Fs n) V ∧ LocalCorrespondence.WD.IsSum U 0 V ∧ ∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = θ0 j u) ∧
        EulTw B w (Fs n) η (Pr U)
    have hEQ : ∀ᶠ n in NatHyperfilter₂, ∃ U, Q n U := (hloc χ x Fs hA).mono fun n hn => by
      obtain ⟨V, hV, hall⟩ := hn
      obtain ⟨U, hSum, hθ, hEul⟩ := hall V hV
      exact ⟨U, ⟨V, hV, hSum, hθ⟩, hEul i0 Φ0 g0 hi0 hΦ0 hg0⟩
    obtain ⟨n0, U0, -⟩ := hEQ.exists
    let U : ℕ → Fin D.N → LocalCorrespondence.WD (lf w) 1 := fun n => if h : ∃ U, Q n U then h.choose else U0
    have hU : ∀ᶠ n in NatHyperfilter₂, Q n (U n) := hEQ.mono fun n hn => by
      have : U n = hn.choose := dif_pos hn
      rw [this]; exact hn.choose_spec
    have hGS : SplitsParameterEventually r θ0 Fs U := hU.mono fun n hn => hn.1
    obtain ⟨Cb, hCb, hb⟩ := hPBd hUp hCT hO hS hFk B D c C.loci φ0 𝓕 w hpw hS0 hlev ar ε r hL θ0 Φ0 hθ0 hΦ0
      χ x Fs hA U hGS
    have hLm : ∀ m, ∃ val, StrictAnti m → IsRegularWithValue x (Rn m) (Rd m) val ∧
        Tendsto (fun n => MonomialOrbitSum (Wθ θ0) (αU Φ0 (U n)) m) NatHyperfilter₂ (𝓝 val) := by
      intro m
      by_cases hm : StrictAnti m
      · obtain ⟨val, h1, h2⟩ := hR m hm χ x Fs hA U hGS
        exact ⟨val, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose L hL' using hLm
    refine ⟨U, L, hU.mono fun n hn => hn.2, hb.mono fun n hn j => ?_, ⟨Cb, hCb, hb⟩, fun m hm => hL' m hm⟩
    intro h0'
    have := (hn j).1
    change Cb⁻¹ ≤ ‖αU Φ0 (U n) j‖ at this
    rw [h0', norm_zero] at this
    exact absurd this (not_le.mpr (inv_pos.mpr hCb))
  obtain ⟨χ1, x1, Fs1, hA1⟩ := hcl
  obtain ⟨U1, L1, -, -, hb1, hL1⟩ := pt χ1 x1 Fs1 hA1
  obtain ⟨ms, hms, hyp201⟩ := nz_lim (hyperfilter ℕ) (Wθ θ0) hW1 (fun n => αU Φ0 (U1 n)) hb1 L1
    (fun m hm => (hL1 m (strictAnti_of_gapTwo hm)).2)
  have hRnms : Rn ms ≠ 0 := (hL1 ms (strictAnti_of_gapTwo hms)).1.ne_zero (hRd ms) hyp201
  have cross : ∀ (m' : Fin D.N → ℤ), DecreasingWithGapTwo m' → ∀ k,
      SubsetSumNumerator J Rn Rd k ms * Rd ms * (SubsetSumDenominator J Rd k m' * Rn m') = SubsetSumNumerator J Rn Rd k m' * Rd m' * (SubsetSumDenominator J Rd k ms * Rn ms) := by
    intro m' hm' k
    by_contra hne
    have hq : SubsetSumDenominator J Rd k ms * SubsetSumDenominator J Rd k m' * Rd ms * Rd m' ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (DA_ne_zero hRd k ms) (DA_ne_zero hRd k m')) (hRd ms)) (hRd m')
    obtain ⟨χ, x, Fs, hA, hx⟩ := dens _ (mul_ne_zero (sub_ne_zero.mpr hne) hq)
    obtain ⟨U, L, -, hα0, -, hLp⟩ := pt χ x Fs hA
    have hid := lim_id (UF' := NatHyperfilter₂) hJ (fun n => αU Φ0 (U n)) hα0 L (fun m hm => (hLp m hm).2) hms hm' k
    have := cross_eval x L (fun m hm => (hLp m hm).1) hms hm' k hid
    apply hx
    rw [map_mul, map_sub, sub_mul, this, sub_self]
  let ζ : Ql B.p := B.iC.symm (galoisCharacterValue η g0)
  have hζ : ζ ∈ Oof B c.Ep := by
    by_cases hg : g0 ∈ Gal D.K
    · have h1 : ζ ^ mm = 1 := by
        show (B.iC.symm (galoisCharacterValue η g0)) ^ mm = 1
        rw [← map_pow]
        unfold galoisCharacterValue
        rw [dif_pos hg, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hηm, MonoidHom.one_apply, Units.val_one,
          map_one]
      obtain ⟨t, ht⟩ := hroots ζ h1
      rw [← ht]
      exact 𝓕.hx0.2 t
    · show B.iC.symm (galoisCharacterValue η g0) ∈ Oof B c.Ep
      unfold galoisCharacterValue
      rw [dif_neg hg, map_zero]
      exact zero_mem _
  let ζO : c.O := ⟨ζ, hζ⟩
  let cK : ℕ → 𝓕.TT := fun k => (-1) ^ k * coefficientToHecke 𝓕 ζO ^ k
  let Nm' : ℕ → 𝓕.TT := fun k => cK k * (SubsetSumNumerator J Rn Rd k ms * Rd ms)
  let D' : ℕ → 𝓕.TT := fun k => 1 * (SubsetSumDenominator J Rd k ms * Rn ms)
  have hD' : ∀ k, D' k ≠ 0 := fun k => by
    simp only [D', one_mul]
    exact mul_ne_zero (DA_ne_zero hRd k ms) hRnms
  obtain ⟨H, v, hv, hH0, hfin⟩ := assemble (F := Ql B.p) J.card Nm' D' hD'
  refine ⟨H, v, hv, hH0, fun χ x Fs hA => ?_⟩
  obtain ⟨U, L, hEul, hα0, hb, hLp⟩ := pt χ x Fs hA
  obtain ⟨m', hm', hLm'⟩ := nz_lim (hyperfilter ℕ) (Wθ θ0) hW1 (fun n => αU Φ0 (U n)) hb L
    (fun m hm => (hLp m (strictAnti_of_gapTwo hm)).2)
  let E : ℕ → Ql B.p := fun k => (-1) ^ k * ζ ^ k * ((∑ T ∈ J.powersetCard k, L (m' + ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic.ind T)) / L m')
  have hRVk : ∀ k ∈ Icc 1 J.card, IsRegularWithValue x (Nm' k) (D' k) (E k) := by
    intro k _
    have h1 := IsRegularWithValue.transfer (ratioValue_subsetSum_div x L (fun m hm => (hLp m hm).1) hm' hLm' k) (cross m' hm' k)
      (mul_ne_zero (DA_ne_zero hRd k m') ((hLp m' (strictAnti_of_gapTwo hm')).1.ne_zero (hRd m') hLm'))
    have h2 : IsRegularWithValue x (cK k) 1 ((-1) ^ k * ζ ^ k) :=
      ⟨1, cK k, by simp, by ring, by simp [cK, classicalPoint_apply_const 𝓕 hA.1 ζO, ζO]⟩
    exact h2.mul h1
  obtain ⟨H', s, hs, hCH, hcoef⟩ := hfin x E hRVk
  refine ⟨fun n => Pr (U n), H', s, hs, hCH, hEul, ?_⟩
  unfold PolynomialTendsto
  intro i
  rw [hcoef i]
  have hco : ∀ n, (Pr (U n)).coeff i = (-1) ^ i * ζ ^ i * esymmOnSubset J i (αU Φ0 (U n)) := by
    intro n
    simp only [Pr]
    rw [coeff_prod_one_sub]
    have : ∑ T ∈ J.powersetCard i, ∏ j ∈ T, B.iC.symm ((U n j).ρ Φ0 0 0 * galoisCharacterValue η g0) =
        ζ ^ i * esymmOnSubset J i (αU Φ0 (U n)) := by
      unfold esymmOnSubset
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      simp only [map_mul, Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hT).2, αU, ζ]
      ring
    rw [this]
    ring
  simp_rw [hco]
  by_cases hi0 : i = 0
  · subst hi0
    simp [esymmOnSubset]
  · by_cases hiM : i ∈ Icc 1 J.card
    · rw [if_neg hi0, if_pos hiM]
      exact (tendsto_esymmOnSubset hJ _ hα0 L (fun m hm => (hLp m hm).2) hm' hLm' i).const_mul _
    · rw [if_neg hi0, if_neg hiM]
      have hlt : J.card < i := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hiM
        omega
      simp [esymmOnSubset, Finset.powersetCard_eq_empty.mpr hlt]
