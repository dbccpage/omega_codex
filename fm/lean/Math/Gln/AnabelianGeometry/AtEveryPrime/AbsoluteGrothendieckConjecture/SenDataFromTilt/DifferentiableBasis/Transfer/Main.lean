import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CyclotomicTowerEstimates.TateSenDecomposition
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Continuity

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem untiltTransfer_of_two_le_atEveryPrime (hp3 : 2 ≤ p) (TD : CyclotomicTiltData p Cb) : untiltTransferAtEveryPrime p TD := by
  intro I _ H Ub Un _hH hUb hUn hcong H' γ m c' B B' d Q e' ep hH'o hH'H hγ hm hγm _hH'm hBM hB'M
    hBB' _hB'B hB1 _hB'1 hfix hpow _hnorm hReps hcard he hep0 hep1 hdet hpowe n
  have hp0 := cast_prime_pos_real p
  have hp1 := p_one_lt p
  set N := n + 2 with hN
  set γN := γ ^ (p ^ (n + 2 + c')) with hγN
  have hB1' : ∀ i j, ‖B i j‖ ≤ 1 := norm_entry_le_one_of_matrixSupNorm_sub_one_le hBM hB1.le
  obtain ⟨hBtM, hBt1, hBtn⟩ := sharpRoot_matrix_integral_near_one TD N hBM hB1
  obtain ⟨Bt'', hM'', hmul1, hmul2, hn'', hle''⟩ := exists_integral_inv_of_matrixSupNorm_sub_one_lt hBtM hBtn
  refine ⟨Bt'', ?_⟩
  let bt : nullColMatrix ℂ_[p] I := ⟨fun i j => sharpRoot p TD N (B i j), hBtM⟩
  let bpp : nullColMatrix ℂ_[p] I := ⟨Bt'', hM''⟩
  have hb : bpp * bt = 1 := Subtype.ext hmul2
  have hb' : bt * bpp = 1 := Subtype.ext hmul1
  have hbpp : ‖bpp‖ ≤ 1 := nullColMatrix_norm_le_of_forall_le bpp 1 zero_le_one hle''
  have hbt : ‖bt‖ ≤ 1 := nullColMatrix_norm_le_of_forall_le bt 1 zero_le_one hBt1
  have hpi0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hpi1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  have hW : ∀ σ ∈ H', (∀ i j, ‖tsumMatrixMul (Ub σ) (fun i j => σ • B i j) i j - B i j‖ ≤
      (p : ℝ) ^ (-((p : ℝ) ^ N))) → ‖twistedCocycleElem H (Un n) (hUn n) bt bpp σ - 1‖ ≤ (p : ℝ)⁻¹ := by
    intro σ hσ hclose
    have hσH := hH'H hσ
    refine twistedCocycleElem_le (hUn n) hb hbpp hσH hpi0 ?_
    exact norm_tsumMatrixMul_smul_sharpRoot_sub_le TD N σ (hUb.1 σ hσH).1 (hUb.1 σ hσH).2 ((hUn n).1 σ hσH).1 hBM hB1'
      (hcong n σ hσH) hclose
  have hker : ∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 →
      σ ∈ {σ | σ ∈ H' ∧ ‖twistedCocycleElem H (Un n) (hUn n) bt bpp σ - 1‖ ≤ (p : ℝ)⁻¹} := by
    intro σ hσ hχ
    refine ⟨hσ, hW σ hσ (fun i j => ?_)⟩
    rw [hfix σ hσ hχ, sub_self, norm_zero]; positivity
  have hγN : γN ∈ H' := pow_mem hγ _
  have hgS : γN ∈ {σ | σ ∈ H' ∧ ‖twistedCocycleElem H (Un n) (hUn n) bt bpp σ - 1‖ ≤ (p : ℝ)⁻¹} := by
    refine ⟨hγN, hW γN hγN ?_⟩
    have hXM : isNullColMatrix (tsumMatrixMul (Ub γN) (fun i j => γN • B i j)) :=
      isMat_mul (hUb.1 γN (hH'H hγN)).1 (isNullColMatrix_galois_smul_tilt TD hBM γN)
    exact norm_entry_sub_le_of_inv_mul_sub_one_le hBM hB'M hXM hBB' hB1' (hpow (n + 2))
  have hclosed := isClosed_norm_twistedCocycleElem_sub_one_le (hUn n) hbpp hbt (H'.isClosed_of_isOpen hH'o) hH'H hpi0
  have hmulS : ∀ σ ∈ {σ | σ ∈ H' ∧ ‖twistedCocycleElem H (Un n) (hUn n) bt bpp σ - 1‖ ≤ (p : ℝ)⁻¹},
      ∀ τ ∈ {σ | σ ∈ H' ∧ ‖twistedCocycleElem H (Un n) (hUn n) bt bpp σ - 1‖ ≤ (p : ℝ)⁻¹},
      σ * τ ∈ {σ | σ ∈ H' ∧ ‖twistedCocycleElem H (Un n) (hUn n) bt bpp σ - 1‖ ≤ (p : ℝ)⁻¹} := by
    rintro σ ⟨hσ, hσW⟩ τ ⟨hτ, hτW⟩
    exact ⟨mul_mem hσ hτ, twistedCocycleElem_mul_le (hUn n) hb' hpi1 (hH'H hσ) (hH'H hτ) hσW hτW⟩
  have hg1 : ‖cyclotomicCharValue p γN - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ := (AbsoluteGrothendieck.Q2.norm_cyclotomicCharValue_pow_prime_pow_sub_one₂ γ m _ hm hγm).trans_le (AbsoluteGrothendieck.Q2.prime_zpow_neg_le_inv_prime_sq (by omega))
  have hdense := dense_closed_atEveryPrime hp3 hclosed (fun σ hσ => hσ.1) hmulS hker hgS hg1
  have hK : H' ⊓ cyclotomicCharKer p ≤ H := fun σ hσ => hH'H hσ.1
  have hfixK : ∀ σ ∈ H' ⊓ cyclotomicCharKer p, tsumMatrixMul (Ub σ) (fun i j => σ • B i j) = B :=
    fun σ hσ => hfix σ hσ.1 (MonoidHom.mem_ker.mp hσ.2)
  have htend := twistedCocycleElem_tendsto (hUn n) hb hbpp hbt hK
    (eventually_norm_galois_sharpRoot_matrix_sub_lt TD N hUb hK hBM hB1' hfixK bt rfl)
  obtain ⟨hbprops, hbdet⟩ := sharpRoot_family_gram_det_bound TD N H' Q e' ep γN he hep0 (by linarith) hdet
    (fun i => hpowe (n + 2) i)
  refine ⟨hBtM, hM'', hmul1, hmul2, hBtn, hn'', ?_, ?_, hReps, hcard, hbprops, hep0, hep1, hbdet⟩
  · intro σ hσ hσle
    have := (hdense σ hσ hσle).2
    rw [twistedCocycleElem_val (hUn n) bt bpp (hH'H hσ)] at this
    exact this
  · refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact twistedCocycleElem_val (hUn n) bt bpp (hK hτ)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
