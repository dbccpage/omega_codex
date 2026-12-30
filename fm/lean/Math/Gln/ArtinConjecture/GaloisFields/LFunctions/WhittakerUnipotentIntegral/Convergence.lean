import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.PositiveIntegrand
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralEq
variable {x : LF} {n : ℕ}

theorem continuous_Gk {D : Ms x} {Φ : Fn x n} {W : x.G n → ℂ} {m : ℕ}
    (hI : ∀ (M : Matrix (Fin n) (Fin n) x.K) (j : x.G n), M.det ≠ 0 → InPrincipalCongruenceSubgroup m j.val → CompanionCharacterIntegral D Φ (M * j.val) = CompanionCharacterIntegral D Φ M)
    (hWr : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (t : ℝ) (a : Fin n → ℤ) :
    Continuous (PositiveShellIntegrand D Φ W t a) := by
  have hmul : ∀ k j : RamanujanSelberg.KO x.v n, TorusPowerMulCompact D a (k * j) = TorusPowerMulCompact D a k * j.1.val := by
    intro k j; unfold TorusPowerMulCompact; rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
  have h1 : Continuous fun k : RamanujanSelberg.KO x.v n => ((‖ev W (TorusPowerMulCompact D a k)‖ * ‖CompanionCharacterIntegral D Φ (TorusPowerMulCompact D a k)‖ : ℝ) : ℂ) := by
    refine ArtinGaloisProofs.ElementaryZetaIntegral.cont_of_inv (m := m) _ fun k j hj => ?_
    have hjK : InPrincipalCongruenceSubgroup m j.1.val := ArtinGaloisProofs.ElementaryZetaIntegral.inK_of_mem_principalCongruenceSubgroup hj
    have hev : ev W (TorusPowerMulCompact D a k * j.1.val) = ev W (TorusPowerMulCompact D a k) := by
      have e1 : TorusPowerMulCompact D a k * j.1.val = (GeneralLinearGroup.mkOfDetNeZero (TorusPowerMulCompact D a k) (Mk_det D a k) * j.1).val := rfl
      rw [e1, ArtinGaloisProofs.GodementJacquetCases.ev_val, hWr _ _ hjK]
      exact (ArtinGaloisProofs.GodementJacquetCases.ev_val W (GeneralLinearGroup.mkOfDetNeZero (TorusPowerMulCompact D a k) (Mk_det D a k))).symm
    simp only [hmul, hev, hI _ _ (Mk_det D a k) hjK]
  have h1r : Continuous fun k : RamanujanSelberg.KO x.v n => ‖ev W (TorusPowerMulCompact D a k)‖ * ‖CompanionCharacterIntegral D Φ (TorusPowerMulCompact D a k)‖ := by
    have h := Complex.continuous_re.comp h1
    simpa [Function.comp_def] using h
  have hMc : Continuous fun k : RamanujanSelberg.KO x.v n => TorusPowerMulCompact D a k :=
    continuous_const.matrix_mul (Units.continuous_val.comp continuous_subtype_val)
  have h2 : Continuous fun k : RamanujanSelberg.KO x.v n => ‖(TorusPowerMulCompact D a k).det‖ ^ ((n : ℝ) - t) :=
    (hMc.matrix_det.norm).rpow_const fun k => Or.inl (norm_ne_zero_iff.2 (Mk_det D a k))
  have e : PositiveShellIntegrand D Φ W t a = fun k => (‖ev W (TorusPowerMulCompact D a k)‖ * ‖CompanionCharacterIntegral D Φ (TorusPowerMulCompact D a k)‖) * (‖(TorusPowerMulCompact D a k).det‖ ^ ((n : ℝ) - t)) := by
    funext k; unfold PositiveShellIntegrand; ring
  rw [e]; exact h1r.mul h2

theorem lintegral_eq_enorm_Ta_phaseAdjusted {D : Ms x} {Φ : Fn x n} {W : x.G n → ℂ} {m : ℕ}
    (hI : ∀ (M : Matrix (Fin n) (Fin n) x.K) (j : x.G n), M.det ≠ 0 → InPrincipalCongruenceSubgroup m j.val → CompanionCharacterIntegral D Φ (M * j.val) = CompanionCharacterIntegral D Φ M)
    (hWr : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (t : ℝ) (s : ℂ) (hs : s + ((n : ℂ) - 1) / 2 = (t : ℂ))
    (a : Fin n → ℤ) :
    ENNReal.ofReal (∏ i, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i)) *
      ∫⁻ k, ‖ev W (TorusPowerMulCompact D a k)‖ₑ * ENNReal.ofReal (‖(TorusPowerMulCompact D a k).det‖ ^ ((n : ℝ) - t)) * ‖CompanionCharacterIntegral D Φ (TorusPowerMulCompact D a k)‖ₑ ∂D.dk n
    = ‖TorusShellTerm D (PhaseAdjustedWhittaker D Φ W) Φ s a‖ₑ := by
  have := D.haarK n
  have hTa : TorusShellTerm D (PhaseAdjustedWhittaker D Φ W) Φ s a = ((∏ i, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i) : ℝ) : ℂ) *
      ((∫ k, PositiveShellIntegrand D Φ W t a k ∂D.dk n : ℝ) : ℂ) := by
    unfold TorusShellTerm
    rw [show ((∫ k, PositiveShellIntegrand D Φ W t a k ∂D.dk n : ℝ) : ℂ) = ∫ k, ((PositiveShellIntegrand D Φ W t a k : ℝ) : ℂ) ∂D.dk n from
      integral_ofReal.symm]
    have hprod : ((∏ i, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i) : ℝ) : ℂ) =
        ∏ i, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i) := by push_cast; rfl
    rw [hprod]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun k => integrand_eq_positiveShellIntegrand D Φ W t s hs a k)
  have hint : Integrable (PositiveShellIntegrand D Φ W t a) (D.dk n) :=
    (continuous_Gk hI hWr t a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hP : 0 ≤ ∏ i, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i) :=
    Finset.prod_nonneg fun i _ => zpow_nonneg (Nat.cast_nonneg _) _
  rw [hTa, enorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hP, Real.norm_of_nonneg (integral_nonneg fun k => whittakerIntegrand_Gk_nonneg D Φ W t a k),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun k => whittakerIntegrand_Gk_nonneg D Φ W t a k)]
  congr 1
  refine lintegral_congr fun k => ?_
  unfold PositiveShellIntegrand
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm,
    ofReal_norm]

theorem convergenceOfShellSum_main : ArtinGalois.ShellSumWhittakerSupport.ConvergenceOfShellSum := by
  unfold ArtinGalois.ShellSumWhittakerSupport.ConvergenceOfShellSum ArtinGalois.LocalZetaUnfolding.ConvergenceOfShellIdentity
  intro hSh hIE hGr hCh hUnf hSw hEquivariantShellIdentity hElementaryIntegrable
  unfold ArtinGalois.LocalZetaUnfolding.DualZetaAbsoluteConvergence ArtinGalois.LocalZetaUnfolding.ForAllElementaryFunctions
  intro x n σ D W f m Φ hn hgen hW hE hWr
  obtain ⟨cb, hcb⟩ := hElementaryIntegrable hGr hCh x n σ D W f m Φ hn hgen hW hE hWr
  have hIE' := hIE x n D f m Φ hn hE
  have hI1 : ∀ v (M : Matrix (Fin n) (Fin n) x.K), M.det ≠ 0 →
      CompanionCharacterIntegral D Φ (unip v * M) = (psiN D v)⁻¹ * CompanionCharacterIntegral D Φ M := hIE'.1
  have hI2 : ∀ (M : Matrix (Fin n) (Fin n) x.K) (j : x.G n), M.det ≠ 0 → InPrincipalCongruenceSubgroup m j.val →
      CompanionCharacterIntegral D Φ (M * j.val) = CompanionCharacterIntegral D Φ M := hIE'.2
  have hWeq : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g := fun v g => ArtinGaloisProofs.ElementaryZetaIntegral.whittaker_unipotent_mul₈ hW v g
  refine ⟨cb + ((n : ℝ) - 1) / 2, fun t ht => ?_⟩
  have hs : ((t - ((n : ℝ) - 1) / 2 : ℝ) : ℂ) + ((n : ℂ) - 1) / 2 = (t : ℂ) := by push_cast; ring
  have hsr : cb < (((t - ((n : ℝ) - 1) / 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
  obtain ⟨hint, -⟩ := hcb _ hsr
  have hEq := hEquivariantShellIdentity hUnf hSw x n D (PhaseAdjustedWhittaker D Φ W) f m Φ hn hE (Wp_equiv hI1 hWeq)
    (fun g j hj => Wp_right hI2 hWr g j hj)
  obtain ⟨hSm, hSd, -⟩ := hSh x n D hn
  have hbound : ∀ a : Fin n → ℤ, ‖TorusShellTerm D (PhaseAdjustedWhittaker D Φ W) Φ (((t - ((n : ℝ) - 1) / 2 : ℝ) : ℂ)) a‖ₑ ≤
      ‖cst D n m * (((D.dk 1 Set.univ).toReal / vU D : ℝ) : ℂ)‖ₑ *
        ∫⁻ z in {z : x.K × (Fin (n - 1) → x.K) | InSh D a (CompanionTorusMatrix (n := n) z.1 z.2)},
          ‖itg D W f (((t - ((n : ℝ) - 1) / 2 : ℝ) : ℂ)) z‖ₑ ∂(D.dx.prod (Measure.pi fun _ => D.dx)) := by
    intro a
    rw [hEq _ a, enorm_mul]
    gcongr
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_indicator (hSm a)]
    refine lintegral_mono fun z => ?_
    by_cases hz : InSh D a (CompanionTorusMatrix (n := n) z.1 z.2)
    · rw [if_pos hz, Set.indicator_of_mem (show z ∈ {z : x.K × (Fin (n - 1) → x.K) | InSh D a (CompanionTorusMatrix (n := n) z.1 z.2)} from hz)]
      have hle : ‖itg D (PhaseAdjustedWhittaker D Φ W) f (((t - ((n : ℝ) - 1) / 2 : ℝ) : ℂ)) z‖ ≤
          ‖itg D W f (((t - ((n : ℝ) - 1) / 2 : ℝ) : ℂ)) z‖ := by
        unfold itg
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        gcongr
        exact ev_Wp_le D Φ W _
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hle
    · rw [if_neg hz]; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun a : Fin n → ℤ =>
      {z : x.K × (Fin (n - 1) → x.K) | InSh D a (CompanionTorusMatrix (n := n) z.1 z.2)}) := by
    intro a b hab
    exact Set.disjoint_left.2 fun z hza hzb => hab (hSd a b _ hza hzb)
  have hsum : ∑' a : Fin n → ℤ, ‖TorusShellTerm D (PhaseAdjustedWhittaker D Φ W) Φ (((t - ((n : ℝ) - 1) / 2 : ℝ) : ℂ)) a‖ₑ ≤
      ‖cst D n m * (((D.dk 1 Set.univ).toReal / vU D : ℝ) : ℂ)‖ₑ *
        ∫⁻ z, ‖itg D W f (((t - ((n : ℝ) - 1) / 2 : ℝ) : ℂ)) z‖ₑ ∂(D.dx.prod (Measure.pi fun _ => D.dx)) := by
    refine (ENNReal.tsum_le_tsum hbound).trans ?_
    rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hSm hdisj]
    gcongr
    exact Measure.restrict_le_self
  unfold iwasawaLintegral
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top enorm_ne_top hint.2.ne) (le_trans (le_of_eq ?_) hsum)
  exact tsum_congr fun a => lintegral_eq_enorm_Ta_phaseAdjusted hI2 hWr t _ hs a

end ArtinGaloisProofs.UnipotentIntegralEq
