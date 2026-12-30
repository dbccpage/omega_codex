import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.RestrictionNorm

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.OpenCellRestriction GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃

theorem fin (n : ℕ) (L : List CharacterEntry) (m : Fin (n + 1) → ℝ) (hm : ∀ i, 0 < m i) (cw : ℝ) (hc : 0 < cw) :
    (cw * ∏ i : Fin n, m i.castSucc) ^ (1 / 2 : ℝ) * ((∏ i : Fin n, m i.castSucc ^ ((L.getD (n - 1 - i.val) 0).2.re + ((n : ℝ) - 1) / 2 - i.val)) *
      (cw ^ (-(1 / 2) : ℝ) * m (Fin.last n) ^ ((L.getD n 0).2.re - (n : ℝ) / 2))) = ∏ i, m i ^ eK n L i := by
  have hP : 0 ≤ ∏ i : Fin n, m i.castSucc := Finset.prod_nonneg fun i _ => (hm _).le
  have e1 : cw ^ (1 / 2 : ℝ) * cw ^ (-(1 / 2) : ℝ) = 1 := by rw [← Real.rpow_add hc]; simp
  rw [Real.mul_rpow hc.le hP, ← Real.finsetProd_rpow _ _ (fun i _ => (hm _).le), Fin.prod_univ_castSucc]
  have e2 : eK n L (Fin.last n) = (L.getD n 0).2.re - (n : ℝ) / 2 := by unfold eK; rw [if_neg (by simp)]
  have e3 : ∀ i : Fin n, m i.castSucc ^ eK n L i.castSucc = m i.castSucc ^ (1 / 2 : ℝ) * m i.castSucc ^ ((L.getD (n - 1 - i.val) 0).2.re + ((n : ℝ) - 1) / 2 - i.val) := fun i => by
    unfold eK
    rw [if_pos (by simp), ← Real.rpow_add (hm _)]
    congr 1; simp only [Fin.val_castSucc]; ring
  rw [e2, Finset.prod_congr rfl fun i _ => e3 i, Finset.prod_mul_distrib]
  linear_combination (∏ i : Fin n, m i.castSucc ^ (1 / 2 : ℝ)) * (∏ i : Fin n, m i.castSucc ^ ((L.getD (n - 1 - i.val) 0).2.re + ((n : ℝ) - 1) / 2 - i.val)) *
    m (Fin.last n) ^ ((L.getD n 0).2.re - (n : ℝ) / 2) * e1

theorem main : JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.St_res → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.UnipotentAbsIntegralTransform → ArchimedeanRankinSelberg.UnipotentIntegralTransformLowerRank := by
  intro k1d hres hch hgkn 𝕜 _ _ _ μ hμ n L f hf y t g hy
  obtain ⟨b, y', hy', rfl⟩ := split y hy
  have hf' : (fun x => f (x * ((sg (n + 1) * ur (0 : Fin n → 𝕜))⁻¹ * (dl (t (Fin.last n)) * g)))) ∈ NormalisedPrincipalSeries L := (k1d 𝕜 (n + 1) L f f hf hf).2.2.2.2 _
  have hφ := (hres 𝕜 n L 0).1 _ hf'
  have hc : 0 < md (wl n : GL (Fin n) 𝕜).val.det := modulus_pos_of_nonzero (gl_det_ne_zero _)
  have hm : ∀ i, 0 < md (t i).val := fun i => modulus_pos_of_nonzero (t i).ne_zero
  have hP : 0 < ∏ i : Fin n, md (t i.castSucc).val := Finset.prod_pos fun i _ => hm _
  have dz : ∀ z, md (wl n * nN z : GL (Fin n) 𝕜).val.det = md (wl n : GL (Fin n) 𝕜).val.det := fun z => by
    rw [Units.val_mul, det_mul, modulus_mul_eq_mul, det_uni _ (GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni z), modulus_one₅, mul_one]
  have hA : ∀ z, ‖JacquetFunctionals.res (fun x => f (x * ((sg (n + 1) * ur (0 : Fin n → 𝕜))⁻¹ * (dl (t (Fin.last n)) * g)))) 0 (wl n * nN z * (y' * dg (fun i : Fin n => t i.castSucc) * 1))‖ₑ =
      ENNReal.ofReal ((md (wl n : GL (Fin n) 𝕜).val.det * ∏ i : Fin n, md (t i.castSucc).val) ^ (-(1 / 2) : ℝ)) * ‖f (up (Nat.le_succ n) (wl n * nN z) * (uc b * up (Nat.le_succ n) y' * dg t * g))‖ₑ := fun z => by
    rw [← ofReal_norm, ← ofReal_norm (f _), eφ, move, norm_apply_unipotent_mul hch L f hf _ _ (GeneralLinearForms.Proofs₂.CellUnipotentCoordinates.uni_uc _), Units.val_mul, det_mul, modulus_mul_eq_mul, dz, dd1 y' hy',
      ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hc hP).le _)]
  have hB : ∀ z, ‖JacquetFunctionals.res (fun x => f (x * ((sg (n + 1) * ur (0 : Fin n → 𝕜))⁻¹ * (dl (t (Fin.last n)) * g)))) 0 (wl n * nN z * 1)‖ₑ =
      ENNReal.ofReal (md (wl n : GL (Fin n) 𝕜).val.det ^ (-(1 / 2) : ℝ) * md (t (Fin.last n)).val ^ ((L.getD n 0).2.re - (n : ℝ) / 2)) * ‖f (up (Nat.le_succ n) (wl n * nN z) * g)‖ₑ := fun z => by
    rw [← ofReal_norm, ← ofReal_norm (f _), eφ, mul_one, dz, ← mul_assoc (up _ _), comm, mul_assoc, norm_section_lastDiagonal_mul hch L f hf, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hm _).le _))]
  have h := hgkn 𝕜 μ hμ n L _ hφ y' (fun i : Fin n => t i.castSucc) 1 hy'
  rw [lintegral_congr hA, lintegral_congr hB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have e0 : ENNReal.ofReal ((md (wl n : GL (Fin n) 𝕜).val.det * ∏ i : Fin n, md (t i.castSucc).val) ^ (1 / 2 : ℝ)) *
      ENNReal.ofReal ((md (wl n : GL (Fin n) 𝕜).val.det * ∏ i : Fin n, md (t i.castSucc).val) ^ (-(1 / 2) : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hc hP).le _), ← Real.rpow_add (mul_pos hc hP)]; simp
  rw [← one_mul (lintegral _ _), ← e0, mul_assoc, h, ← fin n L (fun i => md (t i).val) hm _ hc,
    ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hc hP).le _), ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hm _).le _)]
  simp only [mul_assoc]

end GeneralLinearForms.Proofs₂.TorusTranslation
