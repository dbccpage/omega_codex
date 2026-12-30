import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.UnipotentBlock
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightMeasurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.EntireFamilies.Basic

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaUnipotentIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

theorem fin (w K A P : ℝ) (c d : ℕ) (hw : 0 ≤ w) (hA : 1 ≤ A) (hP : 1 ≤ P) (h : w * (P * A) ^ (c + d) ≤ K * (1 * A) ^ c) : w ≤ K * (A ^ d)⁻¹ := by
  have hA0 : 0 < A := by linarith
  have h1 : w * A ^ (c + d) ≤ w * (P * A) ^ (c + d) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0.le (by nlinarith) _) hw
  rw [one_mul] at h
  have h2 : (w * A ^ d) * A ^ c ≤ K * A ^ c := by
    calc (w * A ^ d) * A ^ c = w * A ^ (c + d) := by rw [pow_add]; ring
      _ ≤ _ := h1.trans h
  have h3 := le_of_mul_le_mul_right h2 (pow_pos hA0 c)
  rwa [le_mul_inv_iff₀ (pow_pos hA0 d)]

theorem main : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → WhittakerBlockPolynomialBound → WhittakerBlockIntegrable := by
  intro hiw hvb 𝕜 _ _ _ μ hμ n r hr W hW x y
  obtain ⟨c0, u0, r₀, B₀, M₀, g0⟩ := hW
  have dW : WTd 1 r₀ B₀ M₀ W := ⟨c0, u0, g0⟩
  obtain ⟨c, hc⟩ := hvb 𝕜 n r hr r₀ B₀ M₀
  set d := Module.finrank ℝ (Fin r → Fin (n - r - 1) → 𝕜) + 1 with hd
  obtain ⟨C, M, hv⟩ := hc (c + d)
  obtain ⟨B', hB'⟩ := GeneralLinearForms.GodementJacquet.ConvolutionEquivariantMap.exists_entryBound₄ (up hr.le x * y)
  have hB : HasEntriesBoundedBy (max B' 1) (up hr.le x * y) := fun a b => ⟨(hB' a b).1.trans (le_max_left _ _), (hB' a b).2.trans (le_max_left _ _)⟩
  have hI := (GeneralLinearForms.Proofs₂.LeftMajorant.integrable_inv_one_add_norm_pow_matrix μ hμ r (n - r - 1)).const_mul (C * max B' 1 ^ M)
  have hm : Measurable fun Y : Fin r → Fin (n - r - 1) → 𝕜 => W (sg n ^ r * hY x Y * y) :=
    (c0.comp ((continuous_const.mul continuous_id).mul continuous_const)).measurable.comp
      (GeneralLinearForms.Proofs₂.RightTriangularIntegral.hY_meas.comp (measurable_const.prodMk measurable_id))
  refine hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun Y => ?_)
  have h := hv W dW (fun _ => 1) Y 1 (up hr.le x * y) (max B' 1) (hiw 𝕜 r).2.1 (le_max_right _ _) hB
  have e1 : (dg (fun _ : Fin r => (1 : 𝕜ˣ)) * 1 : GL (Fin r) 𝕜) = 1 := by
    rw [mul_one]; apply Units.ext; simp [dg]
  have e2 : (fun (a : Fin r) (k : Fin (n - r - 1)) => ((1 : 𝕜ˣ) : 𝕜)⁻¹ * Y a k) = Y := by funext a k; simp
  have e3 : hgt (fun _ : Fin r => (1 : 𝕜ˣ)) = 1 := by simp [hgt]
  have e4 : sg n ^ r * hY 1 Y * (up hr.le x * y) = sg n ^ r * hY x Y * y := by rw [hA hr.le x Y]; simp only [mul_assoc]
  rw [e1, e2, e3, e4] at h
  refine fin _ _ _ _ c d (norm_nonneg _) (by linarith [norm_nonneg Y]) ?_ h
  have : ∏ _i : Fin r, (1 : ℝ) ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ =>
    (one_le_mul_of_one_le_of_one_le (a := (1 + if i.val = 0 then ‖((1 : 𝕜ˣ) : 𝕜)‖⁻¹ else 0 : ℝ)) (b := (1 + if i.val + 1 < r then ‖(rt (fun _ : Fin r => (1 : 𝕜ˣ)) i).val‖ else 0 : ℝ))
      (by split_ifs <;> simp) (by split_ifs <;> simp))
  simpa using this

end GeneralLinearForms.Proofs₂.ZetaUnipotentIntegral
