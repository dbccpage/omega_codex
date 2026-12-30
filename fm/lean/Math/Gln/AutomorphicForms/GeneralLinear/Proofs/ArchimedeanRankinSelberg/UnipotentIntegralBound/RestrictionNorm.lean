import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.MatrixFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.IntegrandBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.OpenCellRestriction GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem modulus_one₅ : md (1 : 𝕜) = 1 := by unfold md; simp

theorem nf (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) {m : ℕ} (L : List CharacterEntry) (f : GL (Fin m) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (y : GL (Fin m) 𝕜) (t : Fin m → 𝕜ˣ) (g : GL (Fin m) 𝕜) (hy : Uni y) :
    ‖f (y * dg t * g)‖ = (∏ i : Fin m, md (t i).val ^ ((L.getD i 0).2.re + ((m : ℝ) - 1) / 2 - i.val)) * ‖f g‖ := by
  rw [hf.2 y t g hy, norm_mul, norm_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (((m : ℂ) - 1) / 2 - (i.val : ℂ)).re = ((m : ℝ) - 1) / 2 - i.val := by simp
  rw [norm_mul, (((hch 𝕜).2.2.2.1 (L.getD i 0)).2.2 (t i) 1).2.2.2.2.1, norm_modulusPow_of_pos _ (modulus_pos_of_nonzero (t i).ne_zero), h1, ← Real.rpow_add (modulus_pos_of_nonzero (t i).ne_zero)]
  congr 1; ring

theorem norm_apply_unipotent_mul (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) {m : ℕ} (L : List CharacterEntry) (f : GL (Fin m) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (y : GL (Fin m) 𝕜) (g : GL (Fin m) 𝕜) (hy : Uni y) :
    ‖f (y * dg (fun _ => 1) * g)‖ = ‖f g‖ := by
  rw [nf hch L f hf y _ g hy, Finset.prod_eq_one (fun i _ => by rw [Units.val_one, modulus_one₅, Real.one_rpow]), one_mul]

theorem norm_section_lastDiagonal_mul (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (L : List CharacterEntry) (f : GL (Fin (n + 1)) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (τ : 𝕜ˣ) (g : GL (Fin (n + 1)) 𝕜) :
    ‖f (dl τ * g)‖ = md τ.val ^ ((L.getD n 0).2.re - (n : ℝ) / 2) * ‖f g‖ := by
  have h := nf hch L f hf 1 (Fin.snoc (α := fun _ => 𝕜ˣ) (fun _ : Fin n => 1) τ) g unipotent_one₃
  rw [one_mul] at h
  rw [dl, h, Fin.prod_univ_castSucc, Finset.prod_eq_one (fun i _ => by rw [Fin.snoc_castSucc, Units.val_one, modulus_one₅, Real.one_rpow]), one_mul, Fin.snoc_last]
  congr 2
  simp only [Fin.val_last]; push_cast; ring

theorem dd1 (y' : GL (Fin n) 𝕜) (hy' : Uni y') (t' : Fin n → 𝕜ˣ) : md (y' * dg t' * 1).val.det = ∏ i, md (t' i).val := by
  have h2 : (dg t').val.det = ∏ i, (t' i).val := by show (diagonal fun i => (t' i).val).det = _; rw [det_diagonal]
  rw [mul_one, Units.val_mul, det_mul, det_uni y' hy', one_mul, h2, modulus_prod₅]

theorem gl_det_ne_zero {k : ℕ} (h : GL (Fin k) 𝕜) : h.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero

theorem eφ (f : GL (Fin (n + 1)) 𝕜 → ℂ) (g' : GL (Fin (n + 1)) 𝕜) (h : GL (Fin n) 𝕜) :
    ‖JacquetFunctionals.res (fun x => f (x * ((sg (n + 1) * ur (0 : Fin n → 𝕜))⁻¹ * g'))) 0 h‖ = md h.val.det ^ (-(1 / 2) : ℝ) * ‖f (up (Nat.le_succ n) h * g')‖ := by
  unfold JacquetFunctionals.res
  have e1 : up (Nat.le_succ n) h * sg (n + 1) * ur (0 : Fin n → 𝕜) * ((sg (n + 1) * ur (0 : Fin n → 𝕜))⁻¹ * g') = up (Nat.le_succ n) h * g' := by group
  have e2 : ((-1 / 2 : ℂ)).re = (-(1 / 2) : ℝ) := by norm_num
  rw [norm_mul, norm_modulusPow_of_pos _ (modulus_pos_of_nonzero (gl_det_ne_zero h)), mul_comm, e2]
  beta_reduce
  rw [e1]

end GeneralLinearForms.Proofs₂.TorusTranslation
