import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.PartialFunctionalSmoothness

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionInStagesFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeviFunctionalBound GeneralLinearForms.Proofs₂.CellWordDerivatives GeneralLinearForms.Proofs₂.JacquetIntegralConvergence

variable {n₁ n₂ : ℕ}

def emb (n₂ : ℕ) (x : Fin n₁ → Fin n₁ → ℝ) : Fin (n₁ + n₂) → Fin (n₁ + n₂) → ℝ := fun a b =>
  (fromBlocks (of x) 0 0 (1 : Matrix (Fin n₂) (Fin n₂) ℝ)) (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)

theorem blockDiag_one_right_val (h : GL (Fin n₁) ℝ) : (bl h (1 : GL (Fin n₂) ℝ)).val = of (emb n₂ h.val) := by
  ext a b
  simp [bl, emb]
  rfl

theorem contDiff_blockEmbedding : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (emb n₂ : (Fin n₁ → Fin n₁ → ℝ) → _) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  unfold emb
  rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b'
  · simp only [fromBlocks_apply₁₁, of_apply]; exact contDiff_apply_apply ℝ ℝ a' b'
  · simp only [fromBlocks_apply₁₂]; exact contDiff_const
  · simp only [fromBlocks_apply₂₁]; exact contDiff_const
  · simp only [fromBlocks_apply₂₂]; exact contDiff_const

theorem emb_det (x : Fin n₁ → Fin n₁ → ℝ) (hx : (of x).det ≠ 0) : (of (emb n₂ x)).det ≠ 0 := by
  have hu : IsUnit (of x) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)
  have := blockDiag_one_right_val (n₂ := n₂) hu.unit
  rw [IsUnit.unit_spec] at this
  have e : of (emb n₂ x) = of (emb n₂ (of x)) := rfl
  rw [e, ← this]
  exact det_ne _

theorem smooth_comp_blockDiag_left (k1 : JacquetFunctionals.St_k1) {Q : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hQ : Sm Q) (g : GL (Fin (n₁ + n₂)) ℝ) :
    Sm fun m : GL (Fin n₁) ℝ => Q (bl m (1 : GL (Fin n₂) ℝ) * g) := by
  intro g₁
  obtain ⟨Φ, h1, h2⟩ := ((k1 ℝ _ Q Q hQ hQ).2.1 g).1 (bl g₁ 1)
  refine ⟨fun x => Φ (emb n₂ x), h1.comp contDiff_blockEmbedding.contDiffOn (fun x hx => emb_det x hx), fun h => ?_⟩
  simp only [MonoidHom.id_apply] at h2 ⊢
  have := h2 (bl h 1)
  rw [blockDiag_mul₃, mul_one, blockDiag_one_right_val] at this
  exact this

theorem mp_log (x : ℝ) (s : ℂ) : mp x s = Complex.exp (s * (Real.log x : ℂ)) := by
  simp only [mp, modulus_real_eq_abs, Real.log_abs]

theorem smooth_modulusPow_det {m : ℕ} (s : ℂ) : Sm fun h : GL (Fin m) ℝ => mp h.val.det s := by
  intro g
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin m → Fin m → ℝ => g.val.det * (of x).det :=
    contDiff_const.mul (contDiff_iff_contDiffAt.2 fun p => CellBlockDeterminant.contDiffAt_det_of_entries (fun q : Fin m → Fin m → ℝ => of q) p fun a b => (contDiff_apply_apply ℝ ℝ a b).contDiffAt)
  refine ⟨fun x => mp (g.val.det * (of x).det) s, ?_, fun h => ?_⟩
  · simp only [mp_log]
    intro x hx
    have hne : g.val.det * (of x).det ≠ 0 := mul_ne_zero (det_ne g) hx
    have l1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin m → Fin m → ℝ => Real.log (g.val.det * (of x).det)) x :=
      ContDiffAt.comp (g := Real.log) x (Real.contDiffAt_log.2 hne) hd.contDiffAt
    have l2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin m → Fin m → ℝ => ((Real.log (g.val.det * (of x).det) : ℝ) : ℂ)) x :=
      ContDiffAt.comp (g := fun r : ℝ => (r : ℂ)) x Complex.ofRealCLM.contDiff.contDiffAt l1
    exact ((contDiffAt_const.mul l2).cexp).contDiffWithinAt
  · simp only [MonoidHom.id_apply, Units.val_mul, Matrix.det_mul]
    rfl

theorem mp_one (s : ℂ) : mp (1 : ℝ) s = 1 := by simp [mp_log]

theorem mp_prod {n : ℕ} (t : Fin n → ℝˣ) (s : ℂ) : mp (∏ i, (t i).val) s = ∏ i, mp (t i).val s := by
  have : ∀ S : Finset (Fin n), mp (∏ i ∈ S, (t i).val) s = ∏ i ∈ S, mp (t i).val s := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [mp_one]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, mp_mul (t a).ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (t i).ne_zero), ih]
  exact this _

theorem mp_det {n : ℕ} (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (m : GL (Fin n) ℝ) (hy : Uni y) (s : ℂ) :
    mp (y * dg t * m).val.det s = (∏ i, mp (t i).val s) * mp m.val.det s := by
  have hd : (dg t).val.det = ∏ i, (t i).val := by simp [dg, det_diagonal]
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, uni_det hy, one_mul, hd,
    mp_mul (Finset.prod_ne_zero_iff.2 fun i _ => (t i).ne_zero) (det_ne m), mp_prod]

end GeneralLinearForms.Proofs₂.InductionInStagesFunctional
