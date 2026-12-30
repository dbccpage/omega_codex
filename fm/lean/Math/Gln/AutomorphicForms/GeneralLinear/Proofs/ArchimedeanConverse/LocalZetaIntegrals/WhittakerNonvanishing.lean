import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.CentreAndTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem mul_right_mem_inducedSpace {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (y₀ : GL (Fin n) 𝕜) : (fun x => f (x * y₀)) ∈ NormalisedPrincipalSeries L := by
  refine ⟨fun g => ?_, fun y t g hy => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := hf.1 g
    refine ⟨fun x => Φ (Matrix.of x * y₀.val), ?_, fun h => ?_⟩
    · refine h1.comp (ContDiff.contDiffOn ?_) ?_
      · refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
        simp only [Matrix.mul_apply, Matrix.of_apply]
        exact ContDiff.sum fun c _ => (contDiff_apply_apply ℝ 𝕜 a c).mul contDiff_const
      · intro x hx
        show (Matrix.of (Matrix.of x * y₀.val)).det ≠ 0
        have : (Matrix.of (Matrix.of x * y₀.val)) = Matrix.of x * y₀.val := rfl
        rw [this, Matrix.det_mul]
        refine mul_ne_zero hx ?_
        exact (Matrix.isUnit_iff_isUnit_det _).1 y₀.isUnit |>.ne_zero
    · have := h2 (h * y₀)
      simp only [MonoidHom.id_apply] at this ⊢
      rw [mul_assoc, this]; rfl
  · show f (y * dg t * g * y₀) = _ * f (g * y₀)
    rw [mul_assoc]; exact hf.2 y t _ hy

theorem scalarMatrix_eq_diagonal_const (z : 𝕜ˣ) : (blockScalarDiagonal n z : GL (Fin n) 𝕜) = dg fun _ => z := by
  apply Units.ext
  show (diagonal fun a : Fin n => if a.val < n then (z : 𝕜) else 1) = diagonal fun _ => (z : 𝕜)
  congr 1; funext a; simp [a.isLt]

theorem mul_scalarMatrix_comm_field (z : 𝕜ˣ) (x : GL (Fin n) 𝕜) : x * blockScalarDiagonal n z = blockScalarDiagonal n z * x := by
  rw [scalarMatrix_eq_diagonal_const]
  apply Units.ext
  show x.val * (diagonal fun _ => (z : 𝕜)) = (diagonal fun _ => (z : 𝕜)) * x.val
  rw [← Matrix.smul_one_eq_diagonal]; simp

theorem uni_one : Uni (1 : GL (Fin n) 𝕜) := fun a b _ => by simp [Matrix.one_apply]

theorem main : InducedWhittakerFunctionGrowth → WhittakerCentreAndRightTranslates := by
  intro hC n c L hc f hf
  refine ⟨⟨hC n c L hc f hf, fun z => ∏ i : Fin n, ch (L.getD i 0) z * mp z.val (((n : ℂ) - 1) / 2 - i.val), fun z g => ?_⟩, fun x => ⟨mul_right_mem_inducedSpace hf x, fun g => ?_⟩⟩
  · unfold Wf
    have : (fun x : GL (Fin n) ℝ => f (x * (blockScalarDiagonal n z * g))) = (∏ i : Fin n, ch (L.getD i 0) z * mp z.val (((n : ℂ) - 1) / 2 - i.val)) • fun x => f (x * g) := by
      funext x
      have h := hf.2 1 (fun _ => z) (x * g) uni_one
      rw [one_mul, ← scalarMatrix_eq_diagonal_const] at h
      rw [← mul_assoc, mul_scalarMatrix_comm_field, mul_assoc, h]; rfl
    rw [this, map_smul]; rfl
  · unfold Wf
    congr 1; funext y; show f (y * (g * x)) = f (y * g * x); rw [mul_assoc]

end GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing
