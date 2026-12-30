import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.BlockMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningRootMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

variable {K : Type} [Field K] {n : ℕ}

theorem wl_mul_uI_eq_lI_mul_wl {i : ℕ} (hi : i + 1 < n) (z : K) : (wl n * uI (n - 2 - i) z : GL (Fin n) K) = lI i z * wl n := by
  have hi' : n - 2 - i + 1 < n := by omega
  apply Units.ext
  ext a b
  rw [Units.val_mul, Units.val_mul, uI_val_eq_E_upper hi', lI_val_eq_E_lower hi]
  have l1 : ∀ X : Matrix (Fin n) (Fin n) K, ((wl n : GL (Fin n) K).val * X) a b = X (Fin.rev a) b := by
    intro X; simp [wl, mul_apply, one_apply]
  have l2 : ∀ X : Matrix (Fin n) (Fin n) K, (X * (wl n : GL (Fin n) K).val) a b = X a (Fin.rev b) := by
    intro X
    have : ∀ c : Fin n, (Fin.rev c = b) ↔ (c = Fin.rev b) := fun c => Fin.rev_eq_iff
    simp [wl, mul_apply, one_apply, this]
  rw [l1, l2]
  have ha := a.isLt
  have hb := b.isLt
  simp only [E, of_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

theorem main : LocalIntertwining.ReflectionMatrixIdentities := by
  intro K _ n i y z hi hy
  have hpr := fin_mk_ne_mk_succ hi
  refine ⟨fun τ hτ => ?_, wl_mul_uI_eq_lI_mul_wl hi z, fun hw τ hτ => ?_⟩
  · have h1 : (sI i * uI i y : GL (Fin n) K) = uI i y⁻¹ * dg τ * lI i y⁻¹ := by
      apply Units.ext
      simp only [Units.val_mul, simpleReflection_eq_blockEmbedding hi, uI_val_eq_E_upper hi, lI_val_eq_E_lower hi, dg_val_eq_E_diagonal hi τ _ _ hτ, E_mul hpr]
      congr 1
      ext a b; fin_cases a <;> fin_cases b <;> simp [hy]
    refine ⟨h1, ?_⟩
    rw [h1, mul_assoc _ (wl n), wl_mul_uI_eq_lI_mul_wl hi]; simp only [mul_assoc]
  · apply Units.ext
    simp only [Units.val_mul, simpleReflection_eq_blockEmbedding hi, uI_val_eq_E_upper hi, lI_val_eq_E_lower hi, dg_val_eq_E_diagonal hi τ _ _ hτ, E_mul hpr]
    congr 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [div_mul_cancel₀ _ hw, mul_div_cancel₀ _ hw]
    rw [mul_div_assoc', ← one_div, ← add_div, eq_comm, div_eq_one_iff_eq hw]; ring

end GeneralLinearForms.Proofs₂.IntertwiningRootMatrices
