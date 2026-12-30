import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinRatio
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.FubiniOneSide
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.ContinuityAndGrowth

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜]

open GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth

lemma conv {A s yn B C1 : ℝ} {N M1 M : ℕ} (hM : M1 ≤ M) (hA : 0 ≤ A) (hB : 1 ≤ B) (hy0 : 0 ≤ yn) (hy : yn ≤ s)
    (h : A * (1 + s) ^ N ≤ C1 * B ^ M1) : A * (1 + yn) ^ N ≤ |C1| * B ^ M := by
  calc A * (1 + yn) ^ N ≤ A * (1 + s) ^ N := by gcongr
    _ ≤ C1 * B ^ M1 := h
    _ ≤ |C1| * B ^ M1 := by gcongr; exact le_abs_self _
    _ ≤ |C1| * B ^ M := by gcongr

lemma entriesBounded_groupNorm {n : ℕ} (x : GL (Fin n) 𝕜) : HasEntriesBoundedBy (ArchimedeanParameters.bn x) x := by
  intro a b
  have h1 : ‖x.val a b‖ + ‖x.inv a b‖ ≤ ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) :=
    Finset.single_le_sum (f := fun b => ‖x.val a b‖ + ‖x.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
  have h2 : ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) :=
    Finset.single_le_sum (f := fun a => ∑ b, (‖x.val a b‖ + ‖x.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a)
  unfold ArchimedeanParameters.bn
  constructor <;> linarith [norm_nonneg (x.val a b), norm_nonneg (x.inv a b)]

lemma one_le_max_norm_norm_inv {t : 𝕜} (h : t ≠ 0) : 1 ≤ max ‖t‖ ‖t‖⁻¹ := by
  have hr : 0 < ‖t‖ := norm_pos_iff.2 h
  rcases le_total ‖t‖ 1 with h1 | h1
  · exact le_max_of_le_right ((one_le_inv₀ hr).2 h1)
  · exact le_max_of_le_left h1

lemma bd {n j : ℕ} {W : GL (Fin n) 𝕜 → ℂ} {N M1 M : ℕ} {C1 : ℝ} (hM : M1 ≤ M)
    (hd : ∀ (g X : GL (Fin n) 𝕜) (R : ℝ), 1 ≤ R → HasEntriesBoundedBy R g → IsLowerTriangularBlockSum X →
      ‖W (X * g)‖ * (1 + ‖(fun a b => X.val a b : Mx n 𝕜)‖) ^ N ≤ C1 * (R * ∏ i, max ‖X.val i i‖ ‖X.val i i‖⁻¹) ^ M1)
    (A : 𝕜 × (Fin j → 𝕜) → Mx n 𝕜) (q : 𝕜 × (Fin j → 𝕜)) (hq : q.1 ≠ 0) (hu : IsUnit (of (A q)))
    (hp : ∏ i, max ‖A q i i‖ ‖A q i i‖⁻¹ = max ‖q.1‖ ‖q.1‖⁻¹) (hl : IsLowerTriangularBlockSum (gm (A q)))
    (hn : ‖q‖ ≤ ‖(fun a b => (gm (A q) : GL (Fin n) 𝕜).val a b : Mx n 𝕜)‖) (g : GL (Fin n) 𝕜) (b : ℝ) (hb : 1 ≤ b) (hg : HasEntriesBoundedBy b g) :
    ‖W (gm (A q) * g)‖ * (1 + ‖q.2‖) ^ N ≤ |C1| * (b * max ‖q.1‖ ‖q.1‖⁻¹) ^ M := by
  have h := hd g (gm (A q)) b hb hg hl
  simp_rw [gm_val _ hu] at h
  rw [hp] at h
  have e : (fun a b => (gm (A q) : GL (Fin n) 𝕜).val a b : Mx n 𝕜) = A q := by
    funext a b; exact gm_val _ hu a b
  rw [e] at hn
  refine conv hM (norm_nonneg _) ?_ (norm_nonneg _) ((norm_snd_le q).trans hn) h
  exact one_le_mul_of_one_le_of_one_le hb (one_le_max_norm_norm_inv hq)

def RotatedMatrix {n : ℕ} (p : 𝕜 × (Fin (n - 2 - 0) → 𝕜)) : Mx n 𝕜 := fun a b => Au 0 p (finRotate n a) b

lemma Ap_cont {n : ℕ} : Continuous (RotatedMatrix : _ → Mx n 𝕜) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  unfold RotatedMatrix Au
  split_ifs <;> fun_prop

lemma Ap_val {n : ℕ} (hn : 0 + 2 ≤ n) (p : 𝕜 × (Fin (n - 2 - 0) → 𝕜)) (hp : p.1 ≠ 0) :
    (sg n * uj 0 p.1 p.2 : GL (Fin n) 𝕜).val = of (RotatedMatrix p) := by
  have hv := (isUnit_Av_and_prod_diag_eq 0 hn p hp).1
  have es : (of (RotatedFirstRowMatrix 0 p) : Matrix (Fin n) (Fin n) 𝕜) = (of (Au 0 p)).submatrix (finRotate n) (finRotate n) := rfl
  have hu : IsUnit (of (Au 0 p : Mx n 𝕜)) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hv ⊢
    rwa [es, Matrix.det_submatrix_equiv_self] at hv
  rw [uj_eq_gm_firstRowMatrix]
  show (sg n : GL (Fin n) 𝕜).val * (gm (Au 0 p)).val = _
  rw [gm_val' _ hu]
  show (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (finRotate n) (Equiv.refl _) * _ = _
  rw [pmL]; rfl

end GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
