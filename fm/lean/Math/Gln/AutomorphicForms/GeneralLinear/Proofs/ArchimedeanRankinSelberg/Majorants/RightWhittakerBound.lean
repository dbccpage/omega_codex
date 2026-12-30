import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.RightCoordinateBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.LeftWhittakerBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerConvergence.GaugeBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.DeterminantLemmas

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence (mp_norm modulus_det_diagonal_mul_unitary unipotent_one₂)

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.2 h) _

theorem nrm (hr : r < n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (y : GL (Fin n) 𝕜) (z : GL (Fin r) 𝕜) (s : ℂ)
    (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) (t : Fin r → 𝕜) (ht : ∀ i, t i ≠ 0) :
    ‖inI (archZetaIntegrand hr.le (fun g => W (g * y)) (fun g => W' (g * z)) s) o t‖ =
      ‖W (up hr.le (dg (fun i => Units.mk0 _ (ht i))) * up hr.le o * y)‖ * ‖W' (dg (fun i => Units.mk0 _ (ht i)) * o * z)‖ *
        ∏ i : Fin r, md (t i) ^ (s.re - ((n : ℝ) - r) / 2 + (2 * (i.val : ℝ) - r)) := by
  unfold inI
  rw [dif_pos ht]
  unfold archZetaIntegrand
  have hd := modulus_det_diagonal_mul_unitary (fun i => Units.mk0 _ (ht i)) o ho
  simp only [Units.val_mk0] at hd
  have hdp : 0 < md (dg (fun i => Units.mk0 _ (ht i)) * o).val.det := by rw [hd]; exact Finset.prod_pos fun i _ => md_pos (ht i)
  have e2 : ∀ i : Fin r, ‖mp (t i) (2 * i.val - r)‖ = md (t i) ^ (2 * (i.val : ℝ) - r) := fun i => by
    rw [mp_norm _ (md_pos (ht i))]; simp
  have e3 : (s - ((n : ℂ) - r) / 2).re = s.re - ((n : ℝ) - r) / 2 := by
    have : ((n : ℂ) - r) / 2 = ((((n : ℝ) - r) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.sub_re, Complex.ofReal_re]
  beta_reduce
  rw [map_mul, norm_mul, norm_mul, norm_mul, norm_prod, mp_norm _ hdp, hd, e3,
    ← Real.finsetProd_rpow _ _ (fun i _ => (md_pos (ht i)).le), Finset.prod_congr rfl fun i _ => e2 i, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (Real.rpow_add (md_pos (ht i)) _ _).symm

theorem wb (hr : r < n) (W : GL (Fin n) 𝕜 → ℂ) (c : ℕ) (B₀ : ℕ → ℝ) (M : ℕ → ℕ)
    (hG : ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → HasGaugeBound c (fun N => B₀ N * C ^ M N) fun x => W (x * g))
    (y : GL (Fin n) 𝕜) (B : ℝ) (hB : 1 ≤ B) (hy : HasEntriesBoundedBy B y) (Nt : ℕ) (t : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (ho : HasEntriesBoundedBy 1 o) :
    ‖W (up hr.le (dg t) * up hr.le o * y)‖ ≤ B ^ M (r * (2 * c + Nt)) * (|B₀ (r * (2 * c + Nt))| * ((n : ℝ) + 1) ^ M (r * (2 * c + Nt))) *
      ∏ i, (‖(t i).val‖ ^ c)⁻¹ * ((1 + ‖(t i).val‖) ^ Nt)⁻¹ := by
  have h := GeneralLinearForms.Proofs₂.LeftTriangularIntegral.norm_whittaker_upperLeft_diagonal_le hr (fun g => W (g * y)) c (fun N => B₀ N * (((n : ℝ) + 1) * B) ^ M N) M (fun g C hC hg => by
    have h1 := hG (g * y) (((n : ℝ) + 1) * C * B) (by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hC) hB)
      (GeneralLinearForms.Proofs₂.WhittakerTranslation.entryBound_mul₃ g y C B (by linarith) (by linarith) hg hy)
    intro N y' t' o' hy' ho'
    have h2 := h1 N y' t' o' hy' ho'
    simp only [mul_assoc] at h2 ⊢
    refine h2.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, mul_pow]; ring) Nt t o ho
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => by positivity)
  rw [mul_pow]
  calc B₀ (r * (2 * c + Nt)) * (((n : ℝ) + 1) ^ M (r * (2 * c + Nt)) * B ^ M (r * (2 * c + Nt)))
      ≤ |B₀ (r * (2 * c + Nt))| * (((n : ℝ) + 1) ^ M (r * (2 * c + Nt)) * B ^ M (r * (2 * c + Nt))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = _ := by ring

theorem wb' (W' : GL (Fin r) 𝕜 → ℂ) (c : ℕ) (B₁ : ℕ → ℝ) (M : ℕ → ℕ)
    (hG : ∀ (g : GL (Fin r) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → HasGaugeBound c (fun N => B₁ N * C ^ M N) fun x => W' (x * g))
    (z : GL (Fin r) 𝕜) (R : ℝ) (hz : HasEntriesBoundedBy R z) (t : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) :
    ‖W' (dg t * o * z)‖ ≤ |B₁ 0| * (max R 1) ^ M 0 * ∏ i, ((1 + ‖(t i).val‖) ^ 2 * ‖(t i).val‖⁻¹) ^ c := by
  have h := hG z (max R 1) (le_max_right _ _) (fun a b => ⟨(hz a b).1.trans (le_max_left _ _), (hz a b).2.trans (le_max_left _ _)⟩)
    0 1 t o unipotent_one₂ ho
  simp only [pow_zero, ite_self, Finset.prod_const_one, mul_one, one_mul] at h
  have h2 : hgt t ^ c ≤ ∏ i, ((1 + ‖(t i).val‖) ^ 2 * ‖(t i).val‖⁻¹) ^ c := by
    rw [Finset.prod_pow]
    refine pow_le_pow_left₀ (GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence.height_pos₂ t).le ?_ c
    unfold hgt
    exact Finset.prod_le_prod₀ (fun i _ => le_max_of_le_left (norm_nonneg _))
      fun i _ => GeneralLinearForms.Proofs₂.LeftTriangularIntegral.max_inv_le_one_add_sq_mul_inv _ (norm_pos_iff.2 (t i).ne_zero)
  have h3 : 0 ≤ hgt t ^ c := (pow_pos (GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence.height_pos₂ t) c).le
  calc ‖W' (dg t * o * z)‖ ≤ B₁ 0 * max R 1 ^ M 0 * hgt t ^ c := h
    _ ≤ |B₁ 0| * max R 1 ^ M 0 * hgt t ^ c := by gcongr; exact le_abs_self _
    _ ≤ _ := by gcongr

end GeneralLinearForms.Proofs₂.RightMajorant
