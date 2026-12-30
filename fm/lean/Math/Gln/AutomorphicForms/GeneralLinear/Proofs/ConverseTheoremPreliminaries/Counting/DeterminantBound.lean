import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Convergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNormFinite
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConjugateLatticePointBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem prod_le {ι : Type} (s : Finset ι) (x : ι → EE k) :
    ‖∏ i ∈ s, x i‖ ≤ ∏ i ∈ s, max 1 ‖x i‖ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact GeneralLinearForms.Proofs₂.RankinSelbergFieldExtension.norm_one_le (k := k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) ih (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))

theorem det_le (A : Matrix (Fin m) (Fin m) (EE k)) :
    ‖A.det‖ ≤ (m.factorial : ℝ) * (1 + ‖A‖) ^ m := by
  have hp : ∀ σ : Equiv.Perm (Fin m), ‖∏ i, A (σ i) i‖ ≤ (1 + ‖A‖) ^ m := by
    intro σ
    refine (prod_le _ _).trans ?_
    calc ∏ i, max 1 ‖A (σ i) i‖ ≤ ∏ _i : Fin m, (1 + ‖A‖) :=
          Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (le_max_left _ _)) fun i _ =>
            max_le (by linarith [norm_nonneg A]) (by linarith [GeneralLinearForms.Proofs₂.AdelicGroupComponents.entry_le A (σ i) i])
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Matrix.det_apply]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin m), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 + ‖A‖) ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h, one_smul]; exact hp σ
        · rw [h, Units.neg_smul, one_smul, norm_neg]; exact hp σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem logNormDet_archEmbed (hC : AdelicGLComponentProperties k m) (h : GL (Fin m) (EE k)) :
    lnd (jE h) = Real.log (mixedEmbedding.norm h.val.det) := by
  unfold lnd ln
  have h1 : ∀ v, ‖pv v (GeneralLinearGroup.det (jE h)).val‖ = 1 := fun v => by
    rw [GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.localComponent_det₄, (hC.jE h).2 v]; simp
  rw [finprod_congr h1, finprod_one, mul_one, GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.archComponent_det, (hC.jE h).1]

theorem npos (h : GL (Fin m) (EE k)) : 0 < mixedEmbedding.norm h.val.det := by
  have hu : IsUnit h.val.det := by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.isUnit _
  exact lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (Ne.symm (hu.map mixedEmbedding.norm).ne_zero)

theorem log_le (h : GL (Fin m) (EE k)) :
    Real.log (mixedEmbedding.norm h.val.det) ≤
      Module.finrank ℚ k * (Real.log m.factorial + m * Real.log (1 + nm h)) := by
  have hA : ‖h.val‖ ≤ nm h := by unfold nm; linarith [norm_nonneg h.inv]
  have hn : 0 ≤ nm h := (norm_nonneg _).trans hA
  have h1 : mixedEmbedding.norm h.val.det ≤ ((m.factorial : ℝ) * (1 + nm h) ^ m) ^ Module.finrank ℚ k :=
    (GeneralLinearForms.Proofs₂.IdeleLogNorm.nrm_le _).trans (pow_le_pow_left₀ (norm_nonneg _) ((det_le _).trans (by gcongr)) _)
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc _ ≤ Real.log (((m.factorial : ℝ) * (1 + nm h) ^ m) ^ Module.finrank ℚ k) := Real.log_le_log (npos h) h1
    _ = _ := by rw [Real.log_pow, Real.log_mul hf.ne' (by positivity), Real.log_pow]

theorem abs_logNormDet_archEmbed_le (hC : AdelicGLComponentProperties k m) (h : GL (Fin m) (EE k)) :
    |lnd (jE h)| ≤ Module.finrank ℚ k * Real.log m.factorial +
      ((Module.finrank ℚ k * m : ℕ) : ℝ) * Real.log (1 + nm h) := by
  have e1 : mixedEmbedding.norm h.val.det * mixedEmbedding.norm (h⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
  have p1 := npos h
  have p2 := npos h⁻¹
  have e2 : Real.log (mixedEmbedding.norm (h⁻¹).val.det) = -Real.log (mixedEmbedding.norm h.val.det) := by
    rw [eq_neg_iff_add_eq_zero, ← Real.log_mul p2.ne' p1.ne', mul_comm, e1, Real.log_one]
  have u1 := log_le h
  have u2 := log_le h⁻¹
  have hnm : nm h⁻¹ = nm h := by unfold nm; exact add_comm _ _
  rw [hnm, e2] at u2
  rw [logNormDet_archEmbed hC, abs_le]
  push_cast
  constructor <;> nlinarith

end GeneralLinearForms.Proofs₂.ConjugateLatticePointBound
