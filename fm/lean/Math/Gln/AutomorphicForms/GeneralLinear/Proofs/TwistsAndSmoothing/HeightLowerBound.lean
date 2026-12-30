import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.NormCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Convergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNormFinite
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.EmbeddingContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DetTwistProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.TwistsAndSmoothing

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem prod_le {ι : Type} (s : Finset ι) (x : ι → EE k) :
    ‖∏ i ∈ s, x i‖ ≤ ∏ i ∈ s, max 1 ‖x i‖ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact GeneralLinearForms.Proofs₂.RankinSelbergFieldExtension.norm_one_le (k := k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) ih (norm_nonneg _)
      (zero_le_one.trans (le_max_left _ _)))

theorem det_le (A : Matrix (Fin n) (Fin n) (EE k)) :
    ‖A.det‖ ≤ (n.factorial : ℝ) * (1 + ‖A‖) ^ n := by
  have hp : ∀ σ : Equiv.Perm (Fin n), ‖∏ i, A (σ i) i‖ ≤ (1 + ‖A‖) ^ n := by
    intro σ
    refine (prod_le _ _).trans ?_
    calc ∏ i, max 1 ‖A (σ i) i‖ ≤ ∏ _i : Fin n, (1 + ‖A‖) :=
          Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (le_max_left _ _)) fun i _ =>
            max_le (by linarith [norm_nonneg A]) (by linarith [GeneralLinearForms.Proofs₂.AdelicGroupComponents.entry_le A (σ i) i])
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Matrix.det_apply]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 + ‖A‖) ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h, one_smul]; exact hp σ
        · rw [h, Units.neg_smul, one_smul, norm_neg]; exact hp σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem lnd_jE_eq_log_norm_det (hC : AdelicGLComponentProperties k n) (h : GL (Fin n) (EE k)) :
    lnd (jE h) = Real.log (mixedEmbedding.norm h.val.det) := by
  unfold lnd ln
  have h1 : ∀ v, ‖pv v (GeneralLinearGroup.det (jE h)).val‖ = 1 := fun v => by
    rw [GeneralLinearForms.Proofs₂.LogNormDetLemmas.finiteComponent_det₂, (hC.jE h).2 v]; simp
  rw [finprod_congr h1, finprod_one, mul_one, GeneralLinearForms.Proofs₂.LogNormDetLemmas.infiniteComponent_det₂, (hC.jE h).1]

theorem npos (h : GL (Fin n) (EE k)) : 0 < mixedEmbedding.norm h.val.det := by
  have hu : IsUnit h.val.det := by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.isUnit _
  exact lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (Ne.symm (hu.map mixedEmbedding.norm).ne_zero)

theorem ht0_nonneg (y : GL (Fin n) (EE k)) : 0 ≤ ht0 y := by unfold ht0; positivity

theorem log_le (h : GL (Fin n) (EE k)) :
    Real.log (mixedEmbedding.norm h.val.det) ≤
      Module.finrank ℚ k * (Real.log n.factorial + n * Real.log (1 + ht0 h)) := by
  have hA : ‖h.val‖ ≤ ht0 h := by unfold ht0; linarith [norm_nonneg h.inv]
  have hn : 0 ≤ ht0 h := (norm_nonneg _).trans hA
  have h1 : mixedEmbedding.norm h.val.det ≤ ((n.factorial : ℝ) * (1 + ht0 h) ^ n) ^ Module.finrank ℚ k :=
    (GeneralLinearForms.Proofs₂.IdeleLogNorm.nrm_le _).trans (pow_le_pow_left₀ (norm_nonneg _) ((det_le _).trans (by gcongr)) _)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc _ ≤ Real.log (((n.factorial : ℝ) * (1 + ht0 h) ^ n) ^ Module.finrank ℚ k) := Real.log_le_log (npos h) h1
    _ = _ := by rw [Real.log_pow, Real.log_mul hf.ne' (by positivity), Real.log_pow]

theorem abs_lnd_jE_le (hC : AdelicGLComponentProperties k n) (h : GL (Fin n) (EE k)) :
    |lnd (jE h)| ≤ Module.finrank ℚ k * Real.log n.factorial +
      ((Module.finrank ℚ k * n : ℕ) : ℝ) * Real.log (1 + ht0 h) := by
  have e1 : mixedEmbedding.norm h.val.det * mixedEmbedding.norm (h⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
  have p1 := npos h
  have p2 := npos h⁻¹
  have e2 : Real.log (mixedEmbedding.norm (h⁻¹).val.det) = -Real.log (mixedEmbedding.norm h.val.det) := by
    rw [eq_neg_iff_add_eq_zero, ← Real.log_mul p2.ne' p1.ne', mul_comm, e1, Real.log_one]
  have u1 := log_le h
  have u2 := log_le h⁻¹
  have hnm : ht0 h⁻¹ = ht0 h := by unfold ht0; exact add_comm _ _
  rw [hnm, e2] at u2
  rw [lnd_jE_eq_log_norm_det hC, abs_le]
  push_cast
  constructor <;> nlinarith

theorem ht0_lb (hn : 0 < n) : ∃ c : ℝ, 0 < c ∧ ∀ y : GL (Fin n) (EE k), c ≤ ht0 y := by
  have hne : (1 : Matrix (Fin n) (Fin n) (EE k)) ≠ 0 := by
    intro h
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
  set m := ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ with hm
  have mpos : 0 < m := norm_pos_iff.2 hne
  refine ⟨min 1 m, lt_min one_pos mpos, fun y => ?_⟩
  have hy : m ≤ ‖y.val‖ * ‖y.inv‖ := by
    rw [hm, ← y.val_inv]; exact norm_mul_le _ _
  unfold ht0
  have a0 := norm_nonneg y.val; have b0 := norm_nonneg y.inv
  by_cases h : 1 ≤ ‖y.val‖ + ‖y.inv‖
  · exact (min_le_left _ _).trans h
  · push Not at h
    have : ‖y.val‖ * ‖y.inv‖ ≤ ‖y.val‖ + ‖y.inv‖ := by nlinarith
    exact (min_le_right _ _).trans (hy.trans this)

end GeneralLinearForms.Proofs₂.DetTwistProof
