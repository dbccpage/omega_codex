import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Kernels.IwasawaLemmas

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaMeasureInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem isCompact_entryBounded (C : ℝ) : IsCompact {x : GL (Fin n) 𝕜 | HasEntriesBoundedBy C x} := by
  have hK : IsCompact {M : Matrix (Fin n) (Fin n) 𝕜 | ∀ a b, ‖M a b‖ ≤ C} := by
    have h0 : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : 𝕜) C) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have h00 : IsCompact {M : Fin n → Fin n → 𝕜 | ∀ a b, ‖M a b‖ ≤ C} := by
      convert h0 using 1
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, mem_closedBall_zero_iff]
    exact h00
  have h2 := hK.prod (hK.image MulOpposite.continuous_op)
  have h3 := Units.isClosedEmbedding_embedProduct.isCompact_preimage h2
  convert h3 using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod, Set.mem_image,
    MulOpposite.op_inj, exists_eq_right, HasEntriesBoundedBy]
  exact ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩

def DiagonalModulus (p : GL (Fin n) 𝕜) : ℝ := cR fun i => p.val i i

theorem mul_diagonalUnit_apply (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (a b : Fin n) : (y * dg t).val a b = y.val a b * (t b).val := by
  show (y.val * diagonal fun i => (t i).val) a b = _
  rw [mul_diagonal]

theorem upperTriangular_unipotent_mul_diagonal {y : GL (Fin n) 𝕜} (t : Fin n → 𝕜ˣ) (hy : Uni y) : IsUpperTriangularGL (y * dg t) ∧ ∀ i, (y * dg t).val i i = (t i).val := by
  refine ⟨fun a b h => ?_, fun i => ?_⟩
  · rw [mul_diagonalUnit_apply, hy a b h.le, if_neg h.ne', zero_mul]
  · rw [mul_diagonalUnit_apply, hy i i le_rfl, if_pos rfl, one_mul]

theorem exists_unipotent_mul_diagonal_of_upperTriangular {p : GL (Fin n) 𝕜} (hp : IsUpperTriangularGL p) : ∃ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y ∧ p = y * dg t ∧ ∀ i, (t i).val = p.val i i := by
  let t : Fin n → 𝕜ˣ := fun i => Units.mk0 _ (upperTriangular_diag_ne_zero hp i)
  refine ⟨p * dg t⁻¹, t, fun a b h => ?_, ?_, fun i => rfl⟩
  · rw [mul_diagonalUnit_apply]
    rcases h.lt_or_eq with h | h
    · rw [hp a b h, zero_mul, if_neg h.ne']
    · subst h
      rw [if_pos rfl]
      show p.val b b * ((Units.mk0 _ (upperTriangular_diag_ne_zero hp b))⁻¹ : 𝕜ˣ).val = 1
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv_cancel₀ (upperTriangular_diag_ne_zero hp b)]
  · have : dg t⁻¹ * dg t = (1 : GL (Fin n) 𝕜) := by
      apply Units.ext
      show (diagonal fun i => ((t⁻¹) i).val) * (diagonal fun i => (t i).val) = 1
      rw [diagonal_mul_diagonal]
      simp
    rw [mul_assoc, this, mul_one]

theorem fac {x : ℝ} (hx : 0 < x) (i n : ℕ) :
    cexp (((n : ℂ) - 1 - 2 * (i : ℂ)) * (Real.log x : ℂ)) = (((x ^ (2 * (i : ℝ) - n))⁻¹ * x⁻¹ : ℝ) : ℂ) := by
  have h1 : x⁻¹ = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx]
  rw [Real.rpow_def_of_pos hx, ← Real.exp_neg, h1, ← Real.exp_add, Complex.ofReal_exp]
  congr 1; push_cast; ring

theorem delta_eq (t : Fin n → 𝕜ˣ) : (∏ i : Fin n, mp (t i).val ((n : ℂ) - 1 - 2 * i.val)) = ((cR fun i => (t i).val : ℝ) : ℂ) := by
  unfold BorelSubgroupHaarMeasure.cR wr
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold mp
  exact fac (md_pos (t i).ne_zero) i.val n

theorem realConstant_pos {d : Fin n → 𝕜} (hd : ∀ i, d i ≠ 0) : 0 < cR d :=
  mul_pos (inv_pos.2 (wr_pos_of_ne_zero hd)) (Finset.prod_pos fun i _ => inv_pos.2 (md_pos (hd i)))

theorem inv_wr_eq_wr_inv (t : Fin n → 𝕜) (ht : ∀ i, t i ≠ 0) : (wr t)⁻¹ = wr fun i => (t i)⁻¹ := by
  have h := torusWeight_mul (fun i => (t i)⁻¹) t
  have h1 : wr (fun i => (t i)⁻¹ * t i) = 1 := by
    unfold wr
    refine Finset.prod_eq_one fun i _ => ?_
    show md ((t i)⁻¹ * t i) ^ (2 * ((i.val : ℕ) : ℝ) - n) = 1
    rw [inv_mul_cancel₀ (ht i)]
    simp [md]
  rw [h1] at h
  exact inv_eq_of_mul_eq_one_left h.symm

theorem exists_bound_cR (A : ℝ) (hA : 1 ≤ A) : ∃ M : ℝ, ∀ t : Fin n → 𝕜, (∀ i, t i ≠ 0) → (∀ i, ‖t i‖ ≤ A ∧ ‖t i‖⁻¹ ≤ A) → cR t ≤ M := by
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  obtain ⟨C1, hC1⟩ := exists_wr_le_of_norm_bounds (𝕜 := 𝕜) (n := n) (M := A) (inv_pos.2 hA0)
  refine ⟨C1 * ∏ _i : Fin n, A ^ dd 𝕜, fun t ht hb => ?_⟩
  unfold BorelSubgroupHaarMeasure.cR
  rw [inv_wr_eq_wr_inv t ht]
  have h1 : wr (fun i => (t i)⁻¹) ≤ C1 := hC1 _ fun i => by
    rw [norm_inv]
    exact ⟨inv_anti₀ (norm_pos_iff.2 (ht i)) (hb i).1, (hb i).2⟩
  have h2 : ∏ i, (md (t i))⁻¹ ≤ ∏ _i : Fin n, A ^ dd 𝕜 := by
    refine Finset.prod_le_prod₀ (fun i _ => inv_nonneg.2 (modulus_nonneg₅ _)) fun i _ => ?_
    unfold md
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (hb i).2 _
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => inv_nonneg.2 (modulus_nonneg₅ _)) ((wr_pos_of_ne_zero fun i => inv_ne_zero (ht i)).le.trans h1)

end GeneralLinearForms.Proofs₂.IwasawaMeasureInvariance
