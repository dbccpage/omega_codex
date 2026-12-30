import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.InvariantBumps
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.BumpFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.SmoothCoefficients

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityBumpFunctions
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.L_j35 GeneralLinearForms.Proofs₂.GammaFactorGrowth

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def N (X : Mx n 𝕜) : ℝ := ∑ a, ∑ b, ‖X a b - (1 : Matrix (Fin n) (Fin n) 𝕜) a b‖ ^ 2

theorem N_tr (Y : Matrix (Fin n) (Fin n) 𝕜) : ((N (Y : Mx n 𝕜) : ℝ) : 𝕜) = trace ((Y - 1) * (Y - 1)ᴴ) := by
  simp only [N, trace, diag_apply, mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, Matrix.sub_apply]
  push_cast
  rfl

theorem N_conj (o x : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) : N ((o * x * o⁻¹).val : Mx n 𝕜) = N (x.val : Mx n 𝕜) := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [N_tr, N_tr]
  have h1 : o⁻¹.val = o.valᴴ := Units.inv_eq_of_mul_eq_one_right ho
  have h2 : o.valᴴ * o.val = 1 := mul_eq_one_comm.1 ho
  have h3 : (o * x * o⁻¹).val - 1 = o.val * (x.val - 1) * o.valᴴ := by
    rw [mul_sub, sub_mul, mul_one, ho, Units.val_mul, Units.val_mul, h1]
  rw [h3, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have h4 : o.val * (x.val - 1) * o.valᴴ * (o.val * ((x.val - 1)ᴴ * o.valᴴ)) = o.val * (((x.val - 1) * (x.val - 1)ᴴ) * o.valᴴ) := by
    simp only [mul_assoc]
    rw [← mul_assoc o.valᴴ o.val, h2, one_mul]
  rw [h4, trace_mul_comm, mul_assoc, h2, mul_one]

theorem contDiff_matrixNormFunction : ContDiff ℝ ∞ (N : Mx n 𝕜 → ℝ) := by
  unfold N
  refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_
  have e : ContDiff ℝ ∞ fun X : Mx n 𝕜 => X a b - (1 : Matrix (Fin n) (Fin n) 𝕜) a b := (contDiff_apply_apply ℝ 𝕜 a b).sub contDiff_const
  simp_rw [RCLike.norm_sq_eq_def]
  exact ((RCLike.reCLM.contDiff.comp e).mul (RCLike.reCLM.contDiff.comp e)).add ((RCLike.imCLM.contDiff.comp e).mul (RCLike.imCLM.contDiff.comp e))

theorem N_ent {X : Mx n 𝕜} {ε : ℝ} (hε : 0 < ε) (h : N X < ε ^ 2) (a b : Fin n) : ‖X a b - (1 : Matrix (Fin n) (Fin n) 𝕜) a b‖ < ε := by
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt ?_ h)
  have s1 := Finset.single_le_sum (f := fun b => ‖X a b - (1 : Matrix (Fin n) (Fin n) 𝕜) a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
  have s2 := Finset.single_le_sum (f := fun a => ∑ b, ‖X a b - (1 : Matrix (Fin n) (Fin n) 𝕜) a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a)
  exact s1.trans s2

def gg (ε : ℝ) (X : Mx n 𝕜) : ℝ := Real.smoothTransition (ε ^ 2 - N X)
def iv (X : Mx n 𝕜) : Mx n 𝕜 := ((of X)⁻¹ : Matrix (Fin n) (Fin n) 𝕜)
def bb (ε : ℝ) (X : Mx n 𝕜) : ℝ := gg ε X * gg ε (iv X)

theorem symmetricBump_val (ε : ℝ) (x : GL (Fin n) 𝕜) : bb ε (x.val : Mx n 𝕜) = gg ε (x.val : Mx n 𝕜) * gg ε (x⁻¹.val : Mx n 𝕜) := by
  unfold bb
  congr 2
  exact (Matrix.coe_units_inv x).symm

theorem main : InvariantBumpExists := by
  intro 𝕜 _ n U hU h1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  set x₁ : Mx n 𝕜 := ((1 : GL (Fin n) 𝕜).val : Mx n 𝕜) with hx₁
  have hu1 : IsUnit (of x₁) := (1 : GL (Fin n) 𝕜).isUnit
  have hnb : uf ⁻¹' U ∩ {x : Mx n 𝕜 | IsUnit (of x)} ∈ 𝓝 x₁ := by
    refine inter_mem ?_ (unit_open.mem_nhds hu1)
    apply (continuousAt_toUnit x₁ hu1).preimage_mem_nhds
    rw [hx₁, toUnit_val_eq_self₂]; exact hU.mem_nhds h1
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnb
  have hsup : ∀ X : Mx n 𝕜, gg ε X ≠ 0 → X ∈ Metric.closedBall x₁ ε := by
    intro X hX
    have hp : N X < ε ^ 2 := by
      by_contra hc
      exact hX (Real.smoothTransition.zero_of_nonpos (by linarith))
    refine (dist_pi_le_iff hε.le).2 fun a => (dist_pi_le_iff hε.le).2 fun b => ?_
    rw [dist_eq_norm]; exact (N_ent hε hp a b).le
  have hts : tsupport (gg ε : Mx n 𝕜 → ℝ) ⊆ Metric.closedBall x₁ ε := closure_minimal hsup Metric.isClosed_closedBall
  have hgc : ContDiff ℝ ∞ (gg ε : Mx n 𝕜 → ℝ) := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_matrixNormFunction)
  have hbc : ContDiff ℝ ∞ (bb ε : Mx n 𝕜 → ℝ) := by
    refine contDiff_iff_contDiffAt.2 fun X => ?_
    by_cases hX : X ∈ tsupport (gg ε : Mx n 𝕜 → ℝ)
    · have hu : IsUnit (of X) := (hball (hts hX)).2
      have hi : ContDiffAt ℝ ∞ (iv : Mx n 𝕜 → Mx n 𝕜) X :=
        contDiffAt_pi.2 fun p => contDiffAt_pi.2 fun q => (GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear.contDiffOn_matrix_inv_entry₂ p q).contDiffAt
          (Filter.mem_of_superset (unit_open.mem_nhds hu) fun z hz => ((Matrix.isUnit_iff_isUnit_det _).1 hz).ne_zero)
      exact hgc.contDiffAt.mul (hgc.contDiffAt.comp X hi)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hX] with z hz
      unfold bb; rw [hz]; simp
  have hs2 : tsupport (fun X : Mx n 𝕜 => (bb ε X : ℂ)) ⊆ Metric.closedBall x₁ ε :=
    closure_minimal (fun X hX => hsup X fun h0 => hX (by simp [bb, h0])) Metric.isClosed_closedBall
  have hg0 : ∀ X : Mx n 𝕜, 0 ≤ gg ε X := fun X => Real.smoothTransition.nonneg _
  have hN1 : N x₁ = 0 := by simp [N, hx₁]
  have hg1 : 0 < gg ε x₁ := Real.smoothTransition.pos_of_pos (by rw [hN1, sub_zero]; exact pow_pos hε 2)
  refine ⟨bb ε, ⟨⟨continuous_ofReal.comp hbc.continuous, (isCompact_closedBall x₁ ε).of_isClosed_subset (isClosed_tsupport _) hs2,
    fun X hX => (hball (hs2 hX)).2⟩, hbc, fun X => mul_nonneg (hg0 _) (hg0 _), ?_, fun x => ?_⟩, fun o x ho => ?_, fun x hx => ?_⟩
  · rw [symmetricBump_val, inv_one]; exact mul_pos hg1 hg1
  · rw [symmetricBump_val, symmetricBump_val, inv_inv, mul_comm]
  · have e : (o * x * o⁻¹)⁻¹ = o * x⁻¹ * o⁻¹ := by group
    rw [symmetricBump_val, symmetricBump_val, e]
    unfold gg
    rw [N_conj o x ho, N_conj o x⁻¹ ho]
  · have h : uf (x.val : Mx n 𝕜) ∈ U := (hball (hsup _ (left_ne_zero_of_mul (symmetricBump_val ε x ▸ hx)))).1
    rwa [toUnit_val_eq_self₂] at h

end GeneralLinearForms.Proofs₂.AdmissibilityBumpFunctions
