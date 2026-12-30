import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.TranslateSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ}

variable (μ) in
def MatrixConvolution₂ (f : GL (Fin n) K → ℂ) (φ : Mx n K → ℂ) (g : GL (Fin n) K) : ℂ :=
  ∫ x, ex0 (fun y => f (g * y)) x * φ x ∂muM μ n n

def TA (A : Matrix (Fin n) (Fin n) K) (x : Mx n K) : Mx n K := of.symm (A * of x)

theorem continuous_TA (A : Matrix (Fin n) (Fin n) K) : Continuous (TA A) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [TA, Matrix.of_symm_apply, Matrix.mul_apply, Matrix.of_apply]
  exact continuous_finset_sum _ fun c _ => continuous_const.mul ((continuous_apply b).comp (continuous_apply c))

theorem TA_inv_TA_cancel (κ : GL (Fin n) K) (x : Mx n K) : TA (κ⁻¹ : GL (Fin n) K).val (TA κ.val x) = x := by
  simp only [TA, Equiv.apply_symm_apply, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]; rfl

theorem TA_TA_inv_cancel (κ : GL (Fin n) K) (x : Mx n K) : TA κ.val (TA (κ⁻¹ : GL (Fin n) K).val x) = x := by
  simp only [TA, Equiv.apply_symm_apply, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]; rfl

def eT (κ : GL (Fin n) K) : Mx n K ≃ᵐ Mx n K where
  toFun := TA κ.val
  invFun := TA (κ⁻¹ : GL (Fin n) K).val
  left_inv := TA_inv_TA_cancel κ
  right_inv := TA_TA_inv_cancel κ
  measurable_toFun := (continuous_TA _).measurable
  measurable_invFun := (continuous_TA _).measurable

theorem int_left (hlin : St_lin) (hL : Lc μ Kp Ts) (κ : GL (Fin n) K) (hdet : ‖κ.val.det‖ = 1) (H : Mx n K → ℂ) :
    ∫ x, H (TA κ.val x) ∂muM μ n n = ∫ x, H x ∂muM μ n n := by
  have hmap := (((hlin K μ Kp Ts hL).2 n n).2.2.1 κ)
  rw [hdet, inv_one, one_pow, ENNReal.ofReal_one, one_smul] at hmap
  have := integral_map_equiv (eT κ) H (μ := muM μ n n)
  rw [show ((eT κ : Mx n K → Mx n K)) = fun x => of.symm (κ.val * of x) from rfl, hmap] at this
  exact this.symm

theorem ex0_comp_mul_left (f : GL (Fin n) K → ℂ) (κ : GL (Fin n) K) (x : Mx n K) :
    ex0 (fun y => f (κ * y)) x = ex0 f (TA κ.val x) := by
  unfold ex0
  by_cases h : IsUnit (of x)
  · have h' : IsUnit (of (TA κ.val x)) := by
      simp only [TA, Equiv.apply_symm_apply]; exact κ.isUnit.mul h
    rw [dif_pos h, dif_pos h']
    show f (κ * h.unit) = f h'.unit
    congr 1
    ext : 1
    simp [TA]
  · have h' : ¬ IsUnit (of (TA κ.val x)) := by
      intro h2
      apply h
      have e : of x = (κ⁻¹ : GL (Fin n) K).val * of (TA κ.val x) := by
        simp only [TA, Equiv.apply_symm_apply, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [e]; exact (κ⁻¹).isUnit.mul h2
    rw [dif_neg h, dif_neg h']

theorem Zf_eq_integral_lt_inv (hlin : St_lin) (hL : Lc μ Kp Ts) (f : GL (Fin n) K → ℂ) (φ : Mx n K → ℂ) (κ : GL (Fin n) K) (hκ : κ ∈ Kp n) :
    MatrixConvolution₂ μ f φ κ = ∫ z, ex0 f z * lt κ⁻¹ φ z ∂muM μ n n := by
  unfold MatrixConvolution₂
  have hdet : ‖κ.val.det‖ = 1 := ((hL.cpt n).2 κ hκ).2.1
  have := int_left hlin hL κ hdet (fun z => ex0 f z * lt κ⁻¹ φ z)
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [ex0_comp_mul_left]
  congr 1
  show φ x = φ (TA (κ⁻¹ : GL (Fin n) K).val (TA κ.val x))
  rw [TA_inv_TA_cancel]

theorem ex0_induced_equivariance (χ : ℕ → Kˣ → ℂ) (f : GL (Fin n) K → ℂ) (hf : Ind χ f) (y : GL (Fin n) K) (t : Fin n → Kˣ) (g : GL (Fin n) K)
    (hy : Uni y) (x : Mx n K) :
    ex0 (fun u => f (y * dg t * g * u)) x = (∏ i : Fin n, χ i (t i) * ((‖(t i : K)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)) *
      ex0 (fun u => f (g * u)) x := by
  unfold ex0
  split_ifs with h
  · show f (y * dg t * g * h.unit) = _ * f (g * h.unit)
    rw [mul_assoc (y * dg t) g, hf y t _ hy]
  · rw [mul_zero]

theorem Ind_Zf_of_Ind (χ : ℕ → Kˣ → ℂ) (f : GL (Fin n) K → ℂ) (hf : Ind χ f) (φ : Mx n K → ℂ) : Ind χ (MatrixConvolution₂ μ f φ) := by
  intro y t g hy
  unfold MatrixConvolution₂
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [ex0_induced_equivariance χ f hf y t g hy, mul_assoc]

theorem Zf_mem_EE (hlin : St_lin) (hL : Lc μ Kp Ts) (χ : ℕ → Kˣ → ℂ) (Ψ : Mx n K → ℂ) (f : GL (Fin n) K → ℂ) (hf : Ind χ f)
    (φ : Mx n K → ℂ) {N : ℕ} (c : Fin N → Kp n → ℂ) (hc : ∀ r, c r ∈ W Kp Ψ) (φr : Fin N → Mx n K → ℂ)
    (hdec : ∀ (κ : Kp n) z, lt κ.1⁻¹ φ z = ∑ r, c r κ * φr r z)
    (hint : ∀ r, Integrable (fun z => ex0 f z * φr r z) (muM μ n n)) : MatrixConvolution₂ μ f φ ∈ InducedTranslateSubspace Kp χ Ψ := by
  refine ⟨Ind_Zf_of_Ind χ f hf φ, ?_⟩
  have e : (fun κ : Kp n => MatrixConvolution₂ μ f φ κ) = ∑ r, (∫ z, ex0 f z * φr r z ∂muM μ n n) • c r := by
    funext κ
    rw [Zf_eq_integral_lt_inv hlin hL f φ κ.1 κ.2, Finset.sum_apply]
    simp only [hdec κ, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    rw [integral_finset_sum _ fun r _ => by
      simpa [mul_left_comm] using (hint r).const_mul (c r κ)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  rw [e]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hc r)

end

end GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
