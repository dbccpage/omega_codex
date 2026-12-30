import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LevelsAndContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

section gen
variable {K : Type} [NormedField K] {n : ℕ} {J : Subgroup (GL (Fin n) K)} {ν : Measure (GL (Fin n) K)}

theorem nu_left (h : IsHaarProbabilityOn J ν) {y₀ : GL (Fin n) K} (hy : y₀ ∈ J) (f : GL (Fin n) K → ℂ) : ∫ y, f (y₀ * y) ∂ν = ∫ y, f y ∂ν := by
  conv_rhs => rw [← (h.inv y₀ hy).1]
  exact ((Homeomorph.mulLeft y₀).measurableEmbedding.integral_map f).symm

theorem nu_right (h : IsHaarProbabilityOn J ν) {y₀ : GL (Fin n) K} (hy : y₀ ∈ J) (f : GL (Fin n) K → ℂ) : ∫ y, f (y * y₀) ∂ν = ∫ y, f y ∂ν := by
  conv_rhs => rw [← (h.inv y₀ hy).2]
  exact ((Homeomorph.mulRight y₀).measurableEmbedding.integral_map f).symm

theorem nu_ex (h : IsHaarProbabilityOn J ν) (f : GL (Fin n) K → ℂ) (hf : ∫ y, f y ∂ν ≠ 0) : ∃ y ∈ J, f y ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hf (integral_eq_zero_of_ae (h.ae.mono fun y hy => hc y hy))

theorem nu_int (h : IsHaarProbabilityOn J ν) (hJ : IsCompact (J : Set (GL (Fin n) K))) {f : GL (Fin n) K → ℂ} (hf : Continuous f) : Integrable f ν := by
  have := h.prob
  obtain ⟨C, hC⟩ := hJ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (h.ae.mono fun y hy => hC y hy)
end gen

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ}

theorem unipotentCharacter_one (hm : St_mat) {c : k} {ρ : ℝ} (h : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ) :
    psN (n := n) v c 1 = 1 := by
  have := unipotentCharacter_mul₂ (n := n) hm h (U_one (hm _ n)) (U_one (hm _ n))
  rw [mul_one] at this
  exact (mul_eq_left₀ (unipotentCharacter_ne_zero c 1)).1 this.symm

theorem conj_unipotentCharacter_inv (hm : St_mat) {c : k} {ρ : ℝ} (h : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ)
    {y : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) : conj (psN v c y⁻¹) = psN v c y := by
  have h1 := unipotentCharacter_mul₂ hm h (U_inv (hm _ n) hy) hy
  rw [inv_mul_cancel, unipotentCharacter_one hm h] at h1
  have h2 := conj_unipotentCharacter_mul_self c y⁻¹
  exact mul_right_cancel₀ (unipotentCharacter_ne_zero c y⁻¹) (by rw [h2, h1, mul_comm])

variable {J : Subgroup (GL (Fin n) (v.adicCompletion k))} {ν : Measure (GL (Fin n) (v.adicCompletion k))}

theorem eN_mul_right_eq_psN_mul (hm : St_mat) {c : k} {ρ : ℝ} (h : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ)
    (hν : IsHaarProbabilityOn J ν) (hU : ∀ y ∈ J, Uni y) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) {y₁ : GL (Fin n) (v.adicCompletion k)} (hy : y₁ ∈ J) :
    eN v c ν F (g * y₁) = psN v c y₁ * eN v c ν F g := by
  unfold eN
  have := nu_left hν hy fun z => F (g * z) * conj (psN v c (y₁⁻¹ * z))
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at this
  rw [this, ← integral_const_mul]
  refine integral_congr_ae (hν.ae.mono fun z hz => ?_)
  beta_reduce
  rw [unipotentCharacter_mul₂ hm h (U_inv (hm _ n) (hU _ hy)) (hU _ hz), map_mul, conj_unipotentCharacter_inv hm h (hU _ hy)]
  ring

theorem unipotentMean_act (hm : St_mat) (hB : AdeleComponentProperties k) {c : k} {ρ : ℝ} (h : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ)
    (hν : IsHaarProbabilityOn J ν) (hU : ∀ y ∈ J, Uni y) (hJ : IsCompact (J : Set (GL (Fin n) (v.adicCompletion k)))) {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Continuous F)
    (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (hs : ∀ y ∈ m.support, y ∈ J) (h1 : (m.sum fun y a => a * psi (algebraMap k _ c * ev v (SymmetricFunctions.sup 0 y))) = 1)
    (g : GL (Fin n) (v.adicCompletion k)) : eN v c ν (act m F) g = eN v c ν F g := by
  unfold eN act
  simp only [Finsupp.sum, Finset.sum_mul]
  rw [integral_finsetSum]
  · have key : ∀ y' ∈ m.support, ∫ y, m y' * F (g * y * y') * conj (psN v c y) ∂ν = (m y' * psN v c y') * ∫ y, F (g * y) * conj (psN v c y) ∂ν := by
      intro y' hy'
      have := nu_right hν (hs y' hy') fun z => m y' * F (g * z) * conj (psN v c (z * y'⁻¹))
      simp only [mul_inv_cancel_right, ← mul_assoc] at this
      rw [this, ← integral_const_mul]
      refine integral_congr_ae (hν.ae.mono fun z hz => ?_)
      beta_reduce
      rw [unipotentCharacter_mul₂ hm h (hU _ hz) (U_inv (hm _ n) (hU _ (hs y' hy'))), map_mul, conj_unipotentCharacter_inv hm h (hU _ (hs y' hy'))]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul]
    have : ∑ y' ∈ m.support, m y' * psN v c y' = 1 := h1
    rw [this, one_mul]
  · intro y' _
    refine nu_int hν hJ ?_
    exact (continuous_const.mul (hF.comp ((continuous_const.mul continuous_id).mul continuous_const))).mul (Complex.continuous_conj.comp (continuous_unipotentCharacter₂ h))

theorem unipotentMean_unipotent_mul {c : k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : ∀ y g, Uni y → F (y * g) = F g) (y g : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) :
    eN v c ν F (y * g) = eN v c ν F g := by
  unfold eN
  simp only [mul_assoc, hF y _ hy]

def eB (i : ℕ) : Fin i ≃ Blk (i + 1) 1 := Equiv.ofBijective (fun s => ⟨(eC i 1 (Sum.inl 0), eC i 1 (Sum.inr s)), by simp [val_eC_inl, val_eC_inr]⟩)
  ⟨fun s s' e => by simpa using congrArg (fun p : Blk (i + 1) 1 => p.1.2) e, fun p => by obtain ⟨s, hs⟩ := blk_ex p; exact ⟨s, hs.symm⟩⟩

theorem sh_eq {R : Type} [CommRing R] (a : GL (Fin i) R) (x : Blk (i + 1) 1 → R) : sh a x = (a.valᵀ.submatrix (eB i).symm (eB i).symm) *ᵥ x := by
  funext p
  obtain ⟨s₀, rfl⟩ := (eB i).surjective p
  have e1 : sh a x (eB i s₀) = xm (sh a x) 0 s₀ := rfl
  rw [e1, sh, xm_mx_cancel, Matrix.mul_apply, mulVec, dotProduct, ← Equiv.sum_comp (eB i)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [submatrix_apply, Equiv.symm_apply_apply, transpose_apply]
  rw [mul_comm]; rfl

theorem shear (hm : St_mat) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k))
    (hl : ∀ (ι : Type) [Fintype ι] (g : Matrix ι ι (v.adicCompletion k)), g.det ≠ 0 →
      (Measure.pi fun _ : ι => μ).map (g *ᵥ ·) = ENNReal.ofReal ‖g.det‖⁻¹ • Measure.pi fun _ => μ)
    {a : GL (Fin i) (v.adicCompletion k)} (ha : Uni a) {Ξ : (Blk (i + 1) 1 → v.adicCompletion k) → ℂ} (hΞ : Continuous Ξ) :
    ∫ x, Ξ (sh a x) ∂(Measure.pi fun _ => μ) = ∫ x, Ξ x ∂(Measure.pi fun _ => μ) := by
  have hd : ∀ inst : DecidableEq (Blk (i + 1) 1), @Matrix.det _ inst _ _ _ (a.valᵀ.submatrix (eB i).symm (eB i).symm) = 1 := by
    intro inst
    rw [det_submatrix_equiv_self, det_transpose]
    exact congrArg Units.val (((hm _ i).z0 a).2.2.2.2.2.2 ha)
  have := hl _ (a.valᵀ.submatrix (eB i).symm (eB i).symm) (by rw [hd]; exact one_ne_zero)
  rw [hd] at this
  simp only [norm_one, inv_one, ENNReal.ofReal_one, one_smul] at this
  conv_rhs => rw [← this]
  rw [integral_map]
  · simp only [sh_eq]
  · exact (Continuous.matrix_mulVec continuous_const continuous_id).measurable.aemeasurable
  · exact hΞ.aestronglyMeasurable

end GeneralLinearForms.Proofs₂.BigCellSupportInduction
