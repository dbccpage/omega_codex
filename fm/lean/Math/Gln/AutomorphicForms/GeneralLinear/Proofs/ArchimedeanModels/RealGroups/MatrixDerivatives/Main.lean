import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.EntryFunctions

open Filter Complex MeasureTheory Set Matrix
open scoped Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixDerivatives
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exp_entry (X : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : 𝕜) • X)) a b) (X a b) 0 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let L : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜 := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 a b)
  have := L.hasFDerivAt.comp_hasDerivAt 0 h
  have e : (fun t : ℝ => (NormedSpace.exp ((t : 𝕜) • X)) a b) = L ∘ fun u : ℝ => NormedSpace.exp (u • X) := by
    ext t
    rw [← RCLike.real_smul_eq_coe_smul]; rfl
  rw [e]; exact this

def ex (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : GL (Fin n) 𝕜 := (Matrix.isUnit_exp ((t : 𝕜) • X)).unit

theorem ex_zero (X : Matrix (Fin n) (Fin n) 𝕜) : ex X 0 = 1 := by
  apply Units.ext; simp [ex]

theorem ex_deriv (X : Matrix (Fin n) (Fin n) 𝕜) : HasDerivAt (fun t : ℝ => vl (ex X t)) (X : Mx n 𝕜) 0 :=
  hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => exp_entry X a b

theorem lie_eq {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X : Matrix (Fin n) (Fin n) 𝕜) (g : GL (Fin n) 𝕜) :
    lie (MonoidHom.id _) X f g = D (mulL g.val X) (ex0 f) (vl g) := by
  have h1 : HasDerivAt (fun t : ℝ => vl (g * ex X t)) (mulL g.val X) 0 :=
    (mulL g.val).hasFDerivAt.comp_hasDerivAt 0 (ex_deriv X)
  have h2 : DifferentiableAt ℝ (ex0 f) (vl (g * ex X 0)) := dat U_open ((smooth_iff_contDiffOn_extendZero f).1 hf) (mem_U _)
  have h3 := h2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  rw [ex_zero, mul_one] at h3
  have e : (fun t : ℝ => f (g * (MonoidHom.id _) (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) =
      ex0 f ∘ fun t : ℝ => vl (g * ex X t) := by
    ext t; exact (extendZero_apply_toMatrix f _).symm
  rw [lie, e, h3.deriv]; rfl

theorem mul_single (g : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) (c : 𝕜) :
    mulL g (single a b c : Matrix (Fin n) (Fin n) 𝕜) = ∑ k, singleTerm₂ k b (g k a * c) := by
  ext i j
  show (g * single a b c : Matrix (Fin n) (Fin n) 𝕜) i j = (∑ k, singleTerm₂ k b (g k a * c)) i j
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [singleEntry_apply]
  by_cases h : b = j
  · subst h
    simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, Matrix.single_apply, h]

def ll (Φ : Mx n 𝕜 → ℂ) (x : Mx n 𝕜) (k b : Fin n) : 𝕜 →ₗ[ℝ] ℂ :=
  (fderiv ℝ Φ x).toLinearMap ∘ₗ (LinearMap.single ℝ (fun _ : Fin n => Fin n → 𝕜) k) ∘ₗ (LinearMap.single ℝ (fun _ : Fin n => 𝕜) b)

theorem entryDerivMap_apply (Φ : Mx n 𝕜 → ℂ) (x : Mx n 𝕜) (k b : Fin n) (c : 𝕜) : ll Φ x k b c = D (singleTerm₂ k b c) Φ x := rfl

theorem D_sum (Φ : Mx n 𝕜 → ℂ) (x : Mx n 𝕜) (v : Fin n → Mx n 𝕜) : D (∑ k, v k) Φ x = ∑ k, D (v k) Φ x := by
  unfold D; rw [map_sum]

theorem complexField_eq_sum_partialDeriv {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (a b : Fin n) (g : GL (Fin n) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) a b f g = ∑ k, cc (g.val k a) * pd k b f g := by
  rw [elementaryLieDerivative, lie_eq hf, lie_eq hf, mul_single, mul_single, D_sum, D_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hol (ll (ex0 f) (vl g) k b) (g.val k a)
  simp only [entryDerivMap_apply] at this
  rw [mul_one, this, partialDeriv_eq_entryDeriv_extendZero, P, mul_div_assoc]; rfl

theorem main : PartialDerivativeRulesOnGroup := by
  intro 𝕜 _ n f hf
  have h := (smooth_iff_contDiffOn_extendZero f).1 hf
  have pdx : ∀ (k b : Fin n) (f : GL (Fin n) 𝕜 → ℂ), ∀ x ∈ U n 𝕜, ex0 (pd k b f) x = P k b (ex0 f) x :=
    fun k b f => extendZero_eq_of_forall_eq fun g => rfl
  refine ⟨fun k b => smooth_of_contDiffOn (fun g => rfl) (contDiffOn_entryDeriv h k b), ?_, ?_, ?_, fun a b g => complexField_eq_sum_partialDeriv hf a b g,
    fun c => fun _ => ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩⟩
  · intro k b k' b'
    ext g
    rw [partialDeriv_eq_entryDeriv_extendZero, partialDeriv_eq_entryDeriv_extendZero, P_congr (pdx k' b' f) k b (mem_U g), P_congr (pdx k b f) k' b' (mem_U g), P_comm h _ _ _ _ (mem_U g)]
  · intro f' hf'
    have h' := (smooth_iff_contDiffOn_extendZero f').1 hf'
    refine ⟨(smooth_iff_contDiffOn_extendZero _).2 (by rw [extendZero_mul₄]; exact h.mul h'), (smooth_iff_contDiffOn_extendZero _).2 (by rw [extendZero_add₂]; exact h.add h'), fun k b g => ⟨?_, ?_⟩⟩
    · rw [partialDeriv_eq_entryDeriv_extendZero, partialDeriv_eq_entryDeriv_extendZero, partialDeriv_eq_entryDeriv_extendZero, extendZero_mul₄, P_mul h h' k b (mem_U g), extendZero_apply_toMatrix, extendZero_apply_toMatrix]
    · rw [partialDeriv_eq_entryDeriv_extendZero, partialDeriv_eq_entryDeriv_extendZero, partialDeriv_eq_entryDeriv_extendZero, extendZero_add₂, P_add h h' k b (mem_U g)]
  · intro k b
    refine ⟨smooth_of_contDiffOn (Ψ := fun y => co k b y) (fun g => rfl) (co (𝕜 := 𝕜) k b).contDiff.contDiffOn, fun k' b' g => ?_⟩
    rw [partialDeriv_eq_entryDeriv_extendZero]
    exact (P_congr (Ψ := fun y => co k b y) (extendZero_eq_of_forall_eq fun g => rfl) k' b' (mem_U g)).trans (P_co k b k' b' _)

end GeneralLinearForms.Proofs₂.MatrixDerivatives
