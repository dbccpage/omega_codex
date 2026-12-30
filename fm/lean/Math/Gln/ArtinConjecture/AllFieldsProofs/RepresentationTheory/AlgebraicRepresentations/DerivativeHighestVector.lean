import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.DerivativeDefs
set_option autoImplicit false
noncomputable section
open scoped Classical Topology
open Matrix Filter

namespace ArtinAllFieldsLemmas.InfinitesimalHighestWeight
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosD

variable {n d : ℕ}

theorem one_add_smul_single_blockTriangular (k l : Fin n) (h : k ≤ l) (s : ℂ) :
    (1 + s • Matrix.single k l (1 : ℂ)).BlockTriangular id := by
  intro i j hij
  have hij' : j < i := hij
  have h1 : ¬ (k = i ∧ l = j) := fun e => by
    obtain ⟨rfl, rfl⟩ := e
    exact absurd h (not_le.2 hij')
  simp [Matrix.add_apply, Matrix.one_apply_ne hij'.ne', h1]

theorem one_add_diag (k l : Fin n) (s : ℂ) (i : Fin n) :
    (1 + s • Matrix.single k l (1 : ℂ)) i i = if i = k ∧ i = l then 1 + s else 1 := by
  by_cases h : i = k ∧ i = l
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h1 : ¬ (k = i ∧ l = i) := fun e => h ⟨e.1.symm, e.2.symm⟩
    simp [h1, h]

theorem gE_val (k l : Fin n) (h : k ≤ l) :
    ∀ᶠ s in 𝓝 (0 : ℂ), (gE k l s).val = 1 + s • Matrix.single k l (1 : ℂ) := by
  filter_upwards [eventually_ne_nhds (show (0 : ℂ) ≠ -1 by norm_num)] with s hs
  have hd : IsUnit (1 + s • Matrix.single k l (1 : ℂ)).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular (one_add_smul_single_blockTriangular k l h s)]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [one_add_diag]
    split_ifs
    · intro e
      exact hs (by linear_combination e)
    · exact one_ne_zero
  rw [gE, dif_pos hd]
  rfl

theorem diff_eval {σ : Type} (f : ℂ → σ → ℂ) (hf : ∀ z, DifferentiableAt ℂ (fun s => f s z) 0)
    (P : MvPolynomial σ ℂ) : DifferentiableAt ℂ (fun s => MvPolynomial.eval (f s) P) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p z hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hf z)

theorem diff_xi (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) {N : ℕ}
    (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ)
    (hP : ∀ g i j, ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j))
    (k l : Fin n) (h : k ≤ l) (r c : Fin d) :
    DifferentiableAt ℂ (fun s => ξ (gE k l s) r c) 0 := by
  have hm : ∀ z : Fin n × Fin n,
      DifferentiableAt ℂ (fun s : ℂ => (1 + s • Matrix.single k l (1 : ℂ)) z.1 z.2) 0 := fun z => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h1 : DifferentiableAt ℂ (fun s : ℂ => MvPolynomial.eval
      (fun p : Fin n × Fin n => (1 + s • Matrix.single k l (1 : ℂ)) p.1 p.2) (P r c)) 0 :=
    diff_eval _ hm _
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (1 + s • Matrix.single k l (1 : ℂ)).det ^ N) 0 := by
    refine DifferentiableAt.fun_pow ?_ N
    have e : (fun s : ℂ => (1 + s • Matrix.single k l (1 : ℂ)).det) =
        fun s => ∏ i, (if i = k ∧ i = l then 1 + s else 1) := funext fun s => by
      rw [Matrix.det_of_isUpperTriangular (one_add_smul_single_blockTriangular k l h s)]
      simp only [one_add_diag]
    rw [e]
    refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    split_ifs <;> fun_prop
  have h3 : DifferentiableAt ℂ (fun s : ℂ => MvPolynomial.eval
      (fun p : Fin n × Fin n => (1 + s • Matrix.single k l (1 : ℂ)) p.1 p.2) (P r c) /
      (1 + s • Matrix.single k l (1 : ℂ)).det ^ N) 0 := DifferentiableAt.fun_div h1 h2 (by simp)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [gE_val k l h] with s hs
  have hd : (gE k l s).val.det ≠ 0 := (Matrix.GeneralLinearGroup.det (gE k l s)).ne_zero
  rw [← hs, eq_div_iff (pow_ne_zero _ hd)]
  exact hP _ _ _

theorem dE_apply_highestWeight_eq_smul (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin n → ℤ) {v : Fin d → ℂ}
    (hA : ∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ), ∀ g i j,
      ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j))
    (hv : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ lam i) • v)
    (k l : Fin n) (h : k ≤ l) {w : ℂ → ℂ} {w' : ℂ} (hw : HasDerivAt w w' 0)
    (hprod : ∀ s : ℂ, ∏ i, (if i = k ∧ i = l then 1 + s else 1) ^ lam i = w s) :
    dE ξ k l v = w' • v := by
  obtain ⟨N, P, hP⟩ := hA
  funext r
  have hl : HasDerivAt (fun s => ∑ c, ξ (gE k l s) r c * v c)
      (∑ c, deriv (fun s => ξ (gE k l s) r c) 0 * v c) 0 :=
    HasDerivAt.fun_sum fun c _ => ((diff_xi ξ P hP k l h r c).hasDerivAt).mul_const (v c)
  have e : (fun s => ∑ c, ξ (gE k l s) r c * v c) =ᶠ[𝓝 0] fun s => w s * v r := by
    filter_upwards [gE_val k l h] with s hs
    have hb : (gE k l s).val.BlockTriangular id := by
      rw [hs]
      exact one_add_smul_single_blockTriangular k l h s
    have := congrFun (hv _ hb) r
    rw [hs] at this
    simp only [one_add_diag, hprod] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have hr := (hw.mul_const (v r)).congr_of_eventuallyEq e
  simpa [dE, derivElementaryMatrix, Matrix.mulVec, dotProduct] using hl.unique hr

end ArtinAllFieldsLemmas.InfinitesimalHighestWeight

open ArtinAllFieldsLemmas.InfinitesimalHighestWeight in
theorem ArtinAllFieldsProofs.P3_11.derivativeHighestWeightVector_holds : ArtinAllFieldsProofs.P3_11.DerivativeHighestWeightVector := by
  unfold ArtinAllFieldsProofs.P3_11.DerivativeHighestWeightVector
  intro n d ξ lam hξ
  obtain ⟨hA, -, v, v0, hv⟩ := hξ
  refine ⟨v, v0, fun k => ?_, fun k l hkl => ?_⟩
  · refine dE_apply_highestWeight_eq_smul ξ lam hA hv k k le_rfl (w := fun s => (1 + s) ^ lam k) ?_ fun s => ?_
    · have h1 : HasDerivAt (fun s : ℂ => 1 + s) 1 0 := (hasDerivAt_id 0).const_add 1
      simpa [Function.comp_def] using
        (hasDerivAt_zpow (lam k) ((1 : ℂ) + 0) (Or.inl (by norm_num))).comp 0 h1
    · rw [Finset.prod_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
      simp
  · rw [← zero_smul ℂ v]
    refine dE_apply_highestWeight_eq_smul ξ lam hA hv k l hkl.le (w := fun _ => 1) (hasDerivAt_const 0 1) fun s => ?_
    refine Finset.prod_eq_one fun i _ => ?_
    rw [if_neg fun e => hkl.ne (e.1.symm.trans e.2), _root_.one_zpow]
