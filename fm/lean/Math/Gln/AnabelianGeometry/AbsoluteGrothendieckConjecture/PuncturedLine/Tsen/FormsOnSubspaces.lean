import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

namespace AbsoluteGrothendieck.PuncturedLineInertia.TsenTheorem₂
open MvPolynomial
noncomputable section
variable {k M : Type} [Field k] [Field M] [Algebra k M]

theorem exists_mvPolynomial_eval_eq_linearMap_eval {τ : Type} (φ : M →ₗ[k] k) (F : MvPolynomial τ M) :
    ∃ g : MvPolynomial τ k, ∀ c : τ → k, eval c g = φ (eval (fun t : τ => algebraMap k M (c t)) F) := by
  refine ⟨∑ d ∈ F.support, monomial d (φ (coeff d F)), fun c => ?_⟩
  rw [eval_eq (fun t : τ => algebraMap k M (c t)) F, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h : (∏ i ∈ d.support, algebraMap k M (c i) ^ d i) = algebraMap k M (∏ i ∈ d.support, c i ^ d i) := by
    simp
  rw [eval_monomial, h, mul_comm (coeff d F), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem eval_algebraMap_mem_of_mem_coeffsIn {τ : Type} (W : Submodule k M) (F : MvPolynomial τ M) (hF : F ∈ coeffsIn τ W) (c : τ → k) :
    eval (fun t : τ => algebraMap k M (c t)) F ∈ W := by
  rw [eval_eq]
  refine W.sum_mem fun d _ => ?_
  have h : (∏ i ∈ d.support, algebraMap k M (c i) ^ d i) = algebraMap k M (∏ i ∈ d.support, c i ^ d i) := by
    simp
  rw [h, mul_comm, ← Algebra.smul_def]
  exact W.smul_mem _ (hF d)

theorem aeval_mem_coeffsIn_mul_pow {σ τ : Type} (A V : Submodule k M) (e : ℕ) (f : MvPolynomial σ M) (hf : f.IsHomogeneous e)
    (hA : ∀ d : σ →₀ ℕ, coeff d f ∈ A) (L : σ → MvPolynomial τ M) (hL : ∀ j : σ, L j ∈ coeffsIn τ V) :
    aeval L f ∈ coeffsIn τ (A * V ^ e) := by
  classical
  rw [aeval_def, eval₂_eq, coeffsIn_mul]
  refine Submodule.sum_mem _ fun d hd => Submodule.mul_mem_mul ?_ (le_coeffsIn_pow ?_)
  · exact C_mem_coeffsIn.2 (hA d)
  · rw [hf.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
    induction d.support using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact Submodule.one_le.1 le_rfl
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hL a) _) ih

theorem exists_functionals_separating_finite_submodule (W : Submodule k M) [Module.Finite k W] :
    ∃ φ : Fin (Module.finrank k W) → M →ₗ[k] k, ∀ w ∈ W, (∀ a : Fin (Module.finrank k W), φ a w = 0) → w = 0 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := W) (Module.finBasis k W).equivFun.toLinearMap
  refine ⟨fun a => (LinearMap.proj a).comp g, fun w hw h => ?_⟩
  have h1 : g w = 0 := funext h
  have h2 : (Module.finBasis k W).equivFun ⟨w, hw⟩ = 0 := by
    rw [← h1]
    exact (LinearMap.congr_fun hg ⟨w, hw⟩).symm
  simpa using h2

theorem exists_common_zero_of_card_mul_finrank_lt (h0 : TsenBaseNontrivialSolution) [IsAlgClosed k] {ι σ τ : Type} [Fintype ι] [Fintype σ] [Fintype τ] (e : ℕ)
    (f : ι → MvPolynomial σ M) (he : 0 < e) (hf : ∀ i : ι, (f i).IsHomogeneous e) (A : Submodule k M)
    (hA : ∀ (i : ι) (d : σ →₀ ℕ), coeff d (f i) ∈ A) (v : τ → M) (hv : LinearIndependent k v)
    (W : Submodule k M) [Module.Finite k W] (hW : A * Submodule.span k (Set.range v) ^ e ≤ W)
    (hc : Fintype.card ι * Module.finrank k W < Fintype.card σ * Fintype.card τ) :
    ∃ x : σ → M, x ≠ 0 ∧ ∀ i : ι, eval x (f i) = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_functionals_separating_finite_submodule W
  let L : σ → MvPolynomial (σ × τ) M := fun j => ∑ t : τ, C (v t) * X (j, t)
  have hL : ∀ j : σ, L j ∈ coeffsIn (σ × τ) (Submodule.span k (Set.range v)) := fun j =>
    Submodule.sum_mem _ fun t _ => mul_X_mem_coeffsIn.2 (C_mem_coeffsIn.2 (Submodule.subset_span ⟨t, rfl⟩))
  have hE : ∀ (i : ι) (c : σ × τ → k), eval (fun t : σ × τ => algebraMap k M (c t)) (aeval L (f i)) =
      eval (fun j : σ => ∑ t : τ, c (j, t) • v t) (f i) := by
    intro i c
    rw [aeval_def, eval_eval₂]
    have h1 : (eval (fun t : σ × τ => algebraMap k M (c t))).comp (algebraMap M (MvPolynomial (σ × τ) M)) =
        RingHom.id M := by
      ext y; simp
    rw [h1, eval₂_id]
    congr 2
    funext j
    simp [L, Algebra.smul_def, mul_comm]
  choose g hg using fun q : ι × Fin (Module.finrank k W) => exists_mvPolynomial_eval_eq_linearMap_eval (φ q.2) (aeval L (f q.1))
  obtain ⟨c, hc0, hc1⟩ := h0 k (ι × Fin (Module.finrank k W)) (σ × τ) g (by simpa using hc) (fun q => by
    have h1 := hg q 0
    rw [hE] at h1
    have h2 : constantCoeff (f q.1) = 0 := (hf q.1).coeff_eq_zero (by simpa using he.ne)
    simpa [h2] using h1)
  refine ⟨fun j => ∑ t : τ, c (j, t) • v t, fun h => hc0 ?_, fun i => ?_⟩
  · funext q
    exact Fintype.linearIndependent_iff.1 hv (fun t => c (q.1, t)) (congrFun h q.1) q.2
  · rw [← hE]
    refine hφ _ (hW (eval_algebraMap_mem_of_mem_coeffsIn _ _ (aeval_mem_coeffsIn_mul_pow A _ e (f i) (hf i) (hA i) L hL) c)) fun a => ?_
    rw [← hg (i, a)]
    exact hc1 _

end
end AbsoluteGrothendieck.PuncturedLineInertia.TsenTheorem₂
