import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.GenusBoundByWeights

open Polynomial Matrix

variable {K : Type} [Field K] [Algebra ℤ K] {d : ℕ}

theorem vecMul_aeval_mem_of_invariant (T : Matrix (Fin d) (Fin d) K) (W : Submodule K (Fin d → K))
    (hW : ∀ v ∈ W, v ᵥ* T ∈ W) (q : ℤ[X]) : ∀ v ∈ W, v ᵥ* aeval T q ∈ W := by
  induction q using Polynomial.induction_on with
  | C a =>
    intro v hv
    rw [aeval_C, eq_intCast, vecMul_intCast, op_smul_eq_smul]
    exact W.smul_mem _ hv
  | add f g hf hg =>
    intro v hv
    rw [map_add, vecMul_add]
    exact W.add_mem (hf v hv) (hg v hv)
  | monomial n a h =>
    intro v hv
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← vecMul_vecMul]
    exact hW _ (h v hv)

theorem genusBound_factor (T : Matrix (Fin d) (Fin d) K) (W : Submodule K (Fin d → K))
    (hW : ∀ v ∈ W, v ᵥ* T ∈ W) (R : Finset ℤ) (k : ℤ) (hk : k ∈ R) (w u : Fin d → K) (b : K)
    (hu : u ∈ W) (hw : w ᵥ* T = (k : K) • w + b • u) :
    w ᵥ* aeval T (∏ r ∈ R, (X - C r) : ℤ[X]) ∈ W := by
  rw [← Finset.mul_prod_erase R _ hk, map_mul, ← vecMul_vecMul]
  refine vecMul_aeval_mem_of_invariant T W hW _ _ ?_
  rw [map_sub, aeval_X, aeval_C, eq_intCast, vecMul_sub, vecMul_intCast,
    op_smul_eq_smul, hw, add_sub_cancel_left]
  exact W.smul_mem _ hu

theorem vecMul_aeval_weightPolynomial_mem {m e : ℕ} (T : Matrix (Fin d) (Fin d) K) (y : Fin e → Fin d → K)
    (hy : ∀ t, T *ᵥ y t = y t) (w : Fin m → Fin d → K) (u : Fin d → K) (ks : Fin m → ℤ)
    (b : Fin m → K) (hw : ∀ i, w i ᵥ* T = (ks i : K) • w i + b i • u)
    (hspan : ∀ v : Fin d → K, (∀ t, v ⬝ᵥ y t = 0) →
      ∃ (c : Fin m → K) (a : K), v = ∑ i, c i • w i + a • u)
    (S : Finset ℤ) (hS : ∀ i, ks i ∈ S) (W : Submodule K (Fin d → K))
    (hW : ∀ v ∈ W, v ᵥ* T ∈ W) (hu : u ∈ W) (h0 : ∀ i, ks i = 0 → w i ∈ W) (x : Fin d → K) :
    x ᵥ* aeval T (AbsoluteGrothendieck.SenWeightsSurfaceGroups.fS S) ∈ W := by
  rw [AbsoluteGrothendieck.SenWeightsSurfaceGroups.fS, map_mul, ← vecMul_vecMul, map_sub, aeval_X, map_one, vecMul_sub, vecMul_one]
  obtain ⟨c, a, hca⟩ := hspan (x ᵥ* T - x) (fun t => by
    rw [sub_dotProduct, ← dotProduct_mulVec, hy t, sub_self])
  rw [hca, add_vecMul, sum_vecMul, smul_vecMul]
  refine W.add_mem (W.sum_mem fun i _ => ?_) (W.smul_mem _ (vecMul_aeval_mem_of_invariant T W hW _ _ hu))
  rw [smul_vecMul]
  refine W.smul_mem _ ?_
  by_cases hi : ks i = 0
  · exact vecMul_aeval_mem_of_invariant T W hW _ _ (h0 i hi)
  · exact genusBound_factor T W hW _ (ks i) (Finset.mem_erase.2 ⟨hi, hS i⟩) (w i) u (b i) hu (hw i)

theorem rank_le_one_of_vecMul_mem_span (M : Matrix (Fin d) (Fin d) K) (v0 : Fin d → K)
    (h : ∀ x, x ᵥ* M ∈ Submodule.span K {v0}) : M.rank ≤ 1 := by
  rw [← rank_transpose, Matrix.rank]
  have h1 : LinearMap.range Mᵀ.mulVecLin ≤ Submodule.span K {v0} := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, mulVec_transpose]
    exact h x
  refine (Submodule.finrank_mono h1).trans ?_
  refine (finrank_span_le_card ({v0} : Set (Fin d → K))).trans ?_
  simp

end AbsoluteGrothendieck.SenWeightsSurfaceGroups.GenusBoundByWeights
