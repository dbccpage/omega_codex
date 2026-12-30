import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic

namespace Arakelov
open MvPolynomial Finset
variable {F k K σ : Type} [Field F] [PerfectField F] [Field k] [Algebra F k] [Field K] [Algebra F K] [IsAlgClosed K] (alg : Algebra.IsAlgebraic F k)
include alg

theorem sum_eq_zero_of_conj {s : Finset σ} {c : σ → K} {x : σ → k} (ℓ : K →ₗ[F] F) (h : ∀ φ : k →ₐ[F] K, ∑ j ∈ s, c j * φ (x j) = 0) : ∑ j ∈ s, ℓ (c j) • x j = 0 := by
  obtain ⟨L, _, m⟩ : ∃ L : IntermediateField F k, FiniteDimensional F L ∧ ∀ j : s, x j ∈ L :=
    ⟨.adjoin F (.range fun j : s => x j), IntermediateField.finiteDimensional_adjoin fun x _ => (alg.1 x).isIntegral, fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  simp only [← s.sum_coe_sort] at h ⊢
  suffices ∑ j : s, ℓ (c j) • (⟨_, m j⟩ : L) = 0 by simpa using congrArg L.val this
  refine (traceForm_nondegenerate F L).1 _ fun y => ?_
  suffices ∑ j : s, Algebra.trace F L (⟨_, m j⟩ * y) • c j = 0 by
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Algebra.traceForm_apply, smul_eq_mul, mul_comm (ℓ _), map_zero] using congrArg ℓ this
  simp only [Algebra.smul_def, trace_eq_sum_embeddings K, sum_mul]
  refine sum_comm.trans (sum_eq_zero fun φ _ => ?_)
  obtain ⟨φ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := k) φ
  rw [← mul_zero (φ y), ← h φ, mul_sum]
  exact sum_congr rfl fun j _ => show φ (x j * y) * _ = _ by rw [map_mul]; ring

theorem mem_map_of_conj {V : Set (σ → k)} {f : MvPolynomial σ K} (h : ∀ v ∈ V, ∀ φ : k →ₐ[F] K, eval (φ <| v ·) f = 0) :
    f ∈ (vanishingIdeal F V).map (MvPolynomial.map (algebraMap F K)) := by
  classical
  let B := Module.Free.chooseBasis F K
  have e : f = ∑ i ∈ f.support.biUnion fun m => (B.repr (f.coeff m)).support, B i • MvPolynomial.map (algebraMap F K) (∑ m ∈ f.support, monomial m (B.repr (f.coeff m) i)) := by
    simp only [map_sum, smul_sum, map_monomial, smul_monomial]
    refine f.as_sum.trans (.trans (sum_congr rfl fun m k => ?_) sum_comm)
    rw [← map_sum]; congr 1
    exact (B.linearCombination_repr _).symm.trans ((Finsupp.sum_of_support_subset _ (subset_biUnion_of_mem (fun m => (B.repr (f.coeff m)).support) k) _ (by simp)).trans
      (by simp [Algebra.smul_def, mul_comm]))
  refine e ▸ sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.mem_map_of_mem _ fun v m => ?_)
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def]
  exact sum_eq_zero_of_conj alg (B.coord i) fun φ => by simpa [eval_eq, Finsupp.prod] using h v m φ

end Arakelov
