import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace G

theorem coeff_mem_of_forall_eval_mem {σ E K : Type} [Field E] [Infinite E] [Field K] [Algebra E K]
    (V : Submodule E K) (Φ : MvPolynomial σ K)
    (h : ∀ c : σ → E, MvPolynomial.eval (fun i => algebraMap E K (c i)) Φ ∈ V) (μ : σ →₀ ℕ) :
    Φ.coeff μ ∈ V := by
  classical
  by_contra hμ
  have hμs : μ ∈ Φ.support := by
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff]
    intro h0; rw [h0] at hμ; exact hμ V.zero_mem
  obtain ⟨φ, hφ, hV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hμ inferInstance
  have hφV : ∀ v ∈ V, φ v = 0 := fun v hv => by
    have : φ v ∈ V.map φ := Submodule.mem_map_of_mem hv
    rw [hV] at this; exact (Submodule.mem_bot _).1 this
  set ψ : MvPolynomial σ E := ∑ ν ∈ Φ.support, MvPolynomial.monomial ν (φ (Φ.coeff ν)) with hψdef
  have hψ : ∀ c : σ → E, MvPolynomial.eval c ψ =
      φ (MvPolynomial.eval (fun i => algebraMap E K (c i)) Φ) := fun c => by
    rw [hψdef, map_sum, CompatibilityTheory.MvPolynomial.eval_eq, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
    simp only [← map_pow, ← map_prod]
    rw [mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def, mul_comm]
  have hψ0 : ψ = 0 := MvPolynomial.funext fun c => by
    rw [hψ, map_zero]; exact hφV _ (h c)
  have hc : ψ.coeff μ = φ (Φ.coeff μ) := by
    rw [hψdef, CompatibilityTheory.MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single μ (fun b _ hb => by rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg hb])
      (fun h => absurd hμs h), CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl]
  apply hφ
  rw [← hc, hψ0, CompatibilityTheory.MvPolynomial.coeff_zero]

end G
end PadicSections
