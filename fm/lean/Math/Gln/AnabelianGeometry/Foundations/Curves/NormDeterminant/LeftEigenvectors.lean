import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.CommutingMatrices

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

section
variable {ka κ k : Type} [Field ka] [Field κ] [Algebra ka κ] [Field k] [Algebra ka k] {ι : Type} [Fintype ι]
  [DecidableEq ι] (c : Module.Basis ι ka κ)

theorem sum_algHom_mul_leftMulMatrix (σ : κ →ₐ[ka] k) (u : κ) (l : ι) :
    ∑ j, σ (c j) * algebraMap ka k (Algebra.leftMulMatrix c u j l) = σ u * σ (c l) := by
  rw [← map_mul σ]
  conv_rhs => rw [← c.sum_repr (u * c l)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul, map_smul, Algebra.smul_def, mul_comm]

omit [DecidableEq ι] in
theorem eq_zero_of_sum_mul_algHom_basis_eq_zero (s : Finset (κ →ₐ[ka] k)) (v : (κ →ₐ[ka] k) → k)
    (hv : ∀ j, ∑ σ ∈ s, v σ * σ (c j) = 0) : ∀ σ ∈ s, v σ = 0 := by
  have hall : ∀ x : κ, ∑ σ ∈ s, v σ * σ x = 0 := by
    intro x
    conv_lhs => rw [← c.sum_repr x]
    simp only [map_sum, Algebra.smul_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have e1 : ∑ σ ∈ s, v σ * σ (algebraMap ka κ (c.repr x j) * c j) =
        algebraMap ka k (c.repr x j) * ∑ σ ∈ s, v σ * σ (c j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, AlgHom.commutes]; ring
    rw [e1, hv j, mul_zero]
  have hli := linearIndependent_monoidHom κ k
  let g : (κ →ₐ[ka] k) → (κ →* k) := fun σ => σ.toRingHom.toMonoidHom
  have hg : Function.Injective g := fun σ τ h => AlgHom.ext fun x => DFunLike.congr_fun h x
  have := (hli.comp g hg)
  rw [linearIndependent_iff'] at this
  intro σ hσ
  refine this s v ?_ σ hσ
  funext x
  simpa [g] using hall x

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
