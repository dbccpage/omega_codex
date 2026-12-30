import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.Sesquilinearity
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.Shift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaRationalSeries

theorem evRep {X : Type} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] (lam : W →ₗ[ℂ] ℂ) : ∃ c : X →₀ ℂ, ∀ x : W, lam x = c.sum fun g a => a * x.val g := by
  let ev : X → Module.Dual ℂ W := fun g => (LinearMap.proj g).comp W.subtype
  have h1 : (Submodule.span ℂ (Set.range ev)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext g
    exact hx (ev g) (Submodule.subset_span ⟨g, rfl⟩)
  have h2 : Submodule.span ℂ (Set.range ev) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range ev)), h1, Submodule.dualAnnihilator_bot]
  have h3 : lam ∈ Submodule.span ℂ (Set.range ev) := by rw [h2]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h3
  refine ⟨c, fun x => ?_⟩
  rw [← hc]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

end GeneralLinearForms.Proofs₂.LocalZetaRationalSeries
