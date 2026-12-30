import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.TraceInBasis

noncomputable section

namespace PadicSections
namespace G
namespace RestrictedTraceBaseChange

open Polynomial StableImageTrace BasisTraceComputation

variable {R R' : Type} [CommRing R] [CommRing R']

theorem tr_base (ρ : R →+* R') (Y : Finset R) (Y' : Finset R') (hcard : Y'.card = Y.card)
    (i : A0 R Y →+* A0 R' Y')
    (hiC : ∀ r, i (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R'[X] (A0 R' Y') (C (ρ r)))
    (hiE : i (algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a))) =
      algebraMap R'[X] (A0 R' Y') (X * ∏ a ∈ Y', (X - C a)))
    (hiy : i (yA R Y) = yA R' Y') (N : ℕ) (φ : Module.End R (A0 R Y))
    (φ' : Module.End R' (A0 R' Y')) (hc : ∀ x, φ' (i x) = i (φ x))
    (hφ : ∀ c ∈ PoleOrderFiltrationStep R Y N, φ c ∈ PoleOrderFiltrationStep R Y N) :
    ∃ hφ' : ∀ c ∈ PoleOrderFiltrationStep R' Y' N, φ' c ∈ PoleOrderFiltrationStep R' Y' N,
      ρ (LinearMap.trace R (PoleOrderFiltrationStep R Y N) (φ.restrict hφ)) =
        LinearMap.trace R' (PoleOrderFiltrationStep R' Y' N) (φ'.restrict hφ') := by
  have hwi : i (wi R Y) = wi R' Y' := by
    apply (isUnit_algebraMap_EP R' Y').mul_left_inj.1
    have h1 := congrArg i (wi_mul_algebraMap_X_mul_prod_eq_one R Y)
    rw [map_mul, hiE, map_one] at h1
    exact h1.trans (wi_mul_algebraMap_X_mul_prod_eq_one R' Y').symm
  have hm : N * (Y.card + 2) + 1 = N * (Y'.card + 2) + 1 := by rw [hcard]
  let e := finCongr hm
  have hev : ∀ j, i (ev R Y N j) = ev R' Y' N (e j) := by
    intro j
    simp only [ev, map_mul, map_pow, hwi, hiy]
    rfl
  have hsm : ∀ (r : R) x, i (r • x) = ρ r • i x := by
    intro r x
    rw [BasisTraceComputation.smul_eq, map_mul, hiC, ← BasisTraceComputation.smul_eq]
  have hmem : ∀ j, φ (ev R Y N j) ∈ Submodule.span R (Set.range (ev R Y N)) := by
    intro j
    rw [← poleFiltration_eq_span_range]
    apply hφ
    rw [poleFiltration_eq_span_range]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc' using fun j => (Submodule.mem_span_range_iff_exists_fun R).1 (hmem j)
  have hT : ∀ j, φ (ev R Y N j) = ∑ l, c j l • ev R Y N l := fun j => (hc' j).symm
  let c' : Fin (N * (Y'.card + 2) + 1) → Fin (N * (Y'.card + 2) + 1) → R' :=
    fun j l => ρ (c (e.symm j) (e.symm l))
  have hT' : ∀ j, φ' (ev R' Y' N j) = ∑ l, c' j l • ev R' Y' N l := by
    intro j
    have h1 : ev R' Y' N j = i (ev R Y N (e.symm j)) := by
      rw [hev, Equiv.apply_symm_apply]
    rw [h1, hc, hT, map_sum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsm, hev]
    simp only [c', Equiv.symm_apply_apply]
  have hsp : Submodule.span R' (Set.range (ev R' Y' N)) ≤
      (Submodule.span R' (Set.range (ev R' Y' N))).comap φ' := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hT']
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hφ' : ∀ c ∈ PoleOrderFiltrationStep R' Y' N, φ' c ∈ PoleOrderFiltrationStep R' Y' N := by
    intro x hx
    rw [poleFiltration_eq_span_range] at hx ⊢
    exact hsp hx
  refine ⟨hφ', ?_⟩
  rw [trace_core R Y N φ hφ c hT, trace_core R' Y' N φ' hφ' c' hT', map_sum,
    ← Equiv.sum_comp e.symm]

end RestrictedTraceBaseChange
end G
end PadicSections
