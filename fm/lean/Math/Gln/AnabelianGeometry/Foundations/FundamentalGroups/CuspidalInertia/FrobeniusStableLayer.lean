import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusFiniteOrbit

noncomputable section

namespace PadicSections
namespace G

open B

theorem frobenius_pow_stabilizes_layer : FrobeniusPowStabilizesLayer := by
  intro k L A _ _ _ _ _ l S hb Q ph hF H hHo
  have hAlg : Algebra.IsAlgebraic L A := hb.2.2.2.1
  haveI : IsGalois L (twT k L A l S) := (galois_towerGroup_isProL k L A l S hb).1
  haveI : FiniteDimensional L (IntermediateField.fixedField H) := finiteDimensional_fixedField_of_isOpen₂ H hHo
  let b := Module.finBasis L (IntermediateField.fixedField H)
  choose per hper1 hperfix using fun i => exists_pow_apply_eq_of_finite_orbit hAlg ph hF.2.2.2.2.1
    ((b i : IntermediateField.fixedField H) : twT k L A l S)
  set M := ∏ i, per i with hMdef
  have hM0 : 0 < M := Finset.prod_pos fun i _ => hper1 i
  have hM : 1 ≤ M := hM0
  have hfixM : ∀ i, (ph ^ M) ((b i : IntermediateField.fixedField H) : twT k L A l S) = b i := by
    intro i
    have h1 : Function.IsPeriodicPt (⇑ph) (per i)
        ((b i : IntermediateField.fixedField H) : twT k L A l S) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← ringEquiv_pow_apply_eq_iterate₄]
      exact hperfix i
    have h2 := h1.trans_dvd (Finset.dvd_prod_of_mem per (Finset.mem_univ i))
    rw [ringEquiv_pow_apply_eq_iterate₄]
    exact h2
  have hfixM' : ∀ i,
      (ph ^ M).symm ((b i : IntermediateField.fixedField H) : twT k L A l S) = b i :=
    fun i => (RingEquiv.symm_apply_eq _).2 (hfixM i).symm
  have hL := pow_maps_base_into_base ph hF.2.1 M
  have hL' := pow_symm_maps_base_into_base ph hF.2.2.1 M
  have key : ∀ z : IntermediateField.fixedField H,
      (ph ^ M) (z : twT k L A l S) ∈ IntermediateField.fixedField H ∧
      (ph ^ M).symm (z : twT k L A l S) ∈ IntermediateField.fixedField H := by
    intro z
    have hz : z ∈ Submodule.span L (Set.range b) := b.mem_span z
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hfixM i, hfixM' i]
      exact ⟨(b i).2, (b i).2⟩
    | zero =>
      simp only [ZeroMemClass.coe_zero, map_zero]
      exact ⟨zero_mem _, zero_mem _⟩
    | add x y _ _ hx hy =>
      simp only [AddMemClass.coe_add, map_add]
      exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
    | smul c x _ hx =>
      have e : ((c • x : IntermediateField.fixedField H) : twT k L A l S) =
          algebraMap L _ c * (x : twT k L A l S) := by
        rw [← Algebra.smul_def]; rfl
      rw [e, map_mul, map_mul]
      obtain ⟨c1, hc1⟩ := hL c
      obtain ⟨c2, hc2⟩ := hL' c
      rw [hc1, hc2]
      exact ⟨mul_mem (IntermediateField.algebraMap_mem _ c1) hx.1,
        mul_mem (IntermediateField.algebraMap_mem _ c2) hx.2⟩
  refine ⟨M, hM, fun y => ⟨fun hy => (key ⟨y, hy⟩).1, fun hy => ?_⟩⟩
  have := (key ⟨_, hy⟩).2
  simp only [RingEquiv.symm_apply_apply] at this
  exact this

end G
end PadicSections

end
