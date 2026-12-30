import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem differentialSpace_operations_hold (q : ℕ) : FormSectionsMonoMul.{u} q := by
  intro k F _ _ _ _ _ hq _ hF g _ _ _ _ hC
  have hS := hC.2.1 k F hq hF
  refine ⟨?_, ?_, ?_⟩
  · intro E E' hE
    apply Submodule.span_mono
    intro ω hω V t ht
    obtain ⟨h, rfl, hh⟩ := hω V t ht
    refine ⟨h, rfl, hh.trans ?_⟩
    have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
    exact zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (by have := hE V; omega)
  · intro b B E hb ω hω
    rw [hS] at hω ⊢
    intro V t ht
    obtain ⟨h, rfl, hh⟩ := hω V t ht
    have ht0 := Voc_unif_ne_zero V ht
    refine ⟨b * h, by rw [smul_smul], ?_⟩
    rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ ht0, mul_comm]
    exact mul_le_mul' hh (hb V t ht)
  · intro b B E _ hb ω hω
    rw [hS] at hω ⊢
    intro V t ht
    obtain ⟨h, rfl, hh⟩ := hω V t ht
    have ht0 := Voc_unif_ne_zero V ht
    refine ⟨b * h, by rw [smul_smul], ?_⟩
    have e : -((E - B) V) = B V + -(E V) := by rw [Finsupp.sub_apply]; ring
    rw [map_mul, hb V t ht, e, zpow_add₀ ht0]
    exact mul_le_mul' le_rfl hh

end O
end PadicSections
