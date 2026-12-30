import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Fractions

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.LinearDisjointSpan PadicSections.G.LinearDisjointFractions

theorem placeDivisorFirstStatement_holds : PlaceDivisorFirstStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd L π n a x hx h0
  obtain ⟨-, -, -, -, -, hind, -⟩ := hmd
  obtain ⟨s, hs0, hsp, hsK⟩ := exists_linearIndependent K (C.F₀ : Set C.F)
  have hsΩ := indep_of (C.F₀ : Set C.F) hind s hs0 hsK
  have hF : ∀ f ∈ C.F₀, IsSubfieldCombination L s f := fun f hf =>
    isSubfieldCombination_of_mem_span L s (by rw [hsp]; exact Submodule.subset_span hf)
  have hm : ∀ i j : s, IsSubfieldCombination L s (i.1 * j.1) := fun i j => hF _ (mul_mem (hs0 i.2) (hs0 j.2))
  have h1 : IsSubfieldCombination L s 1 := hF 1 (one_mem _)
  have hle : C.FunctionSubfieldOver L ≤ PadicSections.G.LinearDisjointFractions.Fr L s hm h1 := by
    refine Subfield.closure_le.mpr ?_
    rintro y (hy | ⟨c, hc, rfl⟩)
    · exact mem_of L s hm h1 y (hF y hy)
    · apply mem_of
      rw [Algebra.algebraMap_eq_smul_one]
      exact isSubfieldCombination_smul L s hc h1
  obtain ⟨d, hd, hd0, hdx⟩ := common L s hm h1 x (fun i => hle (hx i))
  have h0' : ∑ i, a i • (d * x i) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => (mul_smul_comm (a i) d (x i)).symm, ← Finset.mul_sum, h0,
      mul_zero]
  have h2 := kl L s hsΩ π a (fun i => d * x i) hdx h0'
  rw [Finset.sum_congr rfl fun i _ => (mul_smul_comm ((π (a i) : L) : Ω) d (x i)).symm,
    ← Finset.mul_sum] at h2
  exact (mul_eq_zero.mp h2).resolve_left hd0

end PadicSections.G.ThetaVarieties
