import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.NonspecialPoints
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ReductionData

noncomputable section

open Classical

namespace PadicSections.G.Mv.DifferentialKernelMembership

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem valuation_derivation_uniformizer (Δ : CoordinateDerivation₂ C) {V : C.CurvePlace₂} {v : C.F} (hv : IsUnif V v) :
    V.1.valuation (Δ.dr v) = V.1.valuation v ^ (-(Δ.K₀ V)) ∧ Δ.dr v ≠ 0 := by
  have h := Δ.hK V v hv
  refine ⟨h, fun h0 => ?_⟩
  rw [h0, map_zero] at h
  exact zpow_ne_zero _ (Voc_unif_ne_zero V hv) h.symm

theorem div_mem (Δ : CoordinateDerivation₂ C) {V : C.CurvePlace₂} {v : C.F} (hv : IsUnif V v) {h : C.F} (hh : h ∈ Δ.FormsWithBoundedPoles 0) :
    h / Δ.dr v ∈ V.1 := by
  obtain ⟨hd, hd0⟩ := valuation_derivation_uniformizer Δ hv
  have hL := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hh) V v hv
  rw [add_zero] at hL
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, hd]
  have hpos : 0 < V.1.valuation v ^ (-(Δ.K₀ V)) := by
    rw [← hd]; exact zero_lt_iff.2 ((map_ne_zero _).2 hd0)
  exact div_le_one_of_le₀ hL (le_of_lt hpos)

theorem unif_val_eq {V : C.CurvePlace₂} {t v : C.F} (ht : IsUnif V t) (hv : IsUnif V v) :
    V.1.valuation t = V.1.valuation v :=
  le_antisymm (hv.2 t ht.1) (ht.2 v hv.1)

theorem ker_mem (hF : IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (Δ : CoordinateDerivation₂ C) {n : ℕ}
    {E : Fin n → C.CurvePlace₂} (hE : Function.Injective E) {v : C.F} (hvu : ∀ i, IsUnif (E i) v)
    {h : C.F} (hh : h ∈ Δ.FormsWithBoundedPoles 0) (h0 : ∀ j, C.vl (E j) (h / Δ.dr v) = 0) :
    h ∈ LSp (Δ.K₀ - ∑ i, C.pnt (E i)) := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃]
  intro V t ht
  by_cases hV : ∃ j, E j = V
  · obtain ⟨j, rfl⟩ := hV
    have e1 : (Δ.K₀ - ∑ i, C.pnt (E i)) (E j) = Δ.K₀ (E j) - 1 := by
      rw [Finsupp.sub_apply, sum_pnt_apply_eq_one hE]
    rw [e1, unif_val_eq ht (hvu j)]
    have hm := div_mem Δ (hvu j) hh
    have hs := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ (E j) hm
    rw [h0 j, map_zero, sub_zero] at hs
    have h1 := (hvu j).2 _ hs
    obtain ⟨hd, hd0⟩ := valuation_derivation_uniformizer Δ (hvu j)
    have e2 : h = h / Δ.dr v * Δ.dr v := by field_simp
    rw [e2, map_mul, hd]
    have e3 : (-(Δ.K₀ (E j) - 1) : ℤ) = 1 + (-(Δ.K₀ (E j))) := by ring
    rw [e3, zpow_add₀ (Voc_unif_ne_zero _ (hvu j)), zpow_one]
    exact mul_le_mul_left h1 _
  · push Not at hV
    have e1 : (Δ.K₀ - ∑ i, C.pnt (E i)) V = Δ.K₀ V := by
      rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_zero (fun i _ => by rw [pointDivisor_apply, if_neg (hV i)]), sub_zero]
    rw [e1]
    have hL := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hh) V t ht
    rwa [add_zero] at hL

end

end PadicSections.G.Mv.DifferentialKernelMembership
