import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueKernel
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem divisor_deg_eq_sum_of_support_subset (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (X : C.Dv) (s : Finset C.CurvePlace₂)
    (hs : X.support ⊆ s) : B.HDiv.deg X = ∑ V ∈ s, X V := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  unfold B.HDiv.deg
  rw [Finsupp.sum_of_support_subset X hs (fun V n => n * (V.deg : ℤ)) (fun _ _ => zero_mul _)]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [PadicSections.G.K.placesDegreeOneOverAlgClosed_holds Ω C.F hC.1 V]; simp

theorem exists_divisor_bounding_repartition {C : Cv K Ω} (hC : C.IsCurveModel) (D : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F) :
    ∃ D' : C.Dv, D ≤ D' ∧ (∀ V, V ∉ ξ.support → D' V = D V) ∧
      ∀ V, V.1.valuation (ξ V) ≤ V.1.valuation (un C V) ^ (-D' V) := by
  choose! Dv hDv using fun V (hV : V ∈ ξ.support) =>
    PadicSections.G.CapCntZ.div_exists hC.1 (Finsupp.mem_support_iff.1 hV)
  set M : C.CurvePlace₂ → ℤ := fun V => ((Dv V) V).natAbs + (D V).natAbs
  set E' : C.Dv := ∑ V ∈ ξ.support, Finsupp.single V (M V)
  have hE : ∀ V, E' V = if V ∈ ξ.support then M V else 0 := by
    intro V
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have hM : ∀ V, 0 ≤ M V := fun V => by positivity
  refine ⟨D + E', fun V => ?_, fun V hV => ?_, fun V => ?_⟩
  · rw [Finsupp.add_apply, hE]; split_ifs
    · linarith [hM V]
    · simp
  · rw [Finsupp.add_apply, hE, if_neg hV, add_zero]
  · by_cases hV : V ∈ ξ.support
    · have ht := isUnif_chosen_uniformizer hC.1 V
      rw [hDv V hV V _ ht, Finsupp.add_apply, hE, if_pos hV, valuation_uniformizer_zpow_le_zpow_iff ht]
      have h1 : -((Dv V) V) ≤ ((((Dv V) V).natAbs : ℕ) : ℤ) := by
        have := Int.natAbs_abs ((Dv V) V); omega
      have h2 : -(D V) ≤ (((D V).natAbs : ℕ) : ℤ) := by omega
      simp only [M]; omega
    · rw [Finsupp.notMem_support_iff.1 hV, map_zero]; exact zero_le

end

end PadicSections.G.Mv
