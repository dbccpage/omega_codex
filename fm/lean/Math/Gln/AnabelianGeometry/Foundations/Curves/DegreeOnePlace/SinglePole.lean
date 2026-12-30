import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.SinglePoleFunction
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.DiscretePlaces.ResidueFieldFinite
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.RegularFunctionsConstant
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.Main

noncomputable section

namespace PadicSections.G.RationalPlaceTable

open PadicSections.B PadicSections.V

theorem exists_single_pole_of_deg_one {L FL : Type} [Field L] [CharZero L] [Field FL] [Algebra L FL]
    (hF : IsFunField L FL) (P : HPlace L FL) (hP : P.deg = 1) :
    ∃ x : FL, (∀ V : HPlace L FL, V ≠ P → x ∈ V.1) ∧ x ∉ P.1 := by
  have hZ : ZeroDivisorDegreeEqFinrank := PadicSections.Y.zeros_total_degree_eq_finrank
  have hR : PlaceResidueFieldFiniteDim := residueField_finiteDimensional_place
  have hC : RegularEverywhereConstant.{0} := regularEverywhereConstant_holds
  classical
  obtain ⟨B, C, n, hB0, hBP, hC0, hn1, hBdeg, hW⟩ := exists_subspace_le_riemannRochSpace_poleDivisor hZ hF P hP
  have hu : ∀ V : HPlace L FL, ∃ t : FL, IsUnif V t := Sec4RUnifB_unif.{0} L FL hF
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (C.deg).toNat + 1 := ⟨_, rfl⟩
  obtain ⟨W, hWfin, hWdim, hWle⟩ := hW r
  let D0 : HDiv L FL := Finsupp.single P ((r : ℤ) + C P)
  let E : HDiv L FL := r • (B - Finsupp.single P 1) + (C - Finsupp.single P (C P))
  have hEV : ∀ V, E V = (r : ℤ) * (B V - Finsupp.single P (1 : ℤ) V) +
      (C V - Finsupp.single P (C P) V) := fun V => by
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, nsmul_eq_mul]
  have hsum : D0 + E = r • B + C := by
    ext V
    rw [Finsupp.add_apply, hEV, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    by_cases hV : V = P
    · rw [hV]
      simp only [D0, Finsupp.single_eq_same, hBP]
      ring
    · simp only [D0, Finsupp.single_apply, Ne.symm hV, if_false]
      ring
  have hE0 : 0 ≤ E := by
    intro V
    rw [hEV]
    by_cases hV : V = P
    · rw [hV]
      simp [hBP]
    · simp only [Finsupp.single_apply, Ne.symm hV, if_false, sub_zero, Finsupp.coe_zero,
        Pi.zero_apply]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 V)) (hC0 V)
  have hdegE : E.deg ≤ (r : ℤ) * ((n : ℤ) - 1) + C.deg := by
    have e1 : E.deg = (r : ℤ) * (B.deg - 1) + (C.deg - C P) := by
      simp only [E]
      rw [divisor_deg_add₁₉, divisor_deg_nsmul₅, divisor_deg_sub₁₅, divisor_deg_sub₁₅,
        divisor_deg_single₁₁, divisor_deg_single₁₁, hP]
      push_cast; ring
    have h1 : (r : ℤ) * (B.deg - 1) ≤ (r : ℤ) * ((n : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h2 := hC0 P
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
    linarith
  have hadd := finrank_inf_riemannRochSpace_add_le hu (hR L FL hF) W D0 E hE0
  rw [hsum, inf_eq_left.mpr hWle, hWdim] at hadd
  have norms_le_uniformBound : 2 ≤ Module.finrank L ↥(W ⊓ LSp D0) := by
    have h3 : C.deg ≤ ((C.deg).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (r : ℤ) = ((C.deg).toNat : ℤ) + 1 := by rw [hr]; push_cast; ring
    push_cast at hadd
    have h5 : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    have : (2 : ℤ) ≤ Module.finrank L ↥(W ⊓ LSp D0) := by nlinarith
    exact_mod_cast this
  by_contra hno
  push Not at hno
  have hsub : W ⊓ LSp D0 ≤ Submodule.span L {(1 : FL)} := by
    intro f hf
    have hfL := inL_of_mem_LSp₂ (Submodule.mem_inf.mp hf).2
    have hreg : ∀ V : HPlace L FL, V ≠ P → f ∈ V.1 := fun V hV => by
      obtain ⟨s, hs⟩ := hu V
      have h := hfL V s hs
      simp only [D0, Finsupp.single_apply, Ne.symm hV, if_false, neg_zero, zpow_zero] at h
      exact (V.1.valuation_le_one_iff _).1 h
    have hall : ∀ V : HPlace L FL, f ∈ V.1 := fun V => by
      by_cases hV : V = P
      · rw [hV]; exact hno f hreg
      · exact hreg V hV
    obtain ⟨c, hc⟩ := hC L FL hF f hall
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩
  have hle := Submodule.finrank_mono hsub
  rw [finrank_span_singleton one_ne_zero] at hle
  omega


end PadicSections.G.RationalPlaceTable
