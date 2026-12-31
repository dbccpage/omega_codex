import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem single_place_one_apply_nonneg (P V : HPlace k F) : 0 ≤ (Finsupp.single P (1 : ℤ)) V := by
  classical
  rw [Finsupp.single_apply]; split_ifs <;> omega

theorem divisor_deg_add₃ (D E : HDiv k F) : HDiv.deg (D + E) = HDiv.deg D + HDiv.deg E :=
  (degHom k F).map_add D E

theorem divisor_deg_sub₃ (D E : HDiv k F) : HDiv.deg (D - E) = HDiv.deg D - HDiv.deg E :=
  (degHom k F).map_sub D E

theorem divisor_deg_neg₃ (D : HDiv k F) : HDiv.deg (-D) = -HDiv.deg D :=
  (degHom k F).map_neg D

theorem divisor_deg_zero₂ : HDiv.deg (0 : HDiv k F) = 0 := (degHom k F).map_zero

theorem deg_eq_sum_of_place_deg_one₄ (h1 : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) :
    HDiv.deg D = ∑ V ∈ D.support, D V := by
  unfold HDiv.deg Finsupp.sum
  simp [h1]

theorem deg_single_one_of_place_deg_one (h1 : ∀ V : HPlace k F, V.deg = 1) (P : HPlace k F) :
    HDiv.deg (Finsupp.single P (1 : ℤ)) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]
  simp [h1]

theorem deg_nonneg_of_effective (h1 : ∀ V : HPlace k F, V.deg = 1) {D : HDiv k F} (hD : 0 ≤ D) :
    0 ≤ HDiv.deg D := by
  rw [deg_eq_sum_of_place_deg_one₄ h1]
  exact Finset.sum_nonneg fun V _ => hD V

theorem eq_zero_of_effective_of_deg_eq_zero (h1 : ∀ V : HPlace k F, V.deg = 1) {D : HDiv k F} (hD : 0 ≤ D)
    (h0 : HDiv.deg D = 0) : D = 0 := by
  rw [deg_eq_sum_of_place_deg_one₄ h1] at h0
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun V _ => hD V).1 h0
  ext V
  by_cases hV : V ∈ D.support
  · exact h V hV
  · simpa using hV

end


section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_finrank_sub_single_lt (hF : IsFunField k F) (E : HDiv k F) (hfin : FiniteDimensional k (LSp E))
    (hE : LSp E ≠ ⊥) : ∃ P : HPlace k F,
      Module.finrank k (LSp (E - Finsupp.single P 1)) < Module.finrank k (LSp E) := by
  have iB := PadicSections.V.CBaseT_base k F hF
  haveI : Infinite (HPlace k F) := iB.2.2.2.2.1
  obtain ⟨f, hfE, hf0⟩ := (Submodule.ne_bot_iff _).1 hE
  obtain ⟨Df, hDf⟩ := iB.2.2.1 f hf0
  have hle := PadicSections.V.le_of_InL iB.2.1 hDf (PadicSections.V.inL_of_mem_LSp₂ hfE)
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset (Df + E).support
  rw [Finsupp.notMem_support_iff] at hP
  refine ⟨P, Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)⟩
  · exact Submodule.span_mono fun x hx V s hs =>
      (hx V s hs).trans ((PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V hs _ _).2 (by
        have : (Finsupp.single P (1 : ℤ)) V ≥ 0 := single_place_one_apply_nonneg P V
        simp only [Finsupp.coe_sub, Pi.sub_apply]; omega))
  · intro heq
    have hm : f ∈ LSp (E - Finsupp.single P 1) := heq ▸ hfE
    have h2 := PadicSections.V.le_of_InL iB.2.1 hDf (PadicSections.V.inL_of_mem_LSp₂ hm) P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub,
      Pi.sub_apply, Finsupp.single_eq_same] at h2 hP
    omega

theorem exists_effective_riemannRochSpace_sub_eq_bot (hF : IsFunField k F) (hfin : ∀ D : HDiv k F, FiniteDimensional k (LSp D)) :
    ∀ n : ℕ, ∀ E : HDiv k F, Module.finrank k (LSp E) ≤ n →
      ∃ D0 : HDiv k F, 0 ≤ D0 ∧ HDiv.deg D0 = n ∧ LSp (E - D0) = ⊥ := by
  have iB := PadicSections.V.CBaseT_base k F hF
  haveI : Infinite (HPlace k F) := iB.2.2.2.2.1
  have h1 := iB.2.2.2.2.2.1
  intro n
  induction n with
  | zero =>
    intro E hE
    haveI := hfin E
    refine ⟨0, le_rfl, divisor_deg_zero₂, ?_⟩
    rw [sub_zero]
    exact Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hE)
  | succ n ih =>
    intro E hE
    obtain ⟨P, hP⟩ : ∃ P : HPlace k F,
        Module.finrank k (LSp (E - Finsupp.single P 1)) ≤ n := by
      by_cases hb : LSp E = ⊥
      · obtain ⟨P⟩ := (inferInstance : Nonempty (HPlace k F))
        refine ⟨P, ?_⟩
        haveI := hfin E
        have : LSp (E - Finsupp.single P 1) ≤ LSp E := by
          rw [hb]
          intro x hx
          have h0 : x ∈ LSp E := Submodule.span_mono (fun y hy V s hs =>
            (hy V s hs).trans ((PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V hs _ _).2 (by
              have : (Finsupp.single P (1 : ℤ)) V ≥ 0 := single_place_one_apply_nonneg P V
              simp only [Finsupp.coe_sub, Pi.sub_apply]; omega))) hx
          rw [hb] at h0; exact h0
        have h3 := Submodule.finrank_mono this
        rw [hb, finrank_bot] at h3
        omega
      · obtain ⟨P, hP⟩ := exists_finrank_sub_single_lt hF E (hfin E) hb
        exact ⟨P, by omega⟩
    obtain ⟨D1, hD1, hd1, hL⟩ := ih _ hP
    refine ⟨Finsupp.single P 1 + D1, ?_, ?_, ?_⟩
    · intro V
      have h4 := hD1 V
      have h5 : (Finsupp.single P (1 : ℤ)) V ≥ 0 := single_place_one_apply_nonneg P V
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at h4 ⊢
      omega
    · rw [divisor_deg_add₃, deg_single_one_of_place_deg_one h1, hd1]; push_cast; ring
    · rw [← sub_sub]; exact hL

end

end G
end PadicSections
