import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Statement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Subalgebra
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ReductionZeroCriterion
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
lemma red_eq_zero_iff {i : Fin M.n} {a : F} (h : a ∈ M.V i) : M.red i a = 0 ↔ (M.V i).valuation a < 1 := by
  rw [IntegralClosureSubalgebra.red_of h]
  constructor
  · intro h0
    refine lt_of_le_of_ne ((ValuationSubring.valuation_le_one_iff _ _).2 h) (fun h1 => ?_)
    have hu : IsUnit (⟨a, h⟩ : M.V i) := ((M.V i).valuation_eq_one_iff ⟨a, h⟩).2 h1
    exact (hu.map (M.R i)).ne_zero h0
  · intro hlt
    by_contra h0
    have hu : IsUnit (M.R i ⟨a, h⟩) := isUnit_iff_ne_zero.2 h0
    have := (M.rd i).2.1
    have h1 := ((M.V i).valuation_eq_one_iff ⟨a, h⟩).1 (isUnit_of_map_unit (M.R i) _ hu)
    exact (ne_of_lt hlt) h1
end ReductionZeroCriterion
open ReductionZeroCriterion IntegralClosureSubalgebra in
theorem reductionZeroSmallMultiple_isAwayFromConstantTerms (hM1 : M1) : ReductionZeroSmallMultiple := by
  intro l _ Ω κ F _ _ _ _ b M x hxN hx0
  by_cases hx : x = 0
  · refine ⟨0, 0, fun i => (M.V i).zero_mem, fun i => ?_, by rw [hx, mul_zero], Or.inr rfl⟩
    have h0 : algebraMap Ω F ((0 : b.O) : Ω) = 0 := by simp
    rw [h0, red_of (M.V i).zero_mem]; exact map_zero (M.R i)
  rcases isEmpty_or_nonempty (Fin M.n) with hE | hNE
  · exact ⟨1, x, fun i => isEmptyElim i, fun i => isEmptyElim i, by simp, Or.inl one_ne_zero⟩
  have c2 := (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1
  choose cc hcc using fun i => c2 i x hx
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖b.j (cc i)⁻¹‖) Finset.univ_nonempty
  have hOk := b.ok.2.2.1
  have hcc0 : ∀ i, cc i ≠ 0 := fun i h => by
    have e := hcc i; rw [h, map_zero, zero_mul, map_zero] at e; exact zero_ne_one e
  have hci : ∀ i, algebraMap Ω F (cc i) ≠ 0 := fun i => (map_ne_zero _).2 (hcc0 i)
  have hxl : (M.V i0).valuation x < 1 := (red_eq_zero_iff (hxN i0)).1 (hx0 i0)
  have hnO : cc i0 ∉ b.O := by
    intro hin
    have h1 : (M.V i0).valuation (algebraMap Ω F (cc i0)) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (((gs M i0).1 _).2 hin)
    have h2 : (M.V i0).valuation (algebraMap Ω F (cc i0)) * (M.V i0).valuation x < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h1) hxl
    have e := hcc i0
    rw [map_mul] at e
    rw [e] at h2
    exact lt_irrefl _ h2
  have hgt : 1 < ‖b.j (cc i0)‖ := not_le.1 (fun h => hnO ((hOk _).2 h))
  have hdO : (cc i0)⁻¹ ∈ b.O := (hOk _).2 (by
    rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt hgt))
  refine ⟨⟨(cc i0)⁻¹, hdO⟩, algebraMap Ω F (cc i0) * x, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · have e : algebraMap Ω F (cc i0) * x = algebraMap Ω F (cc i0 * (cc i)⁻¹) * (algebraMap Ω F (cc i) * x) := by
      rw [map_mul, map_inv₀, mul_assoc, inv_mul_cancel_left₀ (hci i)]
    rw [e]
    refine mul_mem (((gs M i).1 _).2 ((hOk _).2 ?_)) ((ValuationSubring.valuation_le_one_iff _ _).1 (le_of_eq (hcc i)))
    have hm := hmax i (Finset.mem_univ _)
    rw [map_inv₀, norm_inv, map_inv₀, norm_inv] at hm
    have hA : 0 < ‖b.j (cc i0)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (hcc0 i0))
    have hB : 0 < ‖b.j (cc i)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (hcc0 i))
    rw [map_mul, map_inv₀, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one hB]
    exact (inv_le_inv₀ hB hA).1 hm
  · refine (red_eq_zero_iff (alg_mem i _)).2 ?_
    have h1 : 1 < (M.V i).valuation (algebraMap Ω F (cc i0)) :=
      not_le.1 (fun h => hnO (((gs M i).1 _).1 ((ValuationSubring.valuation_le_one_iff _ _).1 h)))
    have h2 := ((M.V i).valuation.one_lt_val_iff (hci i0)).1 h1
    show (M.V i).valuation (algebraMap Ω F (cc i0)⁻¹) < 1
    rw [map_inv₀]; exact h2
  · show x = algebraMap Ω F (cc i0)⁻¹ * (algebraMap Ω F (cc i0) * x)
    rw [map_inv₀, inv_mul_cancel_left₀ (hci i0)]
  · exact Or.inl (fun h => inv_ne_zero (hcc0 i0) (congrArg Subtype.val h))
end PadicSections.G.LocalCurveModels
