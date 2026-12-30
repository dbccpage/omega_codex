import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.TorsionPointAlgebraicityLemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.NoPoles
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.ChartAtInfinity

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

section
variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}

theorem mul_eq_one_of_at_both_charts (C : KCurve Om F f) (g : ℕ) {V : B.HPlace Om F} {a b u w : Om}
    (h1 : C.IsFirstChartPoint V a b) (h2 : C.IsSecondChartPoint g V u w) : a * u = 1 := by
  have hx : C.x ∈ V.1 := mem_place_of_sub_const_lt_one V h1.1
  have hxi : C.x⁻¹ ∈ V.1 := mem_place_of_sub_const_lt_one V h2.1
  have hx0 : C.x ≠ 0 := octic_x_ne_zero C
  have e : algebraMap Om F (1 - a * u) =
      C.x * (C.x⁻¹ - algebraMap Om F u) + algebraMap Om F u * (C.x - algebraMap Om F a) := by
    rw [map_sub, map_one, map_mul]
    field_simp
    ring
  have hlt : V.1.valuation (algebraMap Om F (1 - a * u)) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ((V.1.valuation_le_one_iff _).2 hx) zero_le h2.1
    · rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (valuation_const_le_one₃ V u) zero_le h1.1
  have := const_eq_zero_of_valuation_lt_one₇ V hlt
  exact (sub_eq_zero.1 this).symm

end

theorem effective_divisor_eq_of_divisorClass_eq (hFG : ConstantOfGenericSimplePoles.{u}) (hDiv : HyperellipticDivisorExistsUnique.{u}) {K F : Type u} [Field K]
    [IsAlgClosed K] [Field F] [Algebra K F] {f : K[X]} {g : ℕ} (C : KCurve K F f)
    (hs : KSmooth f g) (a b : Fin g → K) (P : Fin g → B.HPlace K F)
    (hP : ∀ i, C.IsFirstChartPoint (P i) (a i) (b i)) (hb : ∀ i, b i ≠ 0) (ha : Function.Injective a)
    (E : B.HDiv K F) (hE : ∀ V, 0 ≤ E V) (hcl : DivisorClass₂ E = DivisorClass₂ (∑ i, Finsupp.single (P i) 1)) :
    E = ∑ i, Finsupp.single (P i) 1 := by
  have h1 : -(∑ i, Finsupp.single (P i) 1) + E ∈ B.Prin K F := by
    unfold DivisorClass₂ at hcl
    exact QuotientAddGroup.eq.1 hcl.symm
  obtain ⟨h, hh0, hhD⟩ := h1
  have hL : B.InL (∑ i, Finsupp.single (P i) 1) h := by
    refine inL_of_isDivOf_of_neg_le₂ hhD fun V => ?_
    have := hE V
    simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply]
    linarith
  obtain ⟨c, rfl⟩ := hFG K F f g C hs a b P hP hb ha h hL
  have hc : c ≠ 0 := by rintro rfl; exact hh0 (map_zero _)
  have h0 : B.IsDivOf K F (algebraMap K F c) 0 := fun V t _ => by
    rw [valuation_const_eq_one_of_ne_zero₅ V hc, Finsupp.coe_zero, Pi.zero_apply, zpow_zero]
  have := (hDiv K F f g C hs _ hh0).2 _ _ hhD h0
  have h3 := congrArg (fun D => D + ∑ i, Finsupp.single (P i) 1) this
  simp only [neg_add_cancel_comm, zero_add] at h3
  exact h3

theorem exists_effective_divisorClass_eq (hRR : HyperellipticRiemannRochLowerBound.{u}) (hDiv : HyperellipticDivisorExistsUnique.{u}) (hPt : PlaceAtSomeChartPoint.{u})
    (hUn : HyperellipticUniformizers.{u}) {K F : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {f : K[X]} {g : ℕ} (C : KCurve K F f) (hs : KSmooth f g) (D : B.HDiv K F)
    (hD : (g : ℤ) ≤ B.HDiv.deg D) : ∃ E : B.HDiv K F, (∀ V, 0 ≤ E V) ∧ DivisorClass₂ E = DivisorClass₂ D := by
  obtain ⟨h, hh0, hL⟩ := hRR K F f g C hs D hD
  obtain ⟨Dh, hDh⟩ := (hDiv K F f g C hs h hh0).1
  refine ⟨D + Dh, fun V => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := exists_isUnif_of_smooth hPt hUn C hs V
    have h1 := hL V t ht
    rw [hDh V t ht] at h1
    have h0 : 0 < V.1.valuation t := by
      rw [zero_lt_iff, ne_eq, Valuation.zero_iff]; exact uniformizer_ne_zero₈ V ht
    have h2 := (zpow_right_strictAnti₀ h0 ht.1).le_iff_ge.1 h1
    simp only [Finsupp.coe_add, Pi.add_apply]
    linarith
  · unfold DivisorClass₂
    rw [QuotientAddGroup.eq]
    have : -(D + Dh) + D = -Dh := by abel
    rw [this]
    exact (B.Prin K F).neg_mem ⟨h, hh0, hDh⟩

end K
end PadicSections
