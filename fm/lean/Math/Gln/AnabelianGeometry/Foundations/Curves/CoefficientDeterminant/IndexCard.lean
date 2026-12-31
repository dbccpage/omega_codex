import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem divisor_deg_eq_sum_of_support_subset₂ (hdeg : ∀ V : C.CurvePlace₂, V.deg = 1) (A : C.Dv) {s : Finset C.CurvePlace₂}
    (hs : A.support ⊆ s) : A.deg = ∑ V ∈ s, A V := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_of_support_subset A hs (fun V n => n * (V.deg : ℤ)) (fun _ _ => zero_mul _)]
  simp [hdeg]

def poleIndexFinset (A B' : C.Dv) : Finset (Σ _ : C.CurvePlace₂, ℤ) :=
  (B'.support ∪ A.support).sigma fun V => Finset.Ioc (A V) (B' V)

theorem mem_poleIndexFinset_iff {A B' : C.Dv} (x : Σ _ : C.CurvePlace₂, ℤ) :
    x ∈ poleIndexFinset A B' ↔ A x.1 < x.2 ∧ x.2 ≤ B' x.1 := by
  unfold poleIndexFinset
  rw [Finset.mem_sigma, Finset.mem_Ioc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra hc
    simp only [not_or, not_not] at hc
    rw [hc.1, hc.2] at h
    omega

def poleIndexEquiv (A B' : C.Dv) : C.I A B' ≃ {x // x ∈ poleIndexFinset A B'} where
  toFun x := ⟨⟨x.1.1, x.1.2⟩, (mem_poleIndexFinset_iff _).2 x.2⟩
  invFun y := ⟨(y.1.1, y.1.2), (mem_poleIndexFinset_iff _).1 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_poleIndex_and_card_eq_deg_sub_deg (hdeg : ∀ V : C.CurvePlace₂, V.deg = 1) {A B' : C.Dv} (h : A ≤ B') :
    Finite (C.I A B') ∧ (Nat.card (C.I A B') : ℤ) = B'.deg - A.deg := by
  refine ⟨Finite.of_equiv _ (poleIndexEquiv A B').symm, ?_⟩
  rw [Nat.card_congr (poleIndexEquiv A B'), Nat.card_eq_fintype_card, Fintype.card_coe]
  unfold poleIndexFinset
  rw [Finset.card_sigma, divisor_deg_eq_sum_of_support_subset₂ hdeg B' Finset.subset_union_left,
    divisor_deg_eq_sum_of_support_subset₂ hdeg A Finset.subset_union_right, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [Int.card_Ioc, Int.toNat_of_nonneg (by linarith [h V])]

end Cv

end PadicSections.G.ThetaVarieties
