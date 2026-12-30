import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.IndependenceOfLift
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.ExpansionMembership
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section Ce
variable {K : Type} [NormedCommRing K] (C : Ce K)

theorem gapPart_of_mem_A {x : K} (hx : x ∈ C.A) : C.h x = 0 := by
  obtain ⟨h1, -, -, hA, -, -, -, hba, -⟩ := C.sp x
  have e1 : C.a x = x := hA.1 hx
  rw [e1] at hba
  rw [e1, hba, add_zero] at h1
  simpa using h1

theorem gapPart_of_mem_B {x : K} (hx : x ∈ C.B) : C.h x = 0 := ((C.sp x).2.2.2.2.1.1 hx).1

theorem gapPart_projection_B_eq_zero (x : K) : C.h (C.b x) = 0 := by
  obtain ⟨-, -, -, -, -, -, hab, -, hbb⟩ := C.sp x
  have e : C.b (C.b x) = C.b x := by simpa using hbb 1 C.B.one_mem
  obtain ⟨h1, -⟩ := C.sp (C.b x)
  rw [hab, e, zero_add] at h1
  simpa using h1

theorem projection_B_mem_B (x : K) : C.b x ∈ C.B := by
  refine ((C.sp (C.b x)).2.2.2.2.1).2 ⟨gapPart_projection_B_eq_zero C x, ?_⟩
  rw [(C.sp x).2.2.2.2.2.2.1]; exact C.B.zero_mem

theorem projection_A_mem_A (x : K) : C.a x ∈ C.A := ((C.sp (C.a x)).2.2.2.1).2 (C.sp x).2.2.2.2.2.1

theorem gapPart_gapPart (x : K) : C.h (C.h x) = C.h x := by
  have e : C.h x = x - C.a x - C.b x := by
    have := (C.sp x).1; linear_combination this
  conv_lhs => rw [e]
  rw [map_sub, map_sub, gapPart_of_mem_A C (projection_A_mem_A C x), gapPart_projection_B_eq_zero, sub_zero, sub_zero]

end Ce

section Ck
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem additive_eq_zero_of_pole_order_le (δ : K →+ K) (hB : ∀ x ∈ C.B, δ x = 0)
    (hP : ∀ (j : Fin (r + 1)) (n : ℕ) (c : S), ∃ y, δ y = 0 ∧ C.co y j (-((n : ℤ) + 1)) = c ∧
      (∀ i < -((n : ℤ) + 1), C.co y j i = 0) ∧ ∀ j', j' ≠ j → ∀ i < (0 : ℤ), C.co y j' i = 0) :
    ∀ (n : ℕ) (x : K), (∀ j i, i < -(n : ℤ) → C.co x j i = 0) → δ x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    apply hB
    rw [(C.ft x).2.1]
    funext p
    show C.co x p.1 (-((p.2 : ℤ) + 1)) = 0
    exact hx _ _ (by push_cast; omega)
  | succ n ih =>
    intro x hx
    choose y hy0 hyc hyb hyo using fun j => hP j n (C.co x j (-((n : ℤ) + 1)))
    have key : δ (x - ∑ j, y j) = 0 := by
      refine ih _ (fun j i hi => ?_)
      rw [map_sub, map_sum, Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_single j (fun j' _ hj' => hyo j' j (Ne.symm hj') i (by omega)) (by simp)]
      rcases lt_or_eq_of_le (show i ≤ -((n : ℤ) + 1) by omega) with h | h
      · rw [hx j i (by push_cast; omega), hyb j i h, sub_zero]
      · rw [h, hyc j, sub_self]
    have hs : ∑ j, δ (y j) = 0 := Finset.sum_eq_zero (fun j _ => hy0 j)
    rw [map_sub, map_sum, hs, sub_zero] at key
    exact key

theorem additive_gapPart_eq_zero (δ : K →+ K) (hB : ∀ x ∈ C.B, δ x = 0)
    (hP : ∀ (j : Fin (r + 1)) (n : ℕ) (c : S), ∃ y, δ y = 0 ∧ C.co y j (-((n : ℤ) + 1)) = c ∧
      (∀ i < -((n : ℤ) + 1), C.co y j i = 0) ∧ ∀ j', j' ≠ j → ∀ i < (0 : ℤ), C.co y j' i = 0) (x : K) :
    δ (C.h x) = 0 := by
  refine additive_eq_zero_of_pole_order_le C δ hB hP (D.Γ.sup fun p => p.2 + 1) _ (fun j i hi => ?_)
  have hh := ((C.ft (C.h x)).2.2.2).1 (gapPart_gapPart C.toCe x)
  have hm : i = -(((-i - 1).toNat : ℤ) + 1) := by omega
  have hn : (j, (-i - 1).toNat) ∉ D.Γ := by
    intro hm'
    have := Finset.le_sup (f := fun p : PolarIndex r => p.2 + 1) hm'
    simp only at this
    omega
  have := hh.2 _ hn
  rw [hm]
  exact this

end Ck

end PadicSections.G.LocalCurveModels
