import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.RegularLifts
import Gln.AnabelianGeometry.Foundations.Curves.IntegralFunctions.AddConstant
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
namespace FiniteHalving
section S
variable {κ : Type} [Field κ] {a : κ}

theorem finite_points_x_mem_finite (Z : Set κ) (hZ : Z.Finite) : {c : Pt a | ∃ x y, HasAffineCoordinates₂ c x y ∧ x ∈ Z}.Finite := by
  set S2 : Set (κ × κ) := {p | p.1 ∈ Z ∧ p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - a)} with hS2
  have hS2f : S2.Finite := by
    refine (hZ.biUnion fun x _ => (Set.finite_singleton x).prod
      (Polynomial.finite_setOfPred_isRoot (p := Polynomial.X ^ 2 - Polynomial.C (x * (x - 1) * (x - a)))
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _))).subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine Set.mem_biUnion hx ⟨rfl, ?_⟩
    simp [Polynomial.IsRoot, hy]
  refine (hS2f.image fun p : κ × κ => if h : (LegendreAffineCurve a).Nonsingular p.1 p.2 then (Point.some p.1 p.2 h : Pt a) else 0).subset ?_
  rintro c ⟨x, y, ⟨h, rfl⟩, hx⟩
  exact ⟨(x, y), ⟨hx, ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff a x y).1 h).1⟩, by simp [dif_pos h]⟩

theorem torsion_eq_zero_or_x_mem_roots_of_two_smul (ha : IsLegendreParameter a) (c : Pt a) (h2 : 2 • c = 0) : c = 0 ∨ ∃ x y, HasAffineCoordinates₂ c x y ∧ x ∈ ({0, 1, a} : Set κ) := by
  rcases c with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  right
  refine ⟨x, y, ⟨h, rfl⟩, ?_⟩
  have e1 : (Point.some x y h : Pt a) = -Point.some x y h := eq_neg_of_add_eq_zero_left (by rw [← two_nsmul]; exact h2)
  rw [Point.neg_some] at e1
  simp only [Point.some.injEq, true_and] at e1
  have hy : y = -y := by simpa [WeierstrassCurve.Affine.negY, LegendreAffineCurve] using e1
  have hy0 : y = 0 := by
    have : (2 : κ) * y = 0 := by linear_combination hy
    exact (mul_eq_zero.1 this).resolve_left ha.1
  have hc := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff a x y).1 h).1
  rw [hy0] at hc
  have h0 : x * (x - 1) * (x - a) = 0 := by rw [← hc]; ring
  rcases mul_eq_zero.1 h0 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · simp [h]
    · simp [sub_eq_zero.1 h]
  · simp [sub_eq_zero.1 h]

theorem finite_setOf_two_smul_eq (ha : IsLegendreParameter a) (d : Pt a) : {c : Pt a | 2 • c = d}.Finite := by
  by_cases hne : ∃ c0 : Pt a, 2 • c0 = d
  · obtain ⟨c0, hc0⟩ := hne
    have hT : ({0} ∪ {c : Pt a | ∃ x y, HasAffineCoordinates₂ c x y ∧ x ∈ ({0, 1, a} : Set κ)}).Finite :=
      (Set.finite_singleton 0).union (finite_points_x_mem_finite _ (Set.toFinite _))
    refine (hT.image fun c => c + c0).subset ?_
    intro c hc
    have h2 : 2 • (c - c0) = 0 := by rw [nsmul_sub, hc, hc0, sub_self]
    refine ⟨c - c0, ?_, sub_add_cancel c c0⟩
    rcases torsion_eq_zero_or_x_mem_roots_of_two_smul ha _ h2 with h | h
    · exact Or.inl h
    · exact Or.inr h
  · push Not at hne
    have : {c : Pt a | 2 • c = d} = ∅ := Set.eq_empty_of_forall_notMem fun c hc => hne c hc
    rw [this]; exact Set.finite_empty
end S
end FiniteHalving
end PadicSections.G.LocalCurveModels
