import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.IndependenceCount

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem deg_nonneg_of_effective₆ {D : HDiv E FE} (hD : 0 ≤ D) : 0 ≤ HDiv.deg D := by
  unfold HDiv.deg
  exact Finset.sum_nonneg fun V _ => mul_nonneg
    (by have := Finsupp.le_def.1 hD V; simpa using this) (Nat.cast_nonneg _)

theorem card_le_deg_poleDivisor (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE)
    {x : FE} (hx : Transcendental E x) {Dx : HDiv E FE} (hDx : IsDivOf E FE x Dx)
    (s : Finset FE)
    (hs : LinearIndependent (IntermediateField.adjoin E ({x} : Set FE)) fun i : s => (i : FE)) :
    (s.card : ℤ) ≤ HDiv.deg (DivisorPosPart₃ (-Dx)) := by
  classical
  have hne : ∀ i : s, (i : FE) ≠ 0 := fun i => hs.ne_zero i
  choose D hD using fun i : s => exists_isDivOf_of_zeroDegreeBound hF hP hZ (hne i)
  set C : HDiv E FE := ∑ i : s, DivisorPosPart₃ (-D i) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => divisorPosPart₃_nonneg _
  have huC : ∀ i : s, InL C (i : FE) := by
    intro i
    refine PadicSections.K.RiemannRochSubspace₂.riemannRochSubspace_mono ?_ (mem_riemannRochSpace_poleDivisor (hD i))
    exact Finset.single_le_sum (f := fun j : s => DivisorPosPart₃ (-D j))
      (fun j _ => divisorPosPart₃_nonneg _) (Finset.mem_univ i)
  set l : ℕ := (HDiv.deg C).toNat + 1 with hl
  have h := succ_mul_card_le_one_add_deg hF hP hx (divisorPosPart₃_nonneg (-Dx)) hC0 (mem_riemannRochSpace_poleDivisor hDx) hs huC l
  rw [Fintype.card_coe] at h
  have hP0 : 0 ≤ HDiv.deg (DivisorPosPart₃ (-Dx)) :=
    deg_nonneg_of_effective₆ (divisorPosPart₃_nonneg (-Dx))
  have hl' : (HDiv.deg C) < (l : ℤ) := by rw [hl]; push_cast; omega
  by_contra hlt
  push Not at hlt
  have h3 : ((l : ℤ) + 1) * (HDiv.deg (DivisorPosPart₃ (-Dx)) + 1) ≤ ((l : ℤ) + 1) * s.card :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  nlinarith

theorem finrank_adjoin_le_deg_poleDivisor (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE)
    {x : FE} (hx : Transcendental E x) {Dx : HDiv E FE} (hDx : IsDivOf E FE x Dx) :
    FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE ∧
      (Module.finrank (IntermediateField.adjoin E ({x} : Set FE)) FE : ℤ) ≤
        HDiv.deg (DivisorPosPart₃ (-Dx)) := by
  have hr : Module.rank (IntermediateField.adjoin E ({x} : Set FE)) FE ≤
      ((HDiv.deg (DivisorPosPart₃ (-Dx))).toNat : Cardinal) := by
    apply rank_le
    intro s hs
    have := card_le_deg_poleDivisor hF hP hZ hx hDx s hs
    omega
  have hfin : FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE := by
    show Module.Finite _ _
    rw [← Module.rank_lt_aleph0_iff]
    exact lt_of_le_of_lt hr Cardinal.natCast_lt_aleph0
  refine ⟨hfin, ?_⟩
  have := Module.finrank_le_of_rank_le hr
  have hP0 : 0 ≤ HDiv.deg (DivisorPosPart₃ (-Dx)) :=
    deg_nonneg_of_effective₆ (divisorPosPart₃_nonneg (-Dx))
  omega

end H
end PadicSections
