import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.DegreeZeroStatement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.FiniteClasses
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DegreeZeroStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

open Classical in
theorem sa_vDet_of (hB : PlaceBelowMapExists) (hE : DivisorPullbackExists) (hRes : ResidueMatrixKernelVector)
    (hEff : EffectiveDivisorsOnFinsetOfDegreeFinite) : JetDeterminantFiniteness := by
  intro k F _ _ _ p l n hS K₁ _ _ hK N m y₀ y z W₁ ph c bad hOne _hRel c₀ hc₀ Ph'
  have hS' := hS
  obtain ⟨hk, -, hch, hp, -, hF, -⟩ := hS'
  haveI := hk
  haveI := hch
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    refine ⟨{0}, Set.finite_singleton 0, fun de _ _ Dz _ => ?_⟩
    simp
  obtain ⟨V₀, t, ht⟩ := PadicSections.Y.L0In_OCaInPlace p k F hp hF
  obtain ⟨C, hC⟩ := cartierOperatorExists_univ_zero p k F hp hF
  obtain ⟨Dt, Kt, hDt, hKt, hμex⟩ := exists_divisors_valuation_and_differential hp hF ht
  let cdiv : HDiv k F := Kt + Dt.mapRange (fun n => max 0 (-n)) (by simp)
  have hcdiv : ∀ w, cdiv w = Kt w + max 0 (-(Dt w)) := fun w => by
    simp [cdiv, Finsupp.mapRange_apply]
  choose zP hzP1 hzP2 hzP3 hzP4 using fun j => hB k F p l n hS K₁ hK (z j)
  let Bdw : Finset (HPlace k F) := Kt.support ∪ Dt.support
  have hBdw : ∀ w, w ∉ Bdw → Kt w = 0 ∧ Dt w = 0 := by
    intro w hw
    simp only [Bdw, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hw
    exact hw
  have hfin : {P : HPlace k K₁ | ∃ j, zP j P ∈ Bdw}.Finite := by
    have hset : {P : HPlace k K₁ | ∃ j, zP j P ∈ Bdw} = ⋃ j, ⋃ w ∈ Bdw, zP j ⁻¹' {w} := by
      ext P
      simp
    rw [hset]
    exact Set.finite_iUnion (fun j => Set.Finite.biUnion (Finset.finite_toSet _) (fun w _ => hzP4 j w))
  choose Bz hBz using fun j => hE k F p l n hS K₁ hK (z j) (c₀ - W₁)
  choose Cz hCz using fun j => hE k F p l n hS K₁ hK (z j) cdiv
  refine ⟨_, ?_, fun de hde hTh Dz hDz => pullback_sum_class_finite hp hF hK hRes hC ht Dt Kt hDt hKt hμex cdiv
    hcdiv hNpos z zP hzP1 hzP2 Bdw hBdw hfin bad Ph' (fun P hP => (hOne.2.2.2 P hP).2.1) c₀ W₁ Bz Cz
    hBz hCz hc₀ hOne.1 de hde hTh Dz hDz
    (fun j => sa_vPullDeg k F p l n hS K₁ hK (z j) de (Dz j) (hDz j) hde)⟩
  exact (hEff k K₁ hK _ _).image _

end G
end PadicSections
