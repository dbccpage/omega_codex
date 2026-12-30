import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.MaximalCoefficient

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.ClassGroupPTorsion.C (poleDivisor₇)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

theorem on_ne (o : R.O) (h : R.r o ≠ 0) : (o : X.F) ≠ 0 := fun e =>
  h (by rw [show o = 0 from Subtype.ext e, map_zero])

theorem on_max {ι : Type} (t : Finset ι) (x : ι → k) (i : ι) (hi : i ∈ t) (h0 : x i ≠ 0) :
    ∃ j ∈ t, x j ≠ 0 ∧
      ∀ l ∈ t, R.O.valuation (algebraMap k X.F (x l)) ≤ R.O.valuation (algebraMap k X.F (x j)) := by
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image t (fun l : ι => R.O.valuation (algebraMap k X.F (x l))) ⟨i, hi⟩
  refine ⟨j, hj, fun e => h0 ?_, hm⟩
  simpa [e] using hm i hi

theorem on_indep {ι : Type} (b : ι → R.O) (hb : LinearIndependent κ fun i : ι => R.r (b i)) :
    LinearIndependent k fun i : ι => (b i : X.F) := by
  refine linearIndependent_iff'.2 fun t x hx i hi => by_contra fun h0 => ?_
  obtain ⟨j, hj, hj0, hm⟩ := on_max R t x i hi h0
  obtain ⟨o, ho, e⟩ := on_core R b hb t x j hj hj0 hm
  rw [hx] at e
  exact mul_ne_zero (by simpa using hj0) (on_ne R o ho) e.symm

theorem on_coord {ι : Type} (b : ι → R.O) (hb : LinearIndependent κ fun i : ι => R.r (b i))
    (t : Finset ι) (x : ι → k) (hx : ∑ i ∈ t, x i • (b i : X.F) ∈ R.O) (i : ι) (hi : i ∈ t) :
    algebraMap k X.F (x i) ∈ R.O := by
  by_cases h0 : x i = 0
  · rw [h0, map_zero]
    exact R.O.zero_mem
  obtain ⟨j, hj, hj0, hm⟩ := on_max R t x i hi h0
  obtain ⟨o, ho, e⟩ := on_core R b hb t x j hj hj0 hm
  have h1 : algebraMap k X.F (x j) ∈ R.O := by
    have := R.O.mul_mem _ _ hx (on_inv R o ho)
    rwa [e, mul_inv_cancel_right₀ (on_ne R o ho)] at this
  rw [← ValuationSubring.valuation_le_one_iff] at h1 ⊢
  exact (hm i hi).trans h1

theorem reductionCoordinates_holds : Crd_Cut R :=
  ⟨on_inv R, fun _ b hb => ⟨on_indep R b hb, fun t x hx i hi => on_coord R b hb t x hx i hi⟩⟩

end
end AbsoluteGrothendieck.ReductionOfPlaces
