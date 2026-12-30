import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PlaceReductionStatement

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

theorem on_zero (o : R.O) : R.r o = 0 ↔ o ∈ IsLocalRing.maximalIdeal R.O := by
  rw [← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective R.r R.onto), RingHom.mem_ker]

theorem on_inv (o : R.O) (h : R.r o ≠ 0) : (o : X.F)⁻¹ ∈ R.O := by
  have hu : IsUnit o := by
    by_contra hn
    exact h ((on_zero R o).2 ((IsLocalRing.mem_maximalIdeal o).2 hn))
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 : (o : X.F) * (v : X.F) = 1 := by
    have := congrArg (fun z : R.O => (z : X.F)) hv
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact v.2

theorem on_core {ι : Type} (b : ι → R.O) (hb : LinearIndependent κ fun i : ι => R.r (b i))
    (t : Finset ι) (x : ι → k) (j : ι) (hj : j ∈ t) (h0 : x j ≠ 0)
    (hm : ∀ i ∈ t, R.O.valuation (algebraMap k X.F (x i)) ≤ R.O.valuation (algebraMap k X.F (x j))) :
    ∃ o : R.O, R.r o ≠ 0 ∧ ∑ i ∈ t, x i • (b i : X.F) = algebraMap k X.F (x j) * (o : X.F) := by
  classical
  have hj0 : algebraMap k X.F (x j) ≠ 0 := by simpa using h0
  have hp : 0 < R.O.valuation (algebraMap k X.F (x j)) := zero_lt_iff.mpr (by simpa using hj0)
  have hO : ∀ i : ι, algebraMap k X.F (if i ∈ t then x i / x j else 0) ∈ R.O := fun i => by
    split_ifs with hi
    · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ hp]
      exact hm i hi
    · simp
  choose d hd using fun i : ι => R.cst _ (hO i)
  let o : R.O := ∑ i ∈ t, ⟨_, hO i⟩ * b i
  have h1 : R.r o ≠ 0 := fun h => by
    have h2 : ∑ i ∈ t, d i • R.r (b i) = 0 := by
      rw [← h, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hd, Algebra.smul_def]
    have h3 := linearIndependent_iff'.1 hb t d h2 j hj
    have h4 := hd j
    have h5 : (⟨_, hO j⟩ : R.O) = 1 := Subtype.ext (by simp [hj, h0])
    rw [h5, h3, map_one, map_zero] at h4
    exact one_ne_zero h4
  refine ⟨o, h1, ?_⟩
  have : (o : X.F) = ∑ i ∈ t, algebraMap k X.F (if i ∈ t then x i / x j else 0) * (b i : X.F) :=
    map_sum R.O.subtype _ _
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_pos hi, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ h0, Algebra.smul_def]

end
end AbsoluteGrothendieck.ReductionOfPlaces
