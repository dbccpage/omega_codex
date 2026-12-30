import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.NormBounds.MatrixEntries
namespace AbsoluteGrothendieck.SenOperatorTraceBound.Ba
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem span_conclude {F J : Type} [Fintype J] (Θ : J → J → ℂ_[p]) (ν : F → J → ℤ_[p])
    (hspan : Submodule.span ℤ_[p] (Set.range ν) = ⊤) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ y i, ‖∑ j', Θ i j' * padicIntToComplexPadic p (ν y j')‖ ≤ B) (i i' : J) : ‖Θ i i'‖ ≤ B := by
  classical
  have hadd : ∀ x y : ℤ_[p], padicIntToComplexPadic p (x + y) = padicIntToComplexPadic p x + padicIntToComplexPadic p y := fun x y => map_add (rankOneBaseCp p).ι x y
  have hmul : ∀ x y : ℤ_[p], padicIntToComplexPadic p (x * y) = padicIntToComplexPadic p x * padicIntToComplexPadic p y := fun x y => map_mul (rankOneBaseCp p).ι x y
  let S : Submodule ℤ_[p] (J → ℤ_[p]) :=
    { carrier := {m | ∀ i, ‖∑ j', Θ i j' * padicIntToComplexPadic p (m j')‖ ≤ B}
      add_mem' := by
        intro m m' hm hm' i
        have e : ∑ j', Θ i j' * padicIntToComplexPadic p ((m + m') j') =
            ∑ j', Θ i j' * padicIntToComplexPadic p (m j') + ∑ j', Θ i j' * padicIntToComplexPadic p (m' j') := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Pi.add_apply, hadd, mul_add]
        show ‖∑ j', Θ i j' * padicIntToComplexPadic p ((m + m') j')‖ ≤ B
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hm i) (hm' i))
      zero_mem' := by
        intro i
        show ‖∑ j', Θ i j' * padicIntToComplexPadic p ((0 : J → ℤ_[p]) j')‖ ≤ B
        simp [hB]
      smul_mem' := by
        intro a m hm i
        have e : ∑ j', Θ i j' * padicIntToComplexPadic p ((a • m) j') =
            padicIntToComplexPadic p a * ∑ j', Θ i j' * padicIntToComplexPadic p (m j') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, hmul]
          ring
        show ‖∑ j', Θ i j' * padicIntToComplexPadic p ((a • m) j')‖ ≤ B
        rw [e, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_padicIntToComplexPadic_le_one p a)).trans (hm i) }
  have hle : Submodule.span ℤ_[p] (Set.range ν) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨y, rfl⟩; exact h y)
  rw [hspan] at hle
  have hm : (Pi.single i' (1 : ℤ_[p]) : J → ℤ_[p]) ∈ S := hle Submodule.mem_top
  have h1 := hm i
  have e : ∑ j', Θ i j' * padicIntToComplexPadic p ((Pi.single i' (1 : ℤ_[p]) : J → ℤ_[p]) j') = Θ i i' := by
    rw [Finset.sum_eq_single i' (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e] at h1
  exact h1

end
end AbsoluteGrothendieck.SenOperatorTraceBound.Ba
