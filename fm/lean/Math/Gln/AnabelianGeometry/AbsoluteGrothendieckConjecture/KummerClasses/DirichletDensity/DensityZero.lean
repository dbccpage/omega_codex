import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DirichletDensity.Basic
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂
open Filter Topology
noncomputable section

theorem th_fin_thin (S : Set ℕ) (hS : S.Finite) : Thin S := by
  rw [th_thin_iff]
  have : Fintype S := hS.fintype
  refine th_squeeze (g := fun _ => (Fintype.card S : ℝ)) (Eventually.of_forall fun s =>
    th_F_nonneg S s) ?_ (th_const_div _)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := by linarith [Set.mem_Ioi.mp hs]
  unfold th_F
  rw [tsum_fintype]
  calc ∑ r : S, ((r : ℕ) : ℝ) ^ (-s) ≤ ∑ _r : S, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ => th_rpow_le_one _ hs'
    _ = (Fintype.card S : ℝ) := by simp

theorem th_union_le (S T : Set ℕ) {s : ℝ} (hs : 1 < s) :
    th_F (S ∪ T) s ≤ th_F S s + th_F T s := by
  rw [th_F_ind, th_F_ind, th_F_ind]
  have h := summable_nat_rpow_neg hs
  rw [← (h.indicator S).tsum_add (h.indicator T)]
  refine Summable.tsum_le_tsum (fun n => ?_) (h.indicator _)
    ((h.indicator S).add (h.indicator T))
  have := th_rpow_nonneg n s
  by_cases h1 : n ∈ S <;> by_cases h2 : n ∈ T <;>
    simp [Set.indicator, h1, h2, this]

theorem th_sub_le (S T : Set ℕ) (hST : S ⊆ T) {s : ℝ} (hs : 1 < s) :
    th_F S s ≤ th_F T s := by
  rw [th_F_ind, th_F_ind]
  have h := summable_nat_rpow_neg hs
  exact Summable.tsum_le_tsum (fun n => Set.indicator_le_indicator_of_subset hST
    (fun n => th_rpow_nonneg n s) n) (h.indicator _) (h.indicator _)

theorem th_zero : ThinSetClosureProperties := by
  refine ⟨th_fin_thin, fun S T hS hT => ?_, fun S T hST hT => ?_⟩
  · rw [th_thin_iff] at *
    refine th_squeeze (g := fun s => th_F S s + th_F T s)
      (Eventually.of_forall fun s => th_F_nonneg _ s) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact th_union_le S T (Set.mem_Ioi.mp hs)
    · simpa [add_div] using hS.add hT
  · rw [th_thin_iff] at *
    refine th_squeeze (g := fun s => th_F T s)
      (Eventually.of_forall fun s => th_F_nonneg _ s) ?_ hT
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact th_sub_le S T hST (Set.mem_Ioi.mp hs)
