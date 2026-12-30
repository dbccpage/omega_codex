import Gln.ForMathlib.Topology.MinkowskiSum
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.Basic

open Finset Real TopologicalSpace NonemptyCompacts Metric

namespace Tensor.GeodesicFunctional

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {V : Type} [Fintype V]
  (F : GeodesicFunctional K) {S T : NonemptyCompacts Plane} {y : V → Plane} {b : ℝ}

theorem convexOn_ghzRate : ConvexOn ℝ Set.univ fun y : V → Plane => F.ghzRate y := by
  refine ⟨convex_univ, fun y _ y' _ s r hs hr sum => ?_⟩
  obtain rfl : s = 1 - r := eq_sub_of_add_eq sum
  have mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hs⟩
  exact F.ghzRate_le_of_isBetween mem fun v => F.isBetween _ _ r mem

theorem ghzRate_le_of_mem_closedConvexHull {C : Set Plane} (h : ∀ v, y v ∈ closedConvexHull ℝ C)
    (le : ∀ z : V → Plane, (∀ v, z v ∈ C) → F.ghzRate z ≤ b) : F.ghzRate y ≤ b := by
  have hull : y ∈ closedConvexHull ℝ (Set.univ.pi fun _ => C) := by
    simpa [closedConvexHull_eq_closure_convexHull, convexHull_pi, closure_pi_set] using h
  have closed : IsClosed {z : V → Plane | F.ghzRate z ≤ b} :=
    isClosed_le (continuousOn_univ.1 (F.convexOn_ghzRate.continuousOn isOpen_univ)) continuous_const
  have convex : Convex ℝ {z : V → Plane | F.ghzRate z ≤ b} := by
    simpa using F.convexOn_ghzRate.convex_le b
  exact closedConvexHull_min (by simpa [Set.subset_def]) convex closed hull

noncomputable def ghzRateOn (S : NonemptyCompacts Plane) : ℝ :=
  ⨆ Q : Finset S, F.ghzRate fun q : Q => (q : Plane)

@[bound] theorem ghzRateOn_nonneg (S) : 0 ≤ F.ghzRateOn S :=
  Real.iSup_nonneg fun _ => F.ghzRate_nonneg _

theorem ghzRate_le_ghzRateOn (h : ∀ v, y v ∈ S) : F.ghzRate y ≤ F.ghzRateOn S := by
  obtain ⟨r, inside⟩ := S.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, around, -⟩ := (convex_closedBall (0 : Plane) r)
    |>.exists_subset_interior_convexHull_finset_of_isCompact
      (isCompact_closedBall ..) Filter.univ_mem
  have polygon : ↑S ⊆ closedConvexHull ℝ (C : Set Plane) :=
    inside.trans (around.trans (interior_subset.trans convexHull_subset_closedConvexHull))
  have bound (Q : Finset S) : F.ghzRate (fun q : Q => (q : Plane)) ≤ F.ghzRate fun c : C => c :=
    F.ghzRate_le_of_mem_closedConvexHull (fun q => polygon q.1.2) fun z corners =>
      F.ghzRate_mono (Set.range_subset_iff.2 fun q => ⟨⟨_, corners q⟩, rfl⟩)
  refine le_ciSup_of_le ⟨_, Set.forall_mem_range.2 bound⟩ (univ.image fun v => ⟨y v, h v⟩) ?_
  exact F.ghzRate_mono (Set.range_subset_iff.2 fun v => ⟨⟨⟨y v, h v⟩, by simp⟩, rfl⟩)

theorem ghzRateOn_le_of_subset_closedConvexHull (h : ↑S ⊆ closedConvexHull ℝ (T : Set Plane)) :
    F.ghzRateOn S ≤ F.ghzRateOn T :=
  ciSup_le fun _ => F.ghzRate_le_of_mem_closedConvexHull (fun q => h q.1.2) fun _ =>
    F.ghzRate_le_ghzRateOn

theorem ghzRateOn_le_of_subset_convexHull (h : ↑S ⊆ convexHull ℝ (T : Set Plane)) :
    F.ghzRateOn S ≤ F.ghzRateOn T :=
  F.ghzRateOn_le_of_subset_closedConvexHull (h.trans convexHull_subset_closedConvexHull)

@[gcongr] theorem ghzRateOn_mono (h : S ≤ T) : F.ghzRateOn S ≤ F.ghzRateOn T :=
  F.ghzRateOn_le_of_subset_convexHull (.trans h (subset_convexHull ..))

theorem ghzRateOn_pair (p q : Plane) : F.ghzRateOn {p, q} = F.norm (q - p) := by
  have mem_iff {x} : x ∈ ({p, q} : NonemptyCompacts Plane) ↔ x ∈ Set.range ![p, q] := by
    simp [or_comm]
  rw [← F.dist_eq_norm_sub]
  exact (ciSup_le fun _ =>
    F.ghzRate_mono (Set.range_subset_iff.2 fun x => mem_iff.1 x.1.2)).antisymm
    (F.ghzRate_le_ghzRateOn fun _ => mem_iff.2 (Set.mem_range_self _))

@[simp] theorem ghzRateOn_singleton (p : Plane) : F.ghzRateOn {p} = 0 := by
  simpa [insert] using F.ghzRateOn_pair p p

@[simp] theorem ghzRateOn_zero : F.ghzRateOn 0 = 0 := F.ghzRateOn_singleton 0

variable [F.IsHomogeneous] (S T)

theorem ghzRate_smul_add (y : V → Plane) (c : Plane) {t : ℝ} (ht : 0 < t) :
    F.ghzRate (t • y · + c) = t * F.ghzRate y := by
  rw [Functional.ghzRate, F.comap_add_const, ← Pi.smul_def,
    IsHomogeneous.comap_smul y _ ht, log_rpow (by simp [F.comap_ghz, exp_pos]), mul_div_assoc]
  rfl

theorem ghzRateOn_smul_add {t : ℝ} (ht : 0 ≤ t) (c : Plane) :
    F.ghzRateOn (t • S + {c}) = t * F.ghzRateOn S := by
  obtain rfl | pos := ht.eq_or_lt
  · simp [S.zero_smul]
  have mem_iff {q} : q ∈ t • S + {c} ↔ ∃ p ∈ S, t • p + c = q := by
    simp [← SetLike.mem_coe, Set.mem_smul_set, eq_add_neg_iff_add_eq]
  refine le_antisymm (ciSup_le fun Q => ?_)
    ((mul_iSup_of_nonneg ht _).trans_le (ciSup_le fun Q => ?_))
  · choose y hy eq using fun q : Q => mem_iff.1 q.1.2
    grw [← funext eq, F.ghzRate_smul_add y c pos, F.ghzRate_le_ghzRateOn hy]
  · exact (F.ghzRate_smul_add _ c pos).ge.trans
      (F.ghzRate_le_ghzRateOn fun q => mem_iff.2 ⟨_, q.1.2, rfl⟩)

@[simp] theorem ghzRateOn_add_singleton (c : Plane) : F.ghzRateOn (S + {c}) = F.ghzRateOn S := by
  simpa using F.ghzRateOn_smul_add S zero_le_one c

theorem ghzRateOn_smul {t : ℝ} (ht : 0 ≤ t) : F.ghzRateOn (t • S) = t * F.ghzRateOn S := by
  simpa using F.ghzRateOn_smul_add S ht 0

theorem ghzRateOn_add_le : F.ghzRateOn (S + T) ≤ F.ghzRateOn S + F.ghzRateOn T := by
  refine ciSup_le fun Q => ?_
  choose y hy z hz eq using fun q : Q => q.1.2
  have half : F.ghzRate ((2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • z) =
      2⁻¹ * F.ghzRate fun q : Q => (q : Plane) := by
    simpa [← eq] using! F.ghzRate_smul_add (fun q : Q => (q : Plane)) 0 (t := 2⁻¹) (by simp)
  have convex : F.ghzRate ((2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • z) ≤ 2⁻¹ * F.ghzRate y + 2⁻¹ * F.ghzRate z :=
    F.convexOn_ghzRate.2 trivial trivial (by simp) (by simp) (by norm_num)
  linarith [F.ghzRate_le_ghzRateOn hy, F.ghzRate_le_ghzRateOn hz]

variable {S T} in
theorem ghzRateOn_le_add_of_dist_le {r : ℝ} (hr : 0 ≤ r)
    (near : ∀ p ∈ S, ∃ q ∈ T, Dist.dist p q ≤ r) :
    F.ghzRateOn S ≤ F.ghzRateOn T + F.ghzRateOn unitBall * r := by
  have subset : S ≤ T + r • unitBall := fun p hp => by
    obtain ⟨q, hq, le⟩ := near p hp
    exact ⟨q, hq,
      p - q, by simpa [unitBall, smul_unitClosedBall_of_nonneg hr, dist_eq_norm] using le,
      add_sub_cancel q p⟩
  grw [subset, ghzRateOn_add_le, F.ghzRateOn_smul _ hr, mul_comm]

@[fun_prop] theorem continuous_ghzRateOn : Continuous F.ghzRateOn := by
  refine (LipschitzWith.of_le_add_mul' (F.ghzRateOn unitBall) fun S T => ?_).continuous
  refine F.ghzRateOn_le_add_of_dist_le _root_.dist_nonneg fun p hp => ?_
  obtain ⟨q, hq, nearest⟩ := T.isCompact.exists_infDist_eq_dist T.nonempty p
  exact ⟨q, hq, nearest.ge.trans (infDist_le_hausdorffDist_of_mem hp (edist_ne_top S T))⟩

end Tensor.GeodesicFunctional
