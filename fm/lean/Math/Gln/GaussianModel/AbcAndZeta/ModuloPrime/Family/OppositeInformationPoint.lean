import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.InformationPoint

open Function Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

variable {α β : Type} {Z : SampleSpace → α} {A : SampleSpace → β}

namespace ModP

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] {o x x' y : X}
  [IsCentered x] [IsCentered x'] [IsCentered y] {ϱ : ℝ≥0}

theorem isOpposite_oppositeInfo (I) : IsOpposite (info X (pattern I)) (oppositeInfo I) := by
  let u := EntropyCone.point X (.ofCoeffs 0)
  have double : u ∔ u = u := by rw [← EntropyCone.point_add, add_zero]
  calc info X (pattern I) ∔ oppositeInfo I = u := by
        rw [info_pattern, oppositeInfo, PartitionProfile.block_neg, ← EntropyCone.point_add,
          add_neg_cancel]
    _ = 0 := by simpa [double, norm_def, eq_comm] using dist_self_coneAdd u u

theorem splits_oppositeInfo {I} (hy : DependsOnVar y (pattern I)) :
    Splits (info X (pattern I)) (oppositeInfo I) y := by
  let f (K) := info X (pattern K)
  suffices y ∈ {t | -⟪t, oppositeInfo I⟫ ≤ ⟪y, f I⟫ + dist t y * ‖f I‖} from
    ((isOpposite_oppositeInfo I).inner_add_inner_nonpos y).antisymm
      (by simpa [neg_le_iff_add_nonneg] using this)
  refine closure_minimal (fun t split => ?_) (isClosed_le (by fun_prop) (by fun_prop))
    (EntropyCone.centered_subset_closure IsCentered.mem)
  obtain ⟨K, le, split⟩ := ((Filter.eventually_ge_atTop I).and split).exists
  obtain ⟨J, disjoint, rfl⟩ : ∃ J, Disjoint J I ∧ J ∪ I = K :=
    ⟨_, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset le⟩
  have apart := independent_pattern disjoint
  have on_J := dependsOnVar_info (X := X) apart.left
  rw [block_union disjoint, ← info_pattern, ← info_pattern] at split
  calc -⟪t, oppositeInfo I⟫ ≤ ⟪t, f J ∔ f I⟫ - ⟪t, f J⟫ := by
        grw [EntropyCone.oppositeInfo_eq disjoint, ← inner_add_inner_le, split.inner_eq_neg]
        simp [f]
    _ ≤ ⟪f J ∔ f I, y⟫ - ⟪f J, y⟫ + dist t y * dist (f J ∔ f I) (f J) := by
        linarith [inner_sub_sub_add_le_dist_mul_dist t y (f J ∔ f I) (f J), inner_comm y (f J),
          inner_comm y (f J ∔ f I)]
    _ = _ := by
        rw [apart.inner_coneAdd_left on_J (dependsOnVar_info apart.right) hy,
          apart.inner_eq_zero on_J hy, sub_zero, inner_comm, dist_comm (_ ∔ _), dist_self_coneAdd]

variable (Z o) in
def IsOppositeInfo : Prop :=
  ∃ (g : LocalPerm) (I : _), Setoid.ker Z = Setoid.ker (g • pattern I) ∧ o = g • oppositeInfo I

namespace IsOppositeInfo

variable (h : IsOppositeInfo Z o)
include h

theorem comp {f : α → β} (hf : Injective f) : IsOppositeInfo (f ∘ Z) o := by
  rwa [IsOppositeInfo, show Setoid.ker (f ∘ Z) = .ker Z from Setoid.ext fun _ _ => hf.eq_iff]

theorem isOpposite : IsOpposite (info X Z) o := by
  obtain ⟨g, I, reads, rfl⟩ := h
  rw [IsOpposite, info_eq_smul reads, ← group_smul_coneAdd, isOpposite_oppositeInfo,
    group_smul_zero]

theorem splits (hy : DependsOnVar y Z) : Splits (info X Z) o y := by
  obtain ⟨g, I, reads, rfl⟩ := h
  have on_I : DependsOnVar (g⁻¹ • y) (pattern I) := by
    simpa using (hy.mono reads.ge).smul g⁻¹
  simpa [Splits, info_eq_smul reads, ← inner_group_smul g (g⁻¹ • y)] using
    splits_oppositeInfo on_I

theorem isOpposite_of_coneAdd_eq (hx : DependsOnVar x Z) (hx' : DependsOnVar x' Z)
    (sum : x ∔ x' = ϱ • info X Z) : IsOpposite x (x' ∔ ϱ • o) :=
  ((h.splits hx).smul_pair ϱ).isOpposite_coneAdd (h.isOpposite.smul ϱ)
    ((h.splits hx').smul_pair ϱ) sum

end IsOppositeInfo

variable (X) in
theorem _root_.Discrete.Uniform.exists_isOppositeInfo (hZ : Uniform Z) :
    ∃ o : X, IsOppositeInfo Z o := by
  obtain ⟨g, I, reads⟩ := hZ.exists_ker_eq_ker_smul
  exact ⟨g • oppositeInfo I, g, I, reads, rfl⟩

theorem DependsOnVar.inner_info_sub_le_inner_oppositeInfo {I J : Finset Site}
    (hy : DependsOnVar y Z) (hZ : IsLocal Z) (hA : Uniform A) (apart : Disjoint I J)
    (on_J : DependsOn A ↑J) :
    ⟪y, info X A⟫ - ⟪y, info X Z⟫ ≤ ⟪y, oppositeInfo I⟫ := by
  obtain ⟨K, hK⟩ := id hZ
  let L := J ∪ K \ I
  have off : Disjoint L I := by simp [L, apart.symm, disjoint_sdiff_self_left]
  have known : Z.FactorsThrough (pattern (L ∪ I)) :=
    Discrete.dependsOn_iff_factorsThrough.1 (hK.mono (by grind))
  have more : ⟪y, info X A⟫ ≤ ⟪y, info X (pattern L)⟫ :=
    inner_info_le_inner_info (uniform_pattern L) (hy.isFinitelySupported hZ) hA
      (Discrete.dependsOn_iff_factorsThrough.1 (on_J.mono (by simp [L])))
  have project : ⟪y, info X (pattern (L ∪ I))⟫ ≤ ⟪y, info X Z⟫ := by
    grw [inner_comm, hy.inner_le_inner_condProj,
      (uniform_pattern _).condProj_info known, inner_comm]
  calc _ ≤ ⟪y, info X (pattern L)⟫ + ⟪y, oppositeInfo (L ∪ I)⟫ := by
        grw [(splits_oppositeInfo (hy.mono known)).inner_eq_neg, more, project, sub_eq_add_neg]
    _ ≤ _ := by
        grw [inner_add_inner_le, ← EntropyCone.oppositeInfo_eq off]

theorem IsOppositeInfo.inner_info_coneAdd_nonneg (h : IsOppositeInfo (pair Z A) o)
    (indep : Independent Z A) (hy : DependsOnVar y A) : 0 ≤ ⟪y, info X A ∔ o⟫ := by
  grw [← inner_add_inner_le, (h.splits (hy.pair_right Z)).inner_eq_neg, hy.inner_info_pair indep,
    add_neg_cancel]

end ModP
