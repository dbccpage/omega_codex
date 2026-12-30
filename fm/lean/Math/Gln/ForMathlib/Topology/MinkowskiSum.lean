import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

open Pointwise Filter Topology Metric

protected theorem IsCompact.convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  let simplex (n : ℕ) := {w ∈ Set.Icc (0 : Fin n → ℝ) 1 | ∑ i, w i = 1}
  let C (n : ℕ) := Set.image2 (fun w z => ∑ i, w i • z i) (simplex n) (Set.univ.pi fun _ => K)
  have compact (n) : IsCompact (C n) := by
    have weights : IsCompact (simplex n) :=
      isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
    simp only [C, ← Set.image_prod]
    exact (weights.prod (isCompact_univ_pi fun _ => hK)).image (by fun_prop)
  suffices eq : convexHull ℝ K = ⋃ n ≤ Module.finrank ℝ E + 1, C n from
    eq ▸ (Set.finite_Iic _).isCompact_biUnion fun n _ => compact n
  refine subset_antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun n _ => ?_)
  · obtain ⟨ι, _, z, w, mem, independent, pos, sum, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have few : Fintype.card ι ≤ Module.finrank ℝ E + 1 := by
      grw [independent.card_le_finrank_succ, Submodule.finrank_le]
    let e := (Fintype.equivFin ι).symm
    have le_one (i) : w i ≤ 1 := sum ▸ Finset.single_le_sum (fun i _ => (pos i).le) (by simp)
    have weights : w ∘ e ∈ simplex _ :=
      ⟨⟨fun _ => (pos _).le, fun _ => le_one _⟩, (e.sum_comp w).trans sum⟩
    exact Set.mem_iUnion₂.2 ⟨_, few, _, weights, z ∘ e, fun i _ => mem (Set.mem_range_self _),
      e.sum_comp fun i => w i • z i⟩
  · rintro _ ⟨w, ⟨bounds, sum⟩, z, mem, rfl⟩
    exact mem_convexHull_of_exists_fintype w z bounds.1 sum (mem · trivial) rfl

namespace TopologicalSpace.NonemptyCompacts

section Union

variable {E : Type*} [TopologicalSpace E]

instance instInsert_forMathlib : Insert E (NonemptyCompacts E) := ⟨({·} ⊔ ·)⟩

@[simp, norm_cast] theorem coe_insert (p : E) (S : NonemptyCompacts E) :
    (↑(insert p S) : Set E) = insert p ↑S := rfl

@[simp] theorem mem_sup {p : E} {S T : NonemptyCompacts E} : p ∈ S ⊔ T ↔ p ∈ S ∨ p ∈ T := .rfl

@[simp] theorem mem_insert {p q : E} {S : NonemptyCompacts E} : p ∈ insert q S ↔ p = q ∨ p ∈ S :=
  .rfl

theorem induction_of_isClosed {p : NonemptyCompacts E → Prop} (closed : IsClosed {S | p S})
    (point : ∀ x, p {x}) (union : ∀ S, p S → ∀ T, p T → p (S ⊔ T)) (S) : p S := by
  refine dense_setOfPred_finite.induction (fun S finite => ?_) closed S
  have points : S = finite.toFinset.sup' (by simpa using S.nonempty) ({·}) :=
    le_antisymm (fun x hx => singleton_le_iff.1 (Finset.le_sup' _ (by simpa))) (by simp)
  exact points ▸ Finset.sup'_induction _ _ union fun x _ => point x

instance instCompactIccSpaceOfT1Space [T1Space E] : CompactIccSpace (NonemptyCompacts E) :=
  ⟨fun {_ S} => (isCompact_subsets_of_isCompact S.isCompact).inter_left isClosed_Ici⟩

end Union

section Algebra

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]

instance instZero_forMathlib : Zero (NonemptyCompacts E) := ⟨{0}⟩

@[simp] theorem mem_zero {p : E} : p ∈ (0 : NonemptyCompacts E) ↔ p = 0 := .rfl

variable [ContinuousAdd E]

instance instAdd_forMathlib : Add (NonemptyCompacts E) :=
  ⟨fun S T => ⟨⟨S + T, S.isCompact.add T.isCompact⟩, S.nonempty.add T.nonempty⟩⟩

@[simp, norm_cast] theorem coe_add (S T : NonemptyCompacts E) : (↑(S + T) : Set E) = ↑S + ↑T := rfl

theorem add_sup (S T U : NonemptyCompacts E) : S + (T ⊔ U) = (S + T) ⊔ (S + U) :=
  SetLike.coe_injective Set.add_union

instance instAddCommMonoid_forMathlib : AddCommMonoid (NonemptyCompacts E) where
  add_assoc _ _ _ := SetLike.coe_injective (add_assoc ..)
  zero_add _ := SetLike.coe_injective (zero_add ..)
  add_zero _ := SetLike.coe_injective (add_zero ..)
  add_comm _ _ := SetLike.coe_injective (add_comm ..)
  nsmul := nsmulRec

variable [Module ℝ E] [ContinuousSMul ℝ E]

instance instDistribMulActionReal_forMathlib : DistribMulAction ℝ (NonemptyCompacts E) where
  smul t S := ⟨⟨t • S, S.isCompact.smul t⟩, S.nonempty.smul_set⟩
  one_smul _ := SetLike.coe_injective (one_smul ..)
  mul_smul _ _ _ := SetLike.coe_injective (mul_smul ..)
  smul_zero _ := SetLike.coe_injective (smul_zero ..)
  smul_add _ _ _ := SetLike.coe_injective (smul_add ..)

instance instContinuousAdd_forMathlib : ContinuousAdd (NonemptyCompacts E) where
  continuous_add := (continuous_add.nonemptyCompacts_map.comp continuous_prod).congr fun _ =>
    SetLike.coe_injective (Set.add_image_prod ..)

instance instContinuousSMulReal_forMathlib : ContinuousSMul ℝ (NonemptyCompacts E) where
  continuous_smul := continuous_snd.nonemptyCompacts_map' (g := fun p x => p.1 • x) (by fun_prop)

@[simp, norm_cast] theorem coe_smul (t : ℝ) (S : NonemptyCompacts E) :
    (↑(t • S) : Set E) = t • ↑S := rfl

instance instIsOrderedAddMonoid_forMathlib : IsOrderedAddMonoid (NonemptyCompacts E) where
  add_le_add_left _ _ le _ := Set.add_subset_add_right le

theorem add_smul_le (a b : ℝ) (S : NonemptyCompacts E) : (a + b) • S ≤ a • S + b • S :=
  Set.add_smul_subset ..

protected theorem zero_smul (S : NonemptyCompacts E) : (0 : ℝ) • S = 0 :=
  SetLike.coe_injective (Set.zero_smul_set S.nonempty)

theorem mem_smul_add_smul {S T : NonemptyCompacts E} {a b : ℝ} {p : E} :
    p ∈ a • S + b • T ↔ ∃ x ∈ S, ∃ y ∈ T, a • x + b • y = p :=
  show p ∈ a • (S : Set E) + b • (T : Set E) ↔ _ by simp [Set.mem_add, Set.mem_smul_set]

variable [T2Space E]

theorem isClosed_setOf_convex : IsClosed {S : NonemptyCompacts E | Convex ℝ (S : Set E)} := by
  have closed (a b : ℝ) : IsClosed {S : NonemptyCompacts E | a • S + b • S ≤ S} :=
    isClosed_le (by fun_prop) continuous_id
  simp only [convex_iff_pointwise_add_subset, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact closed ..

theorem exists_add_le_sup_add {R B : NonemptyCompacts E} (convex : Convex ℝ (R ∪ B : Set E)) :
    ∃ I ≤ R, I ≤ B ∧ R + B ≤ R ⊔ B + I := by
  have meet {r b} (hr : r ∈ R) (hb : b ∈ B) : (segment ℝ r b ∩ (R ∩ B)).Nonempty :=
    isPreconnected_closed_iff.1 (convex_segment r b).isPreconnected _ _ R.isCompact.isClosed
      B.isCompact.isClosed (convex.segment_subset (.inl hr) (.inr hb))
      ⟨r, left_mem_segment .., hr⟩ ⟨b, right_mem_segment .., hb⟩
  refine ⟨⟨⟨_, R.isCompact.inter B.isCompact⟩,
    (meet R.nonempty.some_mem B.nonempty.some_mem).right⟩,
    Set.inter_subset_left, Set.inter_subset_right, ?_⟩
  rintro _ ⟨r, hr, b, hb, rfl⟩
  obtain ⟨_, ⟨s, t, hs, ht, sum, rfl⟩, both⟩ := meet hr hb
  have mirror : s • b + t • r ∈ R ⊔ B := convex (.inr hb) (.inl hr) hs ht sum
  exact ⟨_, mirror, _, both, by linear_combination (norm := module) sum • (r + b)⟩

end Algebra

variable {E : Type*} [NormedAddCommGroup E]

def unitBall [ProperSpace E] : NonemptyCompacts E := ⟨⟨_, isCompact_closedBall 0 1⟩, by simp⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_small_cap {S D : NonemptyCompacts E} (outside : ¬↑S ⊆ closedConvexHull ℝ (D : Set E))
    (convex : Convex ℝ (S : Set E)) (le : D ≤ S) :
    ∃ v ∉ D, ∀ r > 0, ∃ R ∈ Set.Ico D S, Convex ℝ (R : Set E) ∧
      ∃ B, R ⊔ B = S ∧ v ∈ B ∧ ∀ x ∈ B, dist x v ≤ r := by
  obtain ⟨v, extreme, new⟩ : ∃ v ∈ Set.extremePoints ℝ (S : Set E), v ∉ D := by
    contrapose! outside
    rw [← closure_convexHull_extremePoints S.isCompact convex,
      closedConvexHull_eq_closure_convexHull]
    exact closure_mono (convexHull_mono outside)
  obtain ⟨hv, punctured⟩ := convex.mem_extremePoints_iff_convex_sdiff.1 extreme
  refine ⟨v, new, fun r pos => ?_⟩
  let K : Set E := D ∪ S \ ball v r
  have compact : IsCompact K := D.isCompact.union (S.isCompact.diff isOpen_ball)
  have holds : K ⊆ convexHull ℝ K := subset_convexHull ℝ K
  have misses : convexHull ℝ K ⊆ ↑S \ {v} := convexHull_min
    (Set.union_subset (Set.subset_sdiff_singleton le new) (by gcongr; simpa)) punctured
  have near : v ∈ ↑S ∩ closedBall v r := ⟨hv, mem_closedBall_self pos.le⟩
  let R : NonemptyCompacts E := ⟨⟨_, compact.convexHull⟩, D.nonempty.inl.mono holds⟩
  let B : NonemptyCompacts E := ⟨⟨_, S.isCompact.inter_right isClosed_closedBall⟩, _, near⟩
  have proper : R < S := misses.trans_ssubset (Set.sdiff_singleton_ssubset.2 hv)
  have cover : R ⊔ B = S := le_antisymm (sup_le proper.le Set.inter_subset_left) fun x hx =>
    (le_total r (dist x v)).imp (fun far => holds (.inr ⟨hx, far.not_gt⟩)) (⟨hx, ·⟩)
  exact ⟨R, ⟨Set.subset_union_left.trans holds, proper⟩, convex_convexHull ℝ K, B, cover, near,
    fun _ => And.right⟩

end TopologicalSpace.NonemptyCompacts
