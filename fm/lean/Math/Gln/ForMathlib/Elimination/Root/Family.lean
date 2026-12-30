import Gln.ForMathlib.Polynomial.Derivative.Bivariate
import Gln.ForMathlib.Elimination.Ideal.Cramer
import Gln.ForMathlib.Elimination.Polynomial.Factor
import Gln.ForMathlib.Polynomial.Derivative.Directional
import Gln.ForMathlib.Polynomial.Homogeneous.Direction

open MvPolynomial Set

namespace Size

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s g g' : ℕ}

def IsSmallFamily (σ : GrowthScale) (s : ℕ) (S : Set k) (W : Set K) : Prop :=
  ∃ B : Set K, AlgebraicIndepOn k id B ∧ (B ∪ W).Finite ∧ (B ∪ W).ncard ≤ σ.dim s ∧
    W ⊆ smallRoots (σ s) (algebraMap k K '' S ∪ B)

variable {S S' : Set k} {W Y : Set K} {a : K}

theorem IsSmallFamily.mono {t : ℕ} (h : IsSmallFamily σ s S W) (hst : s ≤ t) (hS : S ⊆ S')
    (hY : Y ⊆ W) : IsSmallFamily σ t S' Y := by
  obtain ⟨B, indep, finite, card, small⟩ := h
  have sub : B ∪ Y ⊆ B ∪ W := union_subset_union_right B hY
  refine ⟨B, indep, finite.subset sub, ?_, ?_⟩
  · exact GrowthScale.le_dim_of_level_le ((ncard_le_ncard sub finite).trans card) hst
  · exact (hY.trans small).trans (smallRoots_mono (σ.mono hst) (by gcongr))

theorem IsSmallFamily.of_size_le {τ : GrowthScale} {t : ℕ} (h : IsSmallFamily σ s S W)
    (le : σ s ≤ τ.dim t) : IsSmallFamily τ t S W :=
  have ⟨B, free, finite, few, root⟩ := h
  ⟨B, free, finite, few.trans ((σ.dim_le_size s).trans le),
    root.trans (smallRoots_mono (le.trans (τ.dim_le_size t)) subset_rfl)⟩

theorem IsSmallFamily.of_algebraicIndepOn_of_subset {B : Set K} (indep : AlgebraicIndepOn k id B)
    (subset : B ⊆ W) (finite : W.Finite) (card : W.ncard ≤ σ.dim s)
    (small : W ⊆ smallRoots (σ s) (algebraMap k K '' S ∪ B)) : IsSmallFamily σ s S W := by
  refine ⟨B, indep, ?_⟩
  rw [union_eq_right.2 subset]
  exact ⟨finite, card, small⟩

theorem IsSmallFamily.of_algebraicIndepOn {ι : Type*} [Fintype ι] {ξ : ι → K} {T : Set ι}
    (independent : AlgebraicIndepOn k ξ T) (card_le : Fintype.card ι ≤ σ.dim s)
    (roots_ξ : ∀ i, ξ i ∈ smallRoots (σ s) (algebraMap k K '' S ∪ ξ '' T)) :
    IsSmallFamily σ s S (range ξ) :=
  .of_algebraicIndepOn_of_subset independent.image (image_subset_range ξ T)
    (finite_range ξ) (by small)
    (range_subset_iff.2 roots_ξ)

theorem IsSmallFamily.of_hasSmallRelation {ι : Type*} [Fintype ι] {ξ : ι → K}
    (card_le : Fintype.card ι ≤ σ.dim s)
    (related : ∀ J : Set ι, ¬ AlgebraicIndepOn k ξ J →
    HasSmallRelation (σ s) (algebraMap k K '' S) fun j : J ↦ ξ j) :
    IsSmallFamily σ s S (range ξ) :=
  have ⟨J, free, root⟩ :=
    exists_not_hasSmallRelation_forall_mem_smallRoots σ s (algebraMap k K '' S) ξ
  .of_algebraicIndepOn (not_imp_comm.1 (related J) free) card_le root

theorem IsSmallFamily.finite (h : IsSmallFamily σ s S W) : W.Finite := by
  obtain ⟨B, -, finite, -, -⟩ := h
  exact finite.subset subset_union_right

theorem IsSmallFamily.ncard_le (h : IsSmallFamily σ s S W) : W.ncard ≤ σ.dim s := by
  obtain ⟨B, -, finite, card, -⟩ := h
  exact (ncard_le_ncard subset_union_right finite).trans card

theorem IsSmallFamily.card_le (h : IsSmallFamily σ s S W) {ι : Type*} [Fintype ι] {u : ι → K}
    (hu : Function.Injective u) (subset : range u ⊆ W) : Fintype.card ι ≤ σ.dim s := by
  rw [Fintype.card_eq_nat_card, ← ncard_range_of_injective hu]
  exact (ncard_le_ncard subset h.finite).trans h.ncard_le

theorem IsSmallFamily.exists_parameters (h : IsSmallFamily σ s S W) :
    ∃ (B : Set K) (_ : Fintype B), AlgebraicIndependent k ((↑) : B → K) ∧
      Fintype.card B ≤ σ.dim s ∧ W ⊆ smallRoots (σ s)
      (algebraMap k K '' S ∪ range ((↑) : B → K)) := by
  obtain ⟨B, indep, finite, card, small⟩ := h
  refine ⟨B, (finite.subset subset_union_left).fintype, indep, ?_, by rwa [Subtype.range_coe]⟩
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  exact (ncard_le_ncard subset_union_left finite).trans card

theorem IsSmallFamily.exists_finset_constants_card_le (hσ : σ.Absorbs id)
    (h : IsSmallFamily σ s S W) :
    ∃ C : Finset k, ↑C ⊆ S ∧ C.card ≤ σ (s + 5) ∧ IsSmallFamily σ s (C : Set k) W := by
  have : Finite W := h.finite.to_subtype
  have few : Nat.card W ≤ σ (s + 3) := by small [show Nat.card W ≤ _ from h.ncard_le]
  obtain ⟨B, free, finite, count, small⟩ := h
  obtain ⟨C, subset, card_le, over_C⟩ :=
    exists_finset_forall_mem_smallRoots hσ few fun a : W ↦ small a.2
  exact ⟨C, subset, card_le, B, free, finite, count, fun a ha ↦ over_C ⟨a, ha⟩⟩

theorem IsSmallFamily.mem_smallRoots_of_isAlgebraic (h : IsSmallFamily σ s S W)
    (hY : Y ⊆ W) (ha : a ∈ W) (alg : IsAlgebraic (IntermediateField.adjoin k Y) a) :
    a ∈ smallRoots (σ (s + 61)) (algebraMap k K '' S ∪ Y) := by
  have := (h.finite.subset hY).to_subtype
  obtain ⟨B, _, indep, card, small⟩ := h.exists_parameters
  rw [← Subtype.range_coe (s := Y)] at alg ⊢
  exact mem_smallRoots_of_le
    (mem_smallRoots_of_isAlgebraic_adjoin (image_subset_range _ _) indep card
    (fun i => small (hY i.2)) (small ha) alg) (by omega)

theorem IsSmallFamily.hasSmallRelation_of_not_algebraicIndependent (h : IsSmallFamily σ s S W)
    {ι : Type*} [Finite ι] {x : ι → K}
    (small : ∀ i, x i ∈ smallPolyValues (σ s) (algebraMap k K '' S ∪ W))
    (dependent : ¬ AlgebraicIndependent k x) :
    HasSmallRelation (σ (s + 21)) (algebraMap k K '' S) x := by
  obtain ⟨B, _, independent, card, root⟩ := h.exists_parameters
  have roots (i) : x i ∈ smallRoots (σ (s + 11)) (algebraMap k K '' S ∪ range ((↑) : B → K)) :=
    mem_smallRoots_of_mem_smallPolyValues_union h.finite h.ncard_le
      (smallPolyValues_mono le_rfl (by grind) (small i)) root
  exact hasSmallRelation_of_mem_smallRoots (image_subset_range ..) independent (by small) roots
    dependent

theorem IsSmallFamily.of_image {L : Type*} [Field L] [Algebra k L] (φ : K →ₐ[k] L)
    (h : IsSmallFamily σ s S (φ '' W)) : IsSmallFamily σ (s + 61) S W := by
  obtain ⟨n, w, injective, rfl⟩ := (h.finite.of_finite_image φ.injective.injOn).fin_param
  have card : Fintype.card (Fin n) ≤ σ.dim s :=
    h.card_le (φ.injective.comp injective) (range_comp ..).le
  refine .of_hasSmallRelation (by small) fun J dependent ↦ ?_
  have related : HasSmallRelation (σ (s + 21)) (algebraMap k L '' S) (φ ∘ fun j : J ↦ w j) :=
    h.hasSmallRelation_of_not_algebraicIndependent
      (fun j ↦ mem_smallPolyValues_of_mem (by simp)) (mt (.of_comp φ) dependent)
  have constants : algebraMap k L '' S = φ '' (algebraMap k K '' S) := by simp [image_image]
  rw [constants] at related
  have descended : HasSmallRelation (σ (s + 21)) (algebraMap k K '' S) (fun j : J ↦ w j) :=
    (hasSmallRelation_map_iff φ.toRingHom.injective).1 related
  exact descended.mono (by small) subset_rfl

theorem IsSmallFamily.union_smallRoots (h : IsSmallFamily σ s S W) (hY : Y.Finite)
    (card : Y.ncard ≤ σ.dim s) (small : Y ⊆ smallRoots (σ s) (algebraMap k K '' S ∪ W)) :
    IsSmallFamily σ (s + 10) S (W ∪ Y) := by
  have ⟨B, indep, finite, card_extremalMonomials, roots_W⟩ := h
  refine ⟨B, indep, ?_⟩
  rw [← union_assoc]
  exact ⟨finite.union hY, by small, union_subset (by small) fun y hy =>
    mem_smallRoots_trans h.finite h.ncard_le (smallRoots_mono le_rfl (by grind) (small hy)) roots_W⟩

theorem mem_smallRoots_iff_exists_relation {A τ : Type*} [CommRing A] [Algebra k A] {a : A}
    {t : τ → A}
    (indep : AlgebraicIndependent k t) : a ∈ smallRoots g (algebraMap k A '' S ∪ range t) ↔
      ∃ P ∈ smallPolysOver g S (Option τ), P ≠ 0 ∧ aeval (fun o => o.elim a t) P = 0 := by
  have := indep.algebraMap_injective.nontrivial
  rw [← hasSmallRelation_iff_exists_aeval_eq_zero]
  refine ⟨fun root => .of_mem_smallRoots (i := none) ?_, fun relation => ?_⟩
  · simpa [← compl_range_some, ← range_comp, Function.comp_def] using root
  · exact relation.or_mem_smallRoots_of_optionElim.resolve_left
      (·.not_algebraicIndependent (image_subset_range _ _) indep)

end Size
