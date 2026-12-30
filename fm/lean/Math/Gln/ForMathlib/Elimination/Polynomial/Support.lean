import Gln.ForMathlib.Elimination.Arithmetic.Height
import Gln.ForMathlib.LinearAlgebra.Subspace.Avoidance

open MvPolynomial Set

namespace Size

variable {R F : Type*} [CommRing R] {σ : GrowthScale} {s g : ℕ} {S V : Set R} {a : R}
  {φ : F → R}

theorem PolySizeLE.card_vars_le {ι : Type*} {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) :
    P.vars.card ≤ g * 2 ^ g := by
  classical
  have terms : P.support.card ≤ 2 ^ g := by
    grw [← hP.2, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun m hm ↦ Int.natAbs_pos.2 (mem_support_iff.1 hm)
  have factors (m) (hm : m ∈ P.support) : m.support.card ≤ g := by
    grw [← hP.1, ← le_totalDegree hm]
    simpa [Function.id_def] using m.toMultiset.toFinset_card_le
  calc P.vars.card ≤ (P.support.biUnion (·.support)).card :=
        Finset.card_le_card fun i hi ↦ by simpa [mem_vars_iff_mem_support] using hi
    _ ≤ g * 2 ^ g := by grw [Finset.card_biUnion_le_card_mul _ _ _ factors, terms, mul_comm]

theorem exists_card_le_mem_smallPolyValues_image {S : Set F}
    (ha : a ∈ smallPolyValues g (φ '' S ∪ V)) :
    ∃ T : Finset F, ↑T ⊆ S ∧ T.card ≤ g * 2 ^ g ∧ a ∈ smallPolyValues g (φ '' T ∪ V) := by
  classical
  let x : S ⊕ V → R := Sum.elim (fun c ↦ φ c) (↑)
  obtain ⟨P, hP, rfl⟩ : ∃ P, PolySizeLE g P ∧ aeval x P = a :=
    mem_smallPolyValues_range.1 (by simpa [x, image_eq_range] using ha)
  let T : Finset F := P.vars.toLeft.image (↑)
  have card : T.card ≤ g * 2 ^ g := by
    grw [Finset.card_image_le, Finset.card_toLeft_le, hP.card_vars_le]
  have occurs : ∀ i ∈ P.vars, x i ∈ φ '' T ∪ V
    | .inl c, hc => .inl (mem_image_of_mem φ (Finset.mem_image_of_mem _ (Finset.mem_toLeft.2 hc)))
    | .inr v, _ => .inr v.2
  let y (i) := if i ∈ P.vars then x i else 0
  have value : aeval y P = aeval x P := eval₂Hom_congr' rfl (fun i hi _ ↦ by simp [y, hi]) rfl
  have mem (i) : y i ∈ insert 0 (φ '' T ∪ V) :=
    ite_mem.2 ⟨fun hi ↦ .inr (occurs i hi), fun _ ↦ .inl rfl⟩
  refine ⟨T, by simp [T], card, ?_⟩
  rw [← smallPolyValues_insert_zero, ← value]
  exact smallPolyValues_mono le_rfl (range_subset_iff.2 mem)
    (mem_smallPolyValues_range.2 ⟨P, hP, rfl⟩)

theorem exists_finset_mem_smallRoots (ha : a ∈ smallRoots g S) :
    ∃ T : Finset R, ↑T ⊆ S ∧ T.card ≤ g * 2 ^ g ∧ a ∈ smallRoots g T := by
  simp only [smallRoots, ← union_singleton] at ha ⊢
  obtain ⟨P, small, root⟩ := ha
  obtain ⟨T, subset, card, small⟩ := exists_card_le_mem_smallPolyValues_image small
  exact ⟨T, subset, card, P, small, root⟩

theorem _root_.GrowthScale.Absorbs.mul_two_pow_le (hσ : σ.Absorbs id) : σ s * 2 ^ σ s ≤ σ (s + 3) :=
  σ.mul_le (σ.mono (by omega)) (hσ.le_of_le_two_pow le_rfl)

abbrev _root_.NumberField.numbersOfHeightLE (F : Type*) [Field F] [CharZero F] (H : ℝ) : Set F :=
  {a | NumberField.absLogHeight₁ a ≤ H}

section Height

open NumberField

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E] {S : Set E} {a : E} {K : ℝ}

theorem absLogHeight₁_le_two_pow_mul_of_mem_smallRoots (ha : a ∈ smallRoots (σ s) S) (hK : 1 ≤ K)
    (low : ∀ b ∈ S, absLogHeight₁ b ≤ K) : absLogHeight₁ a ≤ (2 ^ σ (s + 3) : ℕ) * K := by
  obtain ⟨T, subset, few, root⟩ := exists_finset_mem_smallRoots ha
  have sum_le : ∑ b ∈ T, absLogHeight₁ b ≤ (σ s * 2 ^ σ s : ℕ) * K := by
    grw [T.sum_le_card_nsmul _ K fun b hb => low b (subset hb), nsmul_eq_mul, few]
  calc absLogHeight₁ a ≤ 2 * σ s * ((σ s * 2 ^ σ s : ℕ) * K + K) := by
        grw [absLogHeight₁_le_sum_of_mem_smallRoots root, sum_le]
        gcongr
    _ = (2 * σ s * (σ s * 2 ^ σ s + 1) : ℕ) * K := by
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mod_cast by small) (by linarith)

theorem absLogHeight₁_le_mul_of_mem_smallRoots (hσ : σ.Absorbs id) (ha : a ∈ smallRoots (σ s) S)
    (hK : 1 ≤ K) (low : ∀ b ∈ S, absLogHeight₁ b ≤ K) : absLogHeight₁ a ≤ σ (s + 10) * K := by
  grw [absLogHeight₁_le_two_pow_mul_of_mem_smallRoots ha hK low,
    hσ.le_of_le_two_pow (s := s + 8) (show 2 ^ σ (s + 3) ≤ _ by small)]

end Height

section Family

variable {τ : Type*} [Finite τ]

theorem exists_finset_forall_mem_smallPolyValues (hσ : σ.Absorbs id) {b : τ → R} {S : Set F}
    (card : Nat.card τ ≤ σ (s + 3)) (small : ∀ i, b i ∈ smallPolyValues (σ s) (φ '' S ∪ V)) :
    ∃ T : Finset F, ↑T ⊆ S ∧ T.card ≤ σ (s + 5) ∧
      ∀ i, b i ∈ smallPolyValues (σ s) (φ '' T ∪ V) := by
  classical
  have := Fintype.ofFinite τ
  choose T subset card_T over_T using fun i ↦ exists_card_le_mem_smallPolyValues_image (small i)
  have few : (Finset.univ.biUnion T).card ≤ σ (s + 4) := Finset.card_biUnion_le.trans <|
    σ.sum_le (by simpa using card) fun i _ ↦ (card_T i).trans hσ.mul_two_pow_le
  refine ⟨Finset.univ.biUnion T, by simpa, by small, fun i ↦ ?_⟩
  exact smallPolyValues_mono le_rfl (by grw [← Finset.univ.subset_biUnion_of_mem T (by simp)])
    (over_T i)

theorem exists_finset_forall_mem_smallRoots (hσ : σ.Absorbs id) {b : τ → R} {S : Set F}
    (card : Nat.card τ ≤ σ (s + 3)) (small : ∀ i, b i ∈ smallRoots (σ s) (φ '' S ∪ V)) :
    ∃ T : Finset F, ↑T ⊆ S ∧ T.card ≤ σ (s + 5) ∧ ∀ i, b i ∈ smallRoots (σ s) (φ '' T ∪ V) := by
  simp only [smallRoots, image_union, image_image, ← union_insert] at small ⊢
  choose P hP root using small
  obtain ⟨T, subset, few, over_T⟩ := exists_finset_forall_mem_smallPolyValues hσ card hP
  exact ⟨T, subset, few, fun i ↦ ⟨P i, over_T i, root i⟩⟩

end Family

theorem exists_finset_smallPolysOver_card_le {τ : Type*} [Fintype τ] (hσ : σ.Absorbs id)
    (finite : S.Finite) (card : S.ncard + Fintype.card τ ≤ σ s) (p : MvPolynomial τ R → Prop) :
    ∃ A : Finset (MvPolynomial τ R), A.card ≤ σ (s + 6) ∧
      ∀ P, P ∈ A ↔ P ∈ smallPolysOver (σ s) S τ ∧ p P := by
  obtain ⟨A, hA⟩ := ((finite_smallPolysOver (g := σ s) finite).sep p).exists_finset
  refine ⟨A, hσ.le_of_le_two_pow (s := s + 4) ?_, hA⟩
  grw [← ncard_smallPolysOver_le_two_pow finite (hσ.le_dim_succ_of_le_size card),
    ← ncard_coe_finset]
  exact ncard_le_ncard (fun P hP ↦
    mem_smallPolyValues_of_le ((hA P).1 hP).1 s.le_succ) (finite_smallPolysOver finite)

theorem exists_forall_hasSmallRelation_aeval_eq_zero {k τ : Type*} [Field k] [Fintype τ] {S : Set k}
    (hσ : σ.Absorbs id) (finite : S.Finite) (card : S.ncard + Fintype.card τ ≤ σ s) :
    ∃ Q : MvPolynomial τ k, Q ≠ 0 ∧ Q.totalDegree ≤ σ (s + 10) ∧
      ∀ (F : Type) [Field F] [Algebra k F] (y : τ → F), HasSmallRelation (σ s)
      (algebraMap k F '' S) y → aeval y Q = 0 := by
  obtain ⟨A, few, mem⟩ : ∃ A : Finset (MvPolynomial τ k), A.card ≤ σ (s + 6) ∧
      ∀ P, P ∈ A ↔ P ∈ smallPolysOver (σ s) S τ ∧ P ≠ 0 :=
    exists_finset_smallPolysOver_card_le hσ finite card (· ≠ 0)
  have small : ∏ P ∈ A, P ∈ smallPolysOver (σ (s + 10)) S τ :=
    prod_mem_smallPolyValues
      (by small) fun P hP ↦ mem_smallPolyValues_of_le ((mem P).1 hP).1 (by omega)
  have ne : ∏ P ∈ A, P ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP ↦ ((mem P).1 hP).2
  refine ⟨∏ P ∈ A, P, ne, totalDegree_le_of_mem_smallPolysOver small, fun F _ _ y dependent ↦ ?_⟩
  obtain ⟨P, P_small, P_ne, zero : aeval y P = 0⟩ :=
    hasSmallRelation_iff_exists_aeval_eq_zero.1 dependent
  rw [map_prod]
  exact Finset.prod_eq_zero ((mem P).2 ⟨P_small, P_ne⟩) zero

theorem exists_not_hasSmallRelation_natCast {K : Type} {ρ : Type*} [Field K] [CharZero K]
    [Fintype ρ] (hσ : σ.Absorbs id) {S : Set K} (finite : S.Finite)
    (card : S.ncard + Fintype.card ρ ≤ σ s) :
    ∃ n : ρ → ℕ, (∀ j, n j ≤ σ (s + 10)) ∧ ¬ HasSmallRelation (σ s) S fun j ↦ (n j : K) := by
  obtain ⟨Q, ne, degree, vanishes⟩ := exists_forall_hasSmallRelation_aeval_eq_zero hσ finite card
  obtain ⟨n, n_le, avoids⟩ := exists_eval_add_natCast_ne_zero ne degree Nat.cast_injective.injOn 0
  exact ⟨n, n_le, by simpa using mt (vanishes K _) avoids⟩

theorem mem_smallRoots_of_subset_smallRoots [IsDomain R] (hσ : σ.Absorbs id) {T : Set R} {r t : ℕ}
    (ha : a ∈ smallRoots (σ s) T) (hT : T ⊆ smallRoots (σ r) S)
    (le : r + 10 ≤ t ∧ s + 14 ≤ t := by omega) :
    a ∈ smallRoots (σ t) S := by
  obtain ⟨W, subset, few, root : a ∈ smallRoots (σ s) (W : Set R)⟩ :=
    exists_finset_mem_smallRoots ha
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 10 := Nat.exists_eq_add_of_le' (by omega)
  have size_le : W.card ≤ σ (s + 3) := few.trans hσ.mul_two_pow_le
  have card_le : W.card ≤ σ.dim u :=
    σ.le_dim_of_level_le (hσ.le_dim_succ_of_le_size size_le) (by omega)
  have over_W : a ∈ smallRoots (σ u) (S ∪ W) :=
    smallRoots_mono (σ.mono (by omega)) subset_union_right root
  have over_S (b) (hb : b ∈ W) : b ∈ smallRoots (σ u) S :=
    mem_smallRoots_of_le (hT (subset hb)) (by omega)
  exact mem_smallRoots_trans W.finite_toSet (by simpa using card_le) over_W over_S

theorem smallPolyValues_smallRoots_subset [IsDomain R] (hσ : σ.Absorbs id) :
    smallPolyValues (σ s) (smallRoots (σ s) S) ⊆ smallRoots (σ (s + 20)) S :=
  fun _ ha ↦
    mem_smallRoots_of_subset_smallRoots hσ (mem_smallRoots_of_mem_smallPolyValues ha) subset_rfl

theorem aeval_mem_smallRoots_of_mem_smallPolys [IsDomain R] [Algebra ℂ R] (hσ : σ.Absorbs id)
    {ι : Type} {Q : MvPolynomial ι ℂ} (hQ : Q ∈ smallPolys (σ s) ι) {x : ι → R} {t : ℕ} (le : s ≤ t)
    (hx : ∀ i, x i ∈ smallRoots (σ t) S) : aeval x Q ∈ smallRoots (σ (t + 20)) S := by
  have generators : algebraMap ℂ R '' smallRoots (σ s) ∅ ∪ range x ⊆ smallRoots (σ t) S :=
    union_subset
    (forall_mem_image.2 fun _ hc ↦
      mem_smallRoots_of_le (algebraMap_mem_smallRoots hc) le) (range_subset_iff.2 hx)
  exact smallPolyValues_smallRoots_subset hσ <|
    smallPolyValues_mono (σ.mono le) generators
      (mem_smallPolyValues_iff_exists_aeval.2 ⟨Q, hQ, rfl⟩)

theorem smallRoots_subset_of_subset_smallRoots [IsDomain R] (hσ : σ.Absorbs id) {T : Set R}
    (hT : T ⊆ smallRoots (σ s) S) :
    smallRoots (σ s) T ⊆ smallRoots (σ (s + 20)) S :=
  fun _ ha ↦ mem_smallRoots_of_subset_smallRoots hσ ha hT

variable {K ι κ : Type*} [Field K] [Fintype ι] {B : Set K}

theorem mem_boundedFractions_of_mulVec_eq (card : Fintype.card ι ≤ σ s) {A : Matrix κ ι K}
    (injective : Function.Injective A.mulVec) {x : ι → K} {b : κ → K} (eq : A.mulVec x = b)
    (hA : ∀ t i, A t i ∈ smallPolyValues (σ s) B) (hb : ∀ t, b t ∈ smallPolyValues (σ s) B)
    (i : ι) :
    x i ∈ boundedFractions (σ (s + 4)) B := by
  obtain ⟨c, small, ne, solves⟩ := exists_solution_mem_smallPolyValues (s := s + 1) (S := B)
    (v := Option.elim' b A.col) (x := Option.elim' (-1) x) (k₀ := none) (by small)
    (by rintro (_ | i) t <;> dsimp <;> small)
    (by simp [← eq, Matrix.mulVec, dotProduct, mul_comm]) (by simp)
  have multiple : -c none • x = c ∘ some := injective <| funext fun t ↦ by
    rw [Matrix.mulVec_smul, eq]
    simpa [Matrix.mulVec, dotProduct, mul_comm, neg_eq_iff_add_eq_zero] using solves t
  exact ⟨c (some i), by small, -c none, by small, neg_ne_zero.2 ne, congrFun multiple i⟩

theorem mem_smallRoots_of_mulVec_eq (hσ : σ.Absorbs id) (card : Fintype.card ι ≤ σ s)
    {A : Matrix κ ι K} (injective : Function.Injective A.mulVec) {x : ι → K} {b : κ → K}
    (eq : A.mulVec x = b) (hA : ∀ t i, A t i ∈ smallRoots (σ s) B)
    (hb : ∀ t, b t ∈ smallRoots (σ s) B) (i : ι) : x i ∈ smallRoots (σ (s + 20)) B :=
  have quotient : x i ∈ boundedFractions (σ (s + 4)) (smallRoots (σ s) B) :=
    mem_boundedFractions_of_mulVec_eq card injective
    eq (fun _ _ ↦ mem_smallPolyValues_of_mem (hA _ _)) (fun _ ↦
      mem_smallPolyValues_of_mem (hb _)) i
  mem_smallRoots_of_subset_smallRoots hσ
    (mem_smallRoots_of_mem_boundedFractions quotient) subset_rfl

end Size
