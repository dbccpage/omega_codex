import Gln.ForMathlib.Elimination.Polynomial.Ball
import Gln.ForMathlib.Field.Adjoin
later_mathlib

open MvPolynomial Set

namespace Size

variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {σ : GrowthScale} {s t g g' : ℕ}
    {S T : Set R}
  {a b : R} {P : MvPolynomial τ R}

theorem Exceptional.mono {x : ι → R} (hx : Exceptional g x) (hg : g ≤ g') : Exceptional g' x :=
  hx.imp fun _ h => ⟨h.1, h.2.1.mono hg, h.2.2⟩

theorem HasSmallRelation.mono {x : τ → R} (hx : HasSmallRelation g S x) (hg : g ≤ g') (hS : S ⊆ T) :
    HasSmallRelation g' T x := hx.imp fun _ h => ⟨smallPolysOver_mono hg hS h.1, h.2⟩

theorem hasSmallRelation_image_iff {φ : R →+* R'} (hφ : ∀ a ∈ smallPolyValues g S, φ a = 0 → a = 0)
    {x : τ → R'} :
    HasSmallRelation g (φ '' S) x ↔ ∃ P ∈ smallPolysOver g S τ, P ≠ 0 ∧ eval₂ φ x P = 0 := by
  have zero_iff (P) (hP : P ∈ smallPolysOver g S τ) : map φ P = 0 ↔ P = 0 := by
    simp only [MvPolynomial.ext_iff, coeff_map, AddMonoidAlgebra.coeff_zero]
    exact forall_congr' fun m ↦ ⟨hφ _ (coeff_mem_smallPolyValues hP m), by simp +contextual⟩
  rw [HasSmallRelation, ← image_map_smallPolysOver, exists_mem_image]
  exact exists_congr fun P ↦ and_congr_right fun hP ↦ by rw [Ne, zero_iff P hP, eval_map]

theorem hasSmallRelation_empty_iff_exceptional [CharZero R] {x : τ → R} :
    HasSmallRelation g ∅ x ↔ Exceptional g x := by
  simpa [smallPolysOver, mem_smallPolyValues_range_X, and_left_comm] using!
    hasSmallRelation_image_iff (S := ∅) (φ := algebraMap ℤ R) (by simp)

theorem HasSmallRelation.of_comp {x : τ → R} {e : ι → τ} (hx : HasSmallRelation g S (x ∘ e))
    (he : Function.Injective e) : HasSmallRelation g S x := by
  obtain ⟨P, hP, ne, root⟩ := hx
  exact ⟨rename e P, rename_mem_smallPolysOver hP e,
    (map_ne_zero_iff _ (rename_injective e he)).2 ne,
    by rwa [eval_rename]⟩

theorem hasSmallRelation_map_iff {φ : R →+* R'} (hφ : Function.Injective φ) {x : τ → R} :
    HasSmallRelation g (φ '' S) (φ ∘ x) ↔ HasSmallRelation g S x := by
  rw [hasSmallRelation_image_iff fun _ _ ↦ (map_eq_zero_iff φ hφ).1]
  simp only [← eval₂_comp, map_eq_zero_iff φ hφ, HasSmallRelation]

theorem hasSmallRelation_sumElim_iff {c : ι → R} {x : τ → R} :
    HasSmallRelation g S (Sum.elim c x) ↔
      HasSmallRelation g S c ∨ HasSmallRelation g (S ∪ range c) x := by
  by_cases hc : HasSmallRelation g S c
  · exact iff_of_true (.of_comp (e := Sum.inl) hc Sum.inl_injective) (.inl hc)
  have free : ∀ Q ∈ smallPolysOver g S ι, eval c Q = 0 → Q = 0 := fun Q hQ zero ↦
    by_contra fun ne ↦ hc ⟨Q, hQ, ne, zero⟩
  have constants : S ∪ range c = eval c '' (C '' S ∪ range X) := by
    simp [image_union, image_image, ← range_comp, Function.comp_def]
  let e := ((renameEquiv R (Equiv.sumComm ι τ)).trans (sumAlgEquiv R τ ι)).toRingEquiv.toRingHom
  have small : smallPolysOver g (C '' S ∪ range X) τ = e '' smallPolysOver g S (ι ⊕ τ) := by
    rw [smallPolysOver, smallPolysOver, image_smallPolyValues]
    simp [e, image_union, image_image, ← range_comp, Function.comp_def, Sum.range_eq, union_assoc]
  have value : (eval₂Hom (eval c) x).comp e = eval (Sum.elim c x) :=
    ringHom_ext (by simp [e]) (by simp [e])
  rw [or_iff_right hc, constants, hasSmallRelation_image_iff free, small, exists_mem_image]
  simp only [HasSmallRelation, map_ne_zero_iff e (RingEquiv.injective _), ← value]
  rfl

theorem HasSmallRelation.exists_totalDegree_le {A : Type*} [CommRing A] [Algebra A R] {x : τ → R}
    (hx : HasSmallRelation g S x) (hS : S ⊆ range (algebraMap A R)) :
    ∃ P : MvPolynomial τ A, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval x P = 0 := by
  obtain ⟨_, small, ne, root⟩ := hx.mono le_rfl hS
  rw [← image_univ, ← image_map_smallPolysOver] at small
  obtain ⟨P, hP, rfl⟩ := small
  exact ⟨P, ne_zero_of_map ne, totalDegree_le_of_mem_smallPolysOver hP, by rwa [eval_map] at root⟩

theorem HasSmallRelation.not_algebraicIndependent {A : Type*} [CommRing A] [Algebra A R] {x : τ → R}
    (hx : HasSmallRelation g S x) (hS : S ⊆ range (algebraMap A R)) :
    ¬ AlgebraicIndependent A x := by
  obtain ⟨P, ne, -, root⟩ := hx.exists_totalDegree_le hS
  exact fun independent => ne (independent.eq_zero_of_aeval_eq_zero P root)

theorem exceptional_map_iff {φ : R →+* R'} (hφ : Function.Injective φ) {x : ι → R} :
    Exceptional g (φ ∘ x) ↔ Exceptional g x := by
  simp only [Exceptional, ← φ.map_aeval_int, map_eq_zero_iff φ hφ]

theorem not_exceptional_of_algebraicIndependent {A : Type*} [CommRing A] [Algebra A R] [CharZero R]
    {x : ι → R} (hx : AlgebraicIndependent A x) : ¬ Exceptional g x := fun h =>
  (hasSmallRelation_empty_iff_exceptional.mpr h).not_algebraicIndependent (Set.empty_subset _) hx

theorem hasSmallRelation_iff_exists_aeval_eq_zero {k A τ : Type*} [Field k] {S : Set k} [CommRing A]
    [Nontrivial A] [Algebra k A] {t : τ → A} : HasSmallRelation g (algebraMap k A '' S) t ↔
      ∃ P ∈ smallPolysOver g S τ, P ≠ 0 ∧ aeval t P = 0 :=
  hasSmallRelation_image_iff (by simp)

theorem mem_smallPolyValues_iff_exists_aeval {k A τ : Type*} [CommRing k] {S : Set k} [CommRing A]
    [Algebra k A] {t : τ → A} {a : A} : a ∈ smallPolyValues g (algebraMap k A '' S ∪ range t) ↔
      ∃ P ∈ smallPolysOver g S τ, aeval t P = a := by
  simp only [mem_smallPolyValues_union_range, ← image_map_smallPolysOver, exists_mem_image,
    eval_map,
    aeval_def]

theorem smallRoots_mono (hg : g ≤ g') (hS : S ⊆ T) : smallRoots g S ⊆ smallRoots g' T :=
  fun _ ha => ha.imp fun _ h => ⟨smallPolyValues_mono hg (by gcongr) h.1, h.2⟩

theorem mem_smallRoots_of_le (ha : a ∈ smallRoots (σ s) S) (hst : s ≤ t) : a ∈ smallRoots (σ t) S :=
  smallRoots_mono (σ.mono hst) Subset.rfl ha

theorem smallRoots_smallPolyValues_subset :
    smallRoots g (smallPolyValues g' S) ⊆ smallRoots (g * (g' + 2)) S := by
  rintro a ⟨P, hP, ne, root⟩
  refine ⟨P, smallPolyValues_smallPolyValues_subset
    (smallPolyValues_mono le_rfl (insert_subset ?_ ?_) hP), ne, root⟩
  · exact mem_smallPolyValues_self (by omega) (mem_insert ..)
  · exact (image_smallPolyValues Polynomial.C).le.trans
      (smallPolyValues_mono g'.le_succ (subset_insert ..))

theorem mem_smallRoots_of_subset_smallPolyValues (ha : a ∈ smallRoots (σ s) T)
    (hT : T ⊆ smallPolyValues (σ s) S) : a ∈ smallRoots (σ (s + 2)) S :=
  smallRoots_mono (GrowthScale.mul_le (σ.mono s.le_succ) (GrowthScale.add_le le_rfl (σ.two_le s)))
    Subset.rfl (smallRoots_smallPolyValues_subset (smallRoots_mono le_rfl hT ha))

theorem mem_smallRoots_iff_hasSmallRelation :
    a ∈ smallRoots g S ↔ HasSmallRelation g S fun _ : Unit => a := by
  have root (Q : MvPolynomial Unit R) :
      (uniqueAlgEquiv R Unit Q).IsRoot a ↔ eval (fun _ => a) Q = 0 :=
    Eq.congr_left eval₂_const_uniqueAlgEquiv
  simp only [smallRoots, HasSmallRelation, mem_ofPred, mem_smallPolyValues_iff_uniqueAlgEquiv,
    exists_exists_and_eq_and,
    root, EmbeddingLike.map_ne_zero_iff]

theorem HasSmallRelation.or_mem_smallRoots_of_optionElim {y : τ → R}
    (h : HasSmallRelation g S fun o : Option τ => o.elim a y) :
    HasSmallRelation g S y ∨ a ∈ smallRoots g (S ∪ range y) := by
  rw [mem_smallRoots_iff_hasSmallRelation]
  refine hasSmallRelation_sumElim_iff.1 (.of_comp ?_ (Equiv.optionEquivSumPUnit.{0} τ).injective)
  convert h with o
  cases o <;> rfl

theorem exists_polynomial_of_mem_smallRoots (ha : a ∈ smallRoots g S) : ∃ P : Polynomial R, P ≠ 0 ∧
    P.IsRoot a ∧ P.natDegree ≤ g ∧ ∀ i, P.coeff i ∈ smallPolyValues g S :=
  ha.imp fun _ h => ⟨h.2.1, h.2.2, natDegree_le_of_mem_smallPolyValues h.1,
    polynomial_coeff_mem_smallPolyValues h.1⟩

theorem map_mem_smallRoots_iff {φ : R →+* R'} (hφ : Function.Injective φ) :
    φ a ∈ smallRoots g (φ '' S) ↔ a ∈ smallRoots g S := by
  simp only [mem_smallRoots_iff_hasSmallRelation]
  exact hasSmallRelation_map_iff hφ (x := fun _ => a)

theorem algebraMap_mem_smallRoots {k : Type*} [CommRing k] [Algebra k R] [FaithfulSMul k R] {c : k}
    (hc : c ∈ smallRoots g ∅) : algebraMap k R c ∈ smallRoots g S :=
  smallRoots_mono le_rfl
    (by simp) ((map_mem_smallRoots_iff (FaithfulSMul.algebraMap_injective k R)).2 hc)

theorem zero_mem_smallRoots [Nontrivial R] : (0 : R) ∈ smallRoots (σ s) S :=
  ⟨Polynomial.X, mem_smallPolyValues_of_mem (mem_insert _ _), Polynomial.X_ne_zero, by simp⟩

theorem mem_smallRoots_of_pow_mem_boundedFractions {n : ℕ} (ha : a ^ n ∈ boundedFractions g S)
    (pos : 0 < n) (le : g + n ≤ g') : a ∈ smallRoots g' S := by
  obtain ⟨p, hp, q, hq, ne, eq⟩ := ha
  let f := Polynomial.C q * Polynomial.X ^ n - Polynomial.C p
  have small : f ∈ smallPolyValues (g + n) (insert Polynomial.X (Polynomial.C '' S)) := by
    have norm_le : 2 ^ g * 1 + 2 ^ g ≤ 2 ^ (g + n) := by
      grind [Nat.pow_le_pow_right two_pos (Nat.add_le_add_left pos g)]
    have leading := (polynomial_C_mem_smallPolyValues hq).mul (.pow_of_mem (mem_insert ..) n)
    have constant := (polynomial_C_mem_smallPolyValues hp).mono le_rfl (g.le_add_right n)
    exact (leading.sub constant).mono norm_le le_rfl
  have coeff : f.coeff n = q := by simp [f, Polynomial.coeff_C, pos.ne']
  have nonzero : f ≠ 0 := fun zero ↦ ne (by rw [← coeff, zero, Polynomial.coeff_zero])
  exact smallRoots_mono le Subset.rfl ⟨f, small, nonzero, by simp [f, eq]⟩

theorem mem_boundedFractions_of_mem_smallPolyValues [Nontrivial R]
    (ha : a ∈ smallPolyValues g S) : a ∈ boundedFractions g S :=
  ⟨a, ha, 1, one_mem_smallPolyValues, one_ne_zero, one_mul a⟩

theorem mem_smallRoots_succ_of_mem_smallPolyValues [Nontrivial R]
    (ha : a ∈ smallPolyValues g S) : a ∈ smallRoots (g + 1) S :=
  mem_smallRoots_of_pow_mem_boundedFractions
    (mem_boundedFractions_of_mem_smallPolyValues (by simpa)) one_pos le_rfl

theorem mem_smallRoots_of_mem [Nontrivial R] (ha : a ∈ S) : a ∈ smallRoots (σ s) S :=
  smallRoots_mono (σ.two_le s) Subset.rfl
    (mem_smallRoots_succ_of_mem_smallPolyValues (mem_smallPolyValues_self le_rfl ha))

theorem one_mem_smallRoots [Nontrivial R] : (1 : R) ∈ smallRoots (σ s) S :=
  smallRoots_mono (σ.two_le s) Subset.rfl
    (mem_smallRoots_succ_of_mem_smallPolyValues (g := 1) one_mem_smallPolyValues)

theorem mem_smallRoots_of_pow_eq_one [Nontrivial R] {n : ℕ} (pos : 0 < n) (hn : n ≤ σ s)
    (ha : a ^ n = 1) : a ∈ smallRoots (σ (s + 2)) S := by
  refine mem_smallRoots_of_pow_mem_boundedFractions (g := 0) ?_ pos
    (by simpa using hn.trans (σ.mono le_self_add))
  simpa [ha] using mem_boundedFractions_of_mem_smallPolyValues one_mem_smallPolyValues

theorem mem_smallRoots_of_mem_boundedFractions (ha : a ∈ boundedFractions (σ s) S) :
    a ∈ smallRoots (σ (s + 1)) S :=
  mem_smallRoots_of_pow_mem_boundedFractions (by simpa) one_pos (σ.strictMono s.lt_succ_self)

theorem boundedFractions_mono (hg : g ≤ g') (hS : S ⊆ T) :
    boundedFractions g S ⊆ boundedFractions g' T :=
  fun _ ⟨p, hp, q, hq, h⟩ => ⟨p, smallPolyValues_mono hg hS hp, q,
    smallPolyValues_mono hg hS hq, h⟩

theorem mem_boundedFractions_of_le (ha : a ∈ boundedFractions (σ s) S) (hst : s ≤ t) :
    a ∈ boundedFractions (σ t) S :=
  boundedFractions_mono (σ.mono hst) Subset.rfl ha

theorem boundedFractions_eq_div {K : Type*} [Field K] {S : Set K} :
    boundedFractions g S = image2 (· / ·) (smallPolyValues g S) (smallPolyValues g S) := by
  refine Subset.antisymm (fun a ⟨p, hp, q, hq, ne, eq⟩ ↦ ⟨p, hp, q, hq, by simp [← eq, ne]⟩) ?_
  rintro _ ⟨p, hp, q, hq, rfl⟩
  obtain rfl | ne := eq_or_ne q 0
  · simpa using mem_boundedFractions_of_mem_smallPolyValues zero_mem_smallPolyValues
  · exact ⟨p, hp, q, hq, ne, mul_div_cancel₀ p ne⟩

theorem mem_smallRoots_of_mem_smallPolyValues [Nontrivial R]
    (ha : a ∈ smallPolyValues (σ s) S) :
    a ∈ smallRoots (σ (s + 1)) S :=
  mem_smallRoots_of_mem_boundedFractions (mem_boundedFractions_of_mem_smallPolyValues ha)

theorem exists_common_denom_mem_nonZeroDivisors {I : Finset ι} {z : ι → R}
    (regular : ∀ q ∈ smallPolyValues g S, q ≠ 0 → q ∈ nonZeroDivisors R)
    (hz : ∀ i ∈ I, z i ∈ boundedFractions g S) :
    ∃ d ∈ smallPolyValues (I.card * g) S, d ∈ nonZeroDivisors R ∧
    ∀ i ∈ I, d * z i ∈ smallPolyValues (I.card * g) S := by
  classical
  choose! p hp q hq q_ne q_mul using hz
  refine ⟨∏ i ∈ I, q i, prod_mem_smallPolyValues_mul hq, prod_mem fun i hi ↦
    regular _ (hq i hi) (q_ne i hi),
    fun i hi ↦ ?_⟩
  rw [← Finset.prod_erase_mul _ _ hi, mul_assoc, q_mul i hi, ← I.card_erase_add_one hi, add_one_mul]
  exact mul_mem_smallPolyValues_add (prod_mem_smallPolyValues_mul fun j hj ↦
    hq j (I.erase_subset i hj)) (hp i hi)

theorem exists_mul_mem_smallPolyValues_of_mem_boundedFractions [IsDomain R] [Fintype ι]
    (card : Fintype.card ι ≤ σ s) {y : ι → R} (hy : ∀ i, y i ∈ boundedFractions (σ s) S) :
    ∃ c ∈ smallPolyValues (σ (s + 2)) S, c ≠ 0 ∧ ∀ i, c * y i ∈ smallPolyValues
    (σ (s + 2)) S := by
  obtain ⟨c, hc, regular, clears⟩ := exists_common_denom_mem_nonZeroDivisors (I := .univ)
    (fun _ _ ↦ mem_nonZeroDivisors_of_ne_zero) fun i _ ↦ hy i
  have le := smallPolyValues_mono (S := S)
    (σ.le_size_of_level_le (GrowthScale.mul_le card le_rfl) (s + 1).le_succ) subset_rfl
  exact ⟨c, le hc, nonZeroDivisors.ne_zero regular, fun i ↦ le (clears i (Finset.mem_univ i))⟩

theorem mem_boundedFractions_range {w : ι → R} : a ∈ boundedFractions g (range w) ↔ ∃ p q :
    MvPolynomial ι ℤ,
    PolySizeLE g p ∧ PolySizeLE g q ∧ aeval w q ≠ 0 ∧ aeval w q * a = aeval w p := by
  simp only [boundedFractions, mem_ofPred, mem_smallPolyValues_range, exists_exists_and_eq_and,
    exists_and_left]

theorem IsAlgebraicOfSize.mem_smallRoots [CharZero R] {y : ι → R} (ha : IsAlgebraicOfSize g y a)
    (hy : ¬ Exceptional g y) : a ∈ smallRoots g (range y) := by
  simpa [hasSmallRelation_empty_iff_exceptional,
    hy] using (hasSmallRelation_empty_iff_exceptional.2 ha).or_mem_smallRoots_of_optionElim

theorem Exceptional.mem_smallRoots [CharZero R] {a : R} (ha : Exceptional g ![a]) :
    a ∈ smallRoots g ∅ := by
  rw [← hasSmallRelation_empty_iff_exceptional, ← Matrix.const_fin1_eq a] at ha
  exact mem_smallRoots_iff_hasSmallRelation.2
    (.of_comp (e := fun _ : Fin 1 => ()) ha (Function.injective_of_subsingleton _))

theorem HasSmallRelation.of_mem_smallRoots {x : τ → R} {i : τ}
    (hi : x i ∈ smallRoots g (S ∪ x '' {i}ᶜ)) :
    HasSmallRelation g S x := by
  rw [mem_smallRoots_iff_hasSmallRelation, image_eq_range] at hi
  let e : ({i}ᶜ : Set τ) ⊕ Unit → τ := Sum.elim (↑) fun _ ↦ i
  have relation : HasSmallRelation g S (x ∘ e) := by
    rw [Sum.comp_elim]
    exact hasSmallRelation_sumElim_iff.2 (.inr hi)
  exact relation.of_comp
    (Subtype.val_injective.sumElim (Function.injective_of_subsingleton _) fun j _ ↦ j.2)

theorem isAlgebraicOfSize_of_mem_smallRoots [CharZero R] {y : ι → R}
    (ha : a ∈ smallRoots g (range y)) :
    IsAlgebraicOfSize g y a := by
  refine hasSmallRelation_empty_iff_exceptional.1
    (.of_mem_smallRoots (i := none) (smallRoots_mono le_rfl ?_ ha))
  exact range_subset_iff.2 fun i => .inr ⟨some i, by simp, rfl⟩

theorem isAlgebraic_of_mem_smallRoots {A : Subring R} (hS : S ⊆ A) (ha : a ∈ smallRoots g S) :
    IsAlgebraic A a := by
  have dep := (mem_smallRoots_iff_hasSmallRelation.1 ha).not_algebraicIndependent (A := A)
    fun c hc => ⟨⟨c, hS hc⟩, rfl⟩
  rwa [algebraicIndependent_unique_type_iff, Transcendental, not_not] at dep

theorem exists_mem_smallRoots (ha : IsAlgebraic (Subring.closure S) a) :
    ∃ g, a ∈ smallRoots g S := by
  obtain ⟨P, ne, root⟩ := ha
  choose size mem using fun c : Subring.closure S => exists_mem_smallPolyValues_of_mem_closure c.2
  obtain ⟨g, hg⟩ : ∃ g, ∀ i, size (P.coeff i) ≤ g := by
    simpa [bddAbove_def] using (P.finite_range_coeff.image size).bddAbove
  let Q := P.map (Subring.closure S).subtype
  have coeff (i) : Q.coeff i ∈ smallPolyValues g S := by
    simpa [Q] using smallPolyValues_mono (hg i) Subset.rfl (mem (P.coeff i))
  have Q_ne : Q ≠ 0 := (Polynomial.map_ne_zero_iff Subtype.val_injective).2 ne
  have Q_root : Q.IsRoot a := (Polynomial.eval_map _ a).trans root
  exact ⟨g + 2 * Q.natDegree, Q, polynomial_mem_smallPolyValues_of_coeff le_rfl coeff, Q_ne, Q_root⟩

theorem eventually_mem_smallRoots {K : Type*} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : IsAlgebraic (IntermediateField.adjoin ℚ S) a) :
    ∀ᶠ g in Filter.atTop, a ∈ smallRoots g S := by
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  replace ha := (IntermediateField.isAlgebraic_adjoin_iff.1 ha).adjoin_restrictScalars ℤ
  rw [Algebra.adjoin_int] at ha
  obtain ⟨g, hg⟩ := exists_mem_smallRoots (S := S) ha
  exact Filter.eventually_atTop.2 ⟨g, fun _ le => smallRoots_mono le subset_rfl hg⟩

theorem ncard_smallRoots_le_mul [IsDomain R] (hS : S.Finite) : (smallRoots g S).Finite ∧
    (smallRoots g S).ncard ≤
      (smallPolyValues g (insert Polynomial.X (Polynomial.C '' S))).ncard * g := by
  classical
  obtain ⟨finite, -⟩ :=
    ncard_smallPolyValues_le (g := g) ((hS.image Polynomial.C).insert Polynomial.X)
  have few_roots (P) (hP : P ∈ finite.toFinset) : P.roots.toFinset.card ≤ g := by
    grw [Multiset.toFinset_card_le, P.card_roots',
      natDegree_le_of_mem_smallPolyValues (finite.mem_toFinset.1 hP)]
  have subset : smallRoots g S ⊆ finite.toFinset.biUnion fun P => P.roots.toFinset :=
    fun a ⟨P, hP, root⟩ => Finset.mem_biUnion.2 ⟨P, by simpa using hP, by simpa using root⟩
  refine ⟨(Finset.finite_toSet _).subset subset, (ncard_le_ncard subset).trans ?_⟩
  grw [ncard_coe_finset, Finset.card_biUnion_le_card_mul _ _ _ few_roots,
    ncard_eq_toFinset_card _ finite]

theorem ncard_smallRoots_le [IsDomain R] (hS : S.Finite) (card : S.ncard ≤ σ.dim s) :
    (smallRoots (σ s) S).Finite ∧ (smallRoots (σ s) S).ncard ≤ 2 ^ σ (s + 4) := by
  have few_generators : (insert Polynomial.X (Polynomial.C '' S)).ncard ≤ σ.dim (s + 1) :=
    (ncard_insert_le _ _).trans <| GrowthScale.add_le_dim ((ncard_image_le hS).trans card)
      (GrowthScale.le_dim_of_le_add_two (by omega))
  obtain ⟨finite, count⟩ := ncard_smallRoots_le_mul (g := σ s) hS
  exact ⟨finite, count.trans <| GrowthScale.mul_le_two_pow
    (ncard_smallPolyValues_le_two_pow ((hS.image _).insert _) few_generators)
    (GrowthScale.le_two_pow_of_le (σ.mono le_self_add))⟩

end Size
