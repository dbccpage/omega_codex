import Gln.ForMathlib.Elimination.SameSmallRelations

open MvPolynomial Set

namespace Size

universe u v

variable {R : Type*} [CommRing R] {κ τ : Type*} [Fintype κ] {σ : GrowthScale} {s g : ℕ}

theorem _root_.GrowthScale.three_mul_le (σ : GrowthScale) (s : ℕ) : 3 * σ s ≤ σ (s + 2) :=
  GrowthScale.mul_le ((σ.two_le s).trans_lt (σ.strictMono s.lt_succ_self)) (σ.mono s.le_succ)

section Ring

variable {S : Set R} {a b : R}

theorem exists_isRoot_map_of_mem_smallRoots {R' : Type*} [CommRing R'] (φ : R →+* R') {a : R'}
    (ha : a ∈ smallRoots g (φ '' S)) :
    ∃ P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' S)), P ≠ 0 ∧
    (P.map φ).IsRoot a := by
  obtain ⟨Q, hQ, ne, root⟩ := ha
  obtain ⟨P, hP, rfl⟩ := (image_polynomialMap_smallPolyValues φ).ge hQ
  exact ⟨P, hP, fun zero => ne (by simp [zero]), root⟩

theorem exists_forall_isRoot_of_mem_smallRoots [IsDomain R] {I : Finset τ} {x : τ → R}
    (hx : ∀ i ∈ I, x i ∈ smallRoots g S) {d : ℕ}
    (le : I.card * g ≤ d) : ∃ P ∈ smallPolyValues d (insert Polynomial.X (Polynomial.C '' S)),
    P ≠ 0 ∧ ∀ i ∈ I, P.IsRoot (x i) := by
  choose! P small ne root using hx
  exact ⟨∏ i ∈ I, P i, smallPolyValues_mono le subset_rfl (prod_mem_smallPolyValues_mul small),
    Finset.prod_ne_zero_iff.2 ne,
    fun i hi ↦ (root i hi).dvd (Finset.dvd_prod_of_mem P hi)⟩

theorem intCast_mem_smallRoots [Nontrivial R] {n : ℤ} (hn : n.natAbs ≤ 2 ^ g) :
    (n : R) ∈ smallRoots (g + 1) S :=
  mem_smallRoots_succ_of_mem_smallPolyValues (intCast_mem_smallPolyValues hn)

theorem neg_mem_smallRoots (ha : a ∈ smallRoots g S) : -a ∈ smallRoots g S := by
  obtain ⟨P, hP, ne, root⟩ := ha
  refine ⟨P.comp (-Polynomial.X),
    hP.map_of_degree_one (Polynomial.compRingHom (-Polynomial.X)) ?_, by simpa, ?_⟩
  · rintro _ (rfl | ⟨c, hc, rfl⟩)
    · simpa using (IsSignedMonomialSum.of_mem (mem_insert ..)).neg
    · simpa using IsSignedMonomialSum.of_mem (mem_insert_of_mem _ (mem_image_of_mem _ hc))
  · simpa [Polynomial.eval_comp] using root

theorem mem_smallRoots_of_isConjRoot {k : Type*} [Field k] [Algebra k R]
    (hS : S ⊆ range (algebraMap k R)) (h : IsConjRoot k a b) (ha : a ∈ smallRoots g S) :
    b ∈ smallRoots g S := by
  obtain ⟨S, rfl⟩ := subset_range_iff_exists_image_eq.1 hS
  obtain ⟨P, hP, ne, root⟩ := ha
  refine ⟨P, hP, ne, ?_⟩
  obtain ⟨Q, -, rfl⟩ := (image_polynomialMap_smallPolyValues (algebraMap k R)).ge hP
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at root ⊢
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (h ▸ minpoly.dvd k a root) (minpoly.aeval k b)

end Ring

theorem isAlgebraic_of_mem_smallRoots_of_isAlgebraic {K Ω : Type*} [CommRing K] [IsDomain K]
    [CommRing Ω] [IsDomain Ω] [Algebra K Ω] {U : Set Ω} {x : Ω} (hU : ∀ u ∈ U, IsAlgebraic K u)
    (hx : x ∈ smallRoots g U) : IsAlgebraic K x :=
  have over_closure : IsAlgebraic (Subalgebra.algebraicClosure K Ω) x :=
    isAlgebraic_of_mem_smallRoots (A := (Subalgebra.algebraicClosure K Ω).toSubring) hU hx
  over_closure.restrictScalars K

theorem isAlgebraic_rat_of_mem_smallRoots {a : ℂ} (ha : a ∈ smallRoots g ∅) : IsAlgebraic ℚ a :=
  isAlgebraic_of_mem_smallRoots_of_isAlgebraic (by simp) ha

theorem isAlgebraic_adjoin_of_mem_smallRoots_union {k : Type*} [CommRing k] [Algebra k R]
    {S U : Set R} {a : R} (hS : S ⊆ range (algebraMap k R)) (ha : a ∈ smallRoots g (S ∪ U)) :
    IsAlgebraic (Algebra.adjoin k U) a :=
  isAlgebraic_of_mem_smallRoots (A := (Algebra.adjoin k U).toSubring)
    (union_subset (hS.trans (Subalgebra.range_subset _)) Algebra.subset_adjoin) ha

theorem isAlgebraic_adjoin_of_mem_smallRoots (k : Type*) [CommRing k] [Algebra k R] {S : Set R}
    {a : R} (ha : a ∈ smallRoots g S) : IsAlgebraic (Algebra.adjoin k S) a :=
  isAlgebraic_adjoin_of_mem_smallRoots_union (empty_subset _) (by rwa [empty_union])

section Subfamilies

variable {ι : Type*} {S : Set R} {a : R}

theorem HasSmallRelation.comp_surjective {x : τ → R} (hx : HasSmallRelation g S x) {e : ι → τ}
    (he : Function.Surjective e) : HasSmallRelation g S (x ∘ e) := by
  refine .of_comp ?_ (Function.injective_surjInv he)
  rwa [Function.comp_assoc, Function.comp_surjInv]

theorem not_hasSmallRelation_option {t : τ → R} (ht : ¬ HasSmallRelation g S t)
    (ha : a ∉ smallRoots g (S ∪ range t)) : ¬ HasSmallRelation g S fun o : Option τ ↦ o.elim a t :=
  fun h ↦ h.or_mem_smallRoots_of_optionElim.elim ht ha

theorem not_hasSmallRelation_of_isEmpty [IsEmpty ι] (y : ι → R) : ¬ HasSmallRelation g S y := by
  rintro ⟨P, -, ne, root⟩
  obtain ⟨c, rfl⟩ := C_surjective _ P
  simp_all

theorem HasSmallRelation.insert_elim {y : ι → R} {J : Set ι} {i : ι}
    (h : HasSmallRelation g S fun j : ↥(insert i J) => y j) :
    (HasSmallRelation g S fun j : J => y j) ∨ y i ∈ smallRoots g (S ∪ y '' J) := by
  let e (o : Option J) : ↥(insert i J) := o.elim ⟨i, .inl rfl⟩ fun j => ⟨j, .inr j.2⟩
  have surjective : Function.Surjective e := by
    simp +contextual [Function.Surjective, Option.exists, e, Subtype.ext_iff, or_imp]
  rw [image_eq_range]
  refine HasSmallRelation.or_mem_smallRoots_of_optionElim ?_
  convert h.comp_surjective surjective with (_ | _) <;> rfl

variable [IsDomain R]

theorem exists_not_hasSmallRelation_forall_mem_smallRoots [Finite ι] (σ : GrowthScale) (s : ℕ)
    (S : Set R) (y : ι → R) : ∃ J : Set ι,
      (¬ HasSmallRelation (σ s) S fun j : J => y j) ∧ ∀ i, y i ∈ smallRoots (σ s) (S ∪ y '' J) := by
  obtain ⟨J, free, maximal⟩ := Finite.exists_maximal
    (s := {J : Set ι | ¬ HasSmallRelation (σ s) S fun j : J => y j}) (toFinite _)
    ⟨∅, not_hasSmallRelation_of_isEmpty _⟩
  refine ⟨J, free, fun i => by_contra fun not_root => not_root ?_⟩
  have mem : i ∈ J :=
    maximal (·.insert_elim.elim free not_root) (subset_insert i J) (mem_insert i J)
  exact mem_smallRoots_of_mem (.inr (mem_image_of_mem y mem))

theorem HasSmallRelation.exists_mem_smallRoots [Finite τ] {x : τ → R}
    (hx : HasSmallRelation (σ s) S x) : ∃ i, x i ∈ smallRoots (σ s) (S ∪ x '' {i}ᶜ) := by
  obtain ⟨J, free, roots⟩ := exists_not_hasSmallRelation_forall_mem_smallRoots σ s S x
  obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by_contra fun all ↦
    free (hx.comp_surjective fun i ↦ ⟨⟨i, by grind⟩, rfl⟩)
  exact ⟨i, smallRoots_mono le_rfl (by grind) (roots i)⟩

theorem hasSmallRelation_of_not_algebraicIndependent {A : Type*} [CommRing A] [Algebra A R]
    (hS : S ⊆ range (algebraMap A R)) {B : Set R} {x : κ → R} (hx : AlgebraicIndependent A x)
    (mem : ∀ j, x j ∈ B) (related : ∀ u : Option κ → R, (∀ o, u o ∈ B) → HasSmallRelation (σ s) S u)
    [Finite τ] {t : τ → R} (ht : ∀ i, t i ∈ B) (dependent : ¬ AlgebraicIndependent A t) :
    HasSmallRelation (σ s) S t := by
  by_contra free
  obtain ⟨J, free_J, roots_x⟩ :=
    exists_not_hasSmallRelation_forall_mem_smallRoots σ s (S ∪ range t) x
  let u : τ ⊕ J → R := Sum.elim t fun j => x j
  have members : ∀ i, u i ∈ B := Sum.rec ht fun j ↦ mem j
  have := Fintype.ofFinite (τ ⊕ J)
  have short : Nat.card (τ ⊕ J) ≤ Nat.card κ := not_lt.1 fun lt => by
    obtain ⟨e⟩ : Nonempty (Option κ ↪ τ ⊕ J) :=
      Function.Embedding.nonempty_of_card_le (by simpa [-Nat.card_sum] using lt)
    have relation : HasSmallRelation (σ s) S u := (related _ (members <| e ·)).of_comp e.injective
    exact (hasSmallRelation_sumElim_iff.1 relation).elim free free_J
  have algebraic (j : κ) : IsAlgebraic (Algebra.adjoin A (range u)) (x j) := by
    refine isAlgebraic_adjoin_of_mem_smallRoots_union (g := σ s) hS ?_
    rw [Sum.elim_range, ← union_assoc, ← image_eq_range]
    exact roots_x j
  exact dependent ((hx.of_isAlgebraic_of_card_le algebraic short).comp Sum.inl Sum.inl_injective)

end Subfamilies

theorem exists_aeval_eq_zero_of_mem_minimalPrimes {k L : Type*} [Field k] [Field L] [Algebra k L]
    {S : Set k} (card : Fintype.card κ ≤ σ.dim s) {F : Set (MvPolynomial κ k)}
    (small : F ⊆ smallPolysOver (σ s) S κ) {w : κ → L}
    (minimal : RingHom.ker (aeval w) ∈ (Ideal.span F).minimalPrimes) [Finite τ] {e : τ → κ}
    (dependent : ¬ AlgebraicIndependent k (w ∘ e)) :
    ∃ Δ ∈ smallPolysOver (σ (s + 8)) S τ, Δ ≠ 0 ∧ aeval (w ∘ e) Δ = 0 := by
  obtain ⟨T, free, algebraic⟩ := exists_algebraicIndependent_restrict k w
  have := Fintype.ofFinite T
  obtain ⟨l, length, cut⟩ :=
    exists_isIteratedSection_of_mem_minimalPrimes algebraic (f := ((↑) : F → _)) (by simpa)
  have related (u : Option T → L) (hu : ∀ o, u o ∈ range w) :
      HasSmallRelation (σ (s + 8)) (algebraMap k L '' S) u := by
    obtain ⟨j, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 hu)
    obtain ⟨Δ, Δ_small, ne, vanishes⟩ := exists_forall_aeval_comp_eq_zero L card
      (List.forall_mem_map.2 fun (f : F) (_ : f ∈ l) ↦ small f.2)
      (by simp [← length, add_right_comm]) j
    exact hasSmallRelation_iff_exists_aeval_eq_zero.2 ⟨Δ, Δ_small, ne, vanishes w cut⟩
  exact hasSmallRelation_iff_exists_aeval_eq_zero.1 <| hasSmallRelation_of_not_algebraicIndependent
    (image_subset_range ..) free (by simp) related (by simp) dependent

section Field

variable {K : Type u} [Field K] {S : Set K} {a b : K}

variable {κ : Type v} [Fintype κ] {y : κ → K} {i : κ} (card : Fintype.card κ ≤ σ.dim s)
include card

theorem mem_smallRoots_of_forall_isAlgebraic
    (rigid : ∀ (Ω : Type (max u v)) [Field Ω] [Algebra K Ω] (z : κ → Ω),
      IntermediateField.adjoin K (range z) = ⊤ →
      (∀ f ∈ smallPolysOver (σ s) S κ, eval y f = 0 → aeval z f = 0) → SpecializesOver K z y →
        IsAlgebraic K (z i)) : y i ∈ smallRoots (σ (s + 8)) S := by
  let F := {f ∈ smallPolysOver (σ s) S κ | eval y f = 0}
  obtain ⟨Ω, _, _, z, top, minimal, below⟩ :=
    exists_ker_mem_minimalPrimes (y := y) (Ideal.span_le.2 fun f (hf : f ∈ F) ↦ hf.2)
  have algebraic : IsAlgebraic K (z i) :=
    rigid Ω z top (fun f small zero ↦ minimal.le (Ideal.subset_span ⟨small, zero⟩)) below
  obtain ⟨P, P_small, ne, root⟩ := exists_aeval_eq_zero_of_mem_minimalPrimes card (sep_subset ..)
    minimal (e := fun _ : Unit ↦ i) (·.transcendental () algebraic)
  exact mem_smallRoots_iff_hasSmallRelation.2 ⟨P, P_small, ne, below.comp _ P root⟩

theorem mem_smallRoots_of_forall_sameRelations
    (rigid : ∀ (Ω : Type (max u v)) [Field Ω] [Algebra K Ω] (y' : κ → Ω),
    SameRelations (σ s) (graphOn (algebraMap K Ω) S ∪ pairs y y') → IsAlgebraic K (y' i)) :
    y i ∈ smallRoots (σ (s + 8)) S :=
  mem_smallRoots_of_forall_isAlgebraic card fun Ω _ _ z _ zero below ↦
    rigid Ω z ((sameRelations_graph_union_pairs_iff _).2 fun Q hQ ↦ ⟨zero Q hQ, below Q⟩)

end Field

section Domain

variable [IsDomain R] {S T V : Set R} {a b : R}

theorem hasSmallRelation_of_forall_mem_smallRoots [Fintype τ] (card : Fintype.card κ ≤ σ.dim s)
    {w : κ → R} (ρ : κ → ℕ) (U : Finset κ)
    (roots : ∀ i ∈ U, w i ∈ smallRoots (σ s) (S ∪ w '' {j | ρ j < ρ i}))
    (card_eq : Fintype.card τ + U.card = Fintype.card κ + 1) (e : τ → κ) :
    HasSmallRelation (σ (s + 8)) S (w ∘ e) := by
  let φ := algebraMap R (FractionRing R)
  have injective : Function.Injective φ := IsFractionRing.injective ..
  obtain ⟨l, length, small, cut⟩ :=
    exists_isIteratedSection_of_mem_smallRoots (S := φ '' S) (w := φ ∘ w) ρ U fun i hi ↦ by
      simpa [image_union, image_image] using (map_mem_smallRoots_iff injective).2 (roots i hi)
  obtain ⟨Δ, Δ_small, ne, vanishes⟩ :=
    exists_forall_aeval_comp_eq_zero (FractionRing R) card small (by rwa [length]) e
  have root : eval (φ ∘ w ∘ e) Δ = 0 := vanishes (φ ∘ w) cut
  exact (hasSmallRelation_map_iff injective).1 ⟨Δ, Δ_small, ne, root⟩

theorem hasSmallRelation_option (card : Fintype.card κ ≤ σ.dim s) {x : κ → R} {t : Option κ → R}
    (ht : ∀ o, t o ∈ smallRoots (σ s) (S ∪ range x)) : HasSmallRelation (σ (s + 10)) S t := by
  let ρ : κ ⊕ Option κ → ℕ := Sum.elim 0 1
  have few : Fintype.card (κ ⊕ Option κ) ≤ σ.dim (s + 2) := by
    simpa using by linarith [σ.two_le_dim s, σ.two_pow_mul_le_dim (s := s) le_rfl 2]
  have roots (o) : t o ∈ smallRoots (σ (s + 2)) (S ∪ Sum.elim x t '' {j | ρ j < ρ (.inr o)}) :=
    smallRoots_mono (σ.mono le_self_add) (by simp [ρ, subset_def]) (ht o)
  exact hasSmallRelation_of_forall_mem_smallRoots few (w := Sum.elim x t) ρ (.map .inr .univ)
    (Finset.forall_mem_map.2 fun o _ ↦ roots o) (by simp; omega) .inr

theorem mem_smallRoots_trans_of_add_two (hT : T.Finite) (card : T.ncard ≤ σ.dim s)
    (ha : a ∈ smallRoots (σ (s + 2)) (S ∪ T)) (roots_T : T ⊆ smallRoots (σ s) S) :
    a ∈ smallRoots (σ (s + 10)) S := by
  lift T to Finset R using hT
  rw [ncard_coe_finset] at card
  let w (o : Option T) : R := o.elim a (↑)
  let ρ (o : Option T) : ℕ := o.elim 1 0
  have few : Fintype.card (Option T) ≤ σ.dim (s + 2) :=
    calc Fintype.card (Option T) = T.card + 1 := by simp
      _ ≤ 2 ^ 2 * σ.dim s := by linarith [σ.two_le_dim s]
      _ ≤ σ.dim (s + 2) := σ.two_pow_mul_le_dim le_rfl 2
  have roots : ∀ o, w o ∈ smallRoots (σ (s + 2)) (S ∪ w '' {j | ρ j < ρ o})
    | none => smallRoots_mono le_rfl (by simp [w, ρ, subset_def, Option.exists]) ha
    | some b => smallRoots_mono (σ.mono le_self_add) subset_union_left (roots_T b.2)
  have relation : HasSmallRelation (σ (s + 10)) S fun _ : Unit ↦ w none :=
    hasSmallRelation_of_forall_mem_smallRoots few ρ (U := .univ) (fun o _ ↦ roots o)
      (card_eq := by simp [add_comm]) (e := fun _ ↦ none)
  exact mem_smallRoots_iff_hasSmallRelation.2 relation

theorem mem_smallRoots_trans (hT : T.Finite) (card : T.ncard ≤ σ.dim s)
    (ha : a ∈ smallRoots (σ s) (S ∪ T)) (roots_T : T ⊆ smallRoots (σ s) S) :
    a ∈ smallRoots (σ (s + 10)) S :=
  mem_smallRoots_trans_of_add_two hT card (mem_smallRoots_of_le ha le_self_add) roots_T

theorem mem_smallRoots_trans_range {y : κ → R} (card : Fintype.card κ ≤ σ.dim s)
    (ha : a ∈ smallRoots (σ s) (S ∪ range y)) (hy : ∀ i, y i ∈ smallRoots (σ s) S) :
    a ∈ smallRoots (σ (s + 10)) S :=
  mem_smallRoots_trans (finite_range y) ((ncard_range_le_card y).trans card) ha
    (range_subset_iff.2 hy)

theorem mem_smallRoots_of_mem_smallPolyValues_union (hT : T.Finite) (card : T.ncard ≤ σ.dim s)
    (ha : a ∈ smallPolyValues (σ s) (S ∪ T)) (roots_T : T ⊆ smallRoots (σ s) S) :
    a ∈ smallRoots (σ (s + 11)) S :=
  mem_smallRoots_trans (s := s + 1) hT
    (GrowthScale.le_dim_of_level_le card (by omega)) (mem_smallRoots_of_mem_smallPolyValues ha)
    fun _ hb => mem_smallRoots_of_le (roots_T hb) (by omega)

theorem mem_smallRoots_insert_trans (ha : a ∈ smallRoots (σ s) (insert b S))
    (hb : b ∈ smallRoots (σ s) S) :
    a ∈ smallRoots (σ (s + 10)) S :=
  mem_smallRoots_trans (finite_singleton b) (by simpa using one_le_two.trans (σ.two_le_dim s))
    (by simpa using ha) (by simpa using hb)

theorem mem_smallRoots_of_mem_boundedFractions_pair {c : R}
    (hc : c ∈ boundedFractions (σ (s + 1)) {a, b}) (ha : a ∈ smallRoots (σ s) S)
    (hb : b ∈ smallRoots (σ s) S) : c ∈ smallRoots (σ (s + 10)) S :=
  mem_smallRoots_trans_of_add_two (toFinite {a, b})
    ((ncard_insert_le ..).trans (by simpa using σ.two_le_dim s))
    (smallRoots_mono le_rfl subset_union_right (mem_smallRoots_of_mem_boundedFractions hc))
    (pair_subset ha hb)

theorem ncard_le_of_subset_smallRoots (hσ : σ.Absorbs id) (small : S ⊆ smallRoots (σ s) ∅) :
    S.Finite ∧ S.ncard ≤ σ (s + 6) := by
  obtain ⟨finite, count⟩ := ncard_smallRoots_le (R := R) (σ := σ) (s := s) finite_empty (by simp)
  exact ⟨finite.subset small,
    hσ.le_of_le_two_pow (s := s + 4) ((ncard_le_ncard small finite).trans count)⟩

noncomputable def smallPolys (g : ℕ) (τ : Type) : Set (MvPolynomial τ ℂ) :=
  smallPolysOver g (smallRoots g ∅) τ

theorem sub_mem_smallRoots (ha : a ∈ smallRoots (σ s) S) (hb : b ∈ smallRoots (σ s) S) :
    a - b ∈ smallRoots (σ (s + 10)) S :=
  mem_smallRoots_of_mem_boundedFractions_pair (mem_boundedFractions_of_mem_smallPolyValues <|
    sub_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp))
      (mem_smallPolyValues_of_mem (by simp))) ha hb

theorem add_mem_smallRoots (ha : a ∈ smallRoots (σ s) S) (hb : b ∈ smallRoots (σ s) S) :
    a + b ∈ smallRoots (σ (s + 10)) S := by
  simpa using sub_mem_smallRoots ha (neg_mem_smallRoots hb)

theorem mul_mem_smallRoots (ha : a ∈ smallRoots (σ s) S) (hb : b ∈ smallRoots (σ s) S) :
    a * b ∈ smallRoots (σ (s + 10)) S :=
  mem_smallRoots_of_mem_boundedFractions_pair (mem_boundedFractions_of_mem_smallPolyValues <|
    mul_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp))
      (mem_smallPolyValues_of_mem (by simp))) ha hb

theorem mem_smallRoots_of_mul_eq {c : R} (ha : a ∈ smallRoots (σ s) S) (hb : b ∈ smallRoots (σ s) S)
    (ne : b ≠ 0) (eq : b * c = a) : c ∈ smallRoots (σ (s + 10)) S :=
  mem_smallRoots_of_mem_boundedFractions_pair ⟨a, mem_smallPolyValues_of_mem (by simp), b,
    mem_smallPolyValues_of_mem (by simp), ne, eq⟩ ha hb

theorem pow_mem_smallRoots {n : ℕ} (ha : a ∈ smallRoots (σ s) S) (hn : n ≤ σ s) :
    a ^ n ∈ smallRoots (σ (s + 10)) S :=
  mem_smallRoots_of_mem_boundedFractions_pair (mem_boundedFractions_of_mem_smallPolyValues <|
    pow_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp)) hn) ha ha

theorem mem_smallRoots_of_pow_mem_smallRoots {n : ℕ} (ha : a ^ n ∈ smallRoots (σ s) S) (pos : 0 < n)
    (hn : n ≤ σ s) : a ∈ smallRoots (σ (s + 12)) S := by
  have power : a ^ n ∈ boundedFractions (σ s) (insert (a ^ n) S) :=
    mem_boundedFractions_of_mem_smallPolyValues (mem_smallPolyValues_of_mem (mem_insert ..))
  have size_le : σ s + n ≤ σ (s + 2) := (GrowthScale.add_le le_rfl hn).trans (σ.mono (by omega))
  exact mem_smallRoots_insert_trans (mem_smallRoots_of_pow_mem_boundedFractions power pos size_le)
    (mem_smallRoots_of_le ha (by omega))

theorem sum_mem_smallRoots {ι : Type*} {I : Finset ι} {u : ι → R} (hI : I.card ≤ σ.dim s)
    (hu : ∀ i ∈ I, u i ∈ smallRoots (σ s) S) : ∑ i ∈ I, u i ∈ smallRoots (σ (s + 11)) S := by
  refine mem_smallRoots_of_le (mem_smallRoots_trans_of_add_two (I.finite_toSet.image u)
    ((ncard_image_le).trans (by simpa)) ?_ (image_subset_iff.2 hu)) (by omega)
  exact mem_smallRoots_of_mem_smallPolyValues <| sum_mem_smallPolyValues
    (σ.le_two_pow_of_le (σ.le_size_of_le_dim hI le_rfl))
    fun i hi ↦ mem_smallPolyValues_of_mem (.inr (mem_image_of_mem u hi))

theorem prod_mem_smallRoots {ι : Type*} {I : Finset ι} {u : ι → R} (hI : I.card ≤ σ.dim s)
    (hu : ∀ i ∈ I, u i ∈ smallRoots (σ s) S) : ∏ i ∈ I, u i ∈ smallRoots (σ (s + 11)) S := by
  refine mem_smallRoots_of_le (mem_smallRoots_trans_of_add_two (I.finite_toSet.image u)
    ((ncard_image_le).trans (by simpa)) ?_ (image_subset_iff.2 hu)) (by omega)
  exact mem_smallRoots_of_mem_smallPolyValues <| prod_mem_smallPolyValues
    (σ.le_size_of_le_dim hI le_rfl)
    fun i hi ↦ mem_smallPolyValues_of_mem (.inr (mem_image_of_mem u hi))

theorem det_mem_smallRoots [DecidableEq κ] {M : Matrix κ κ R} (card : Fintype.card κ ^ 2 ≤ σ.dim s)
    (hM : ∀ i j, M i j ∈ smallRoots (σ s) S) : M.det ∈ smallRoots (σ (s + 13)) S := by
  have over_entries :
      M.det ∈ smallPolyValues (σ (s + 2)) (S ∪ range fun p : κ × κ => M p.1 p.2) :=
    det_mem_smallPolyValues
      (GrowthScale.le_size_of_le_dim ((Nat.le_self_pow two_ne_zero _).trans card) le_rfl)
      fun i j => mem_smallPolyValues_of_mem (.inr ⟨(i, j), rfl⟩)
  exact mem_smallRoots_of_mem_smallPolyValues_union (finite_range _)
    ((ncard_range_le_card _).trans (σ.le_dim_of_level_le (by simpa [sq] using card) le_self_add))
    over_entries (range_subset_iff.2 fun p => mem_smallRoots_of_le (hM _ _) le_self_add)

end Domain

section Field

variable {K : Type u} [Field K] {S : Set K} {a b : K}

theorem inv_mem_smallRoots_three_mul (ha : a ∈ smallRoots g S) : a⁻¹ ∈ smallRoots (3 * g) S := by
  rcases eq_or_ne a 0 with rfl | ne
  · simpa using smallRoots_mono (by omega) Subset.rfl ha
  obtain ⟨P, small, hP, root⟩ := ha
  have := invertibleOfNonzero ne
  refine ⟨P.reverse, reverse_mem_smallPolyValues small, by simpa, ?_⟩
  simpa using (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id K) a P).2 root

theorem inv_mem_smallRoots (ha : a ∈ smallRoots (σ s) S) : a⁻¹ ∈ smallRoots (σ (s + 2)) S :=
  smallRoots_mono (σ.three_mul_le s) Subset.rfl (inv_mem_smallRoots_three_mul ha)

theorem div_mem_smallRoots (ha : a ∈ smallRoots (σ s) S) (hb : b ∈ smallRoots (σ s) S) :
    a / b ∈ smallRoots (σ (s + 10)) S :=
  mem_smallRoots_of_mem_boundedFractions_pair (boundedFractions_eq_div.ge
    ⟨a, mem_smallPolyValues_of_mem (by simp), b, mem_smallPolyValues_of_mem (by simp), rfl⟩) ha hb

theorem zpow_mem_smallRoots {n : ℤ} (ha : a ∈ smallRoots (σ s) S) (hn : n.natAbs ≤ σ s) :
    a ^ n ∈ smallRoots (σ (s + 11)) S := by
  have power : a ^ n.natAbs ∈ smallPolyValues (σ (s + 1)) {a, a} :=
    pow_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp)) hn
  refine mem_smallRoots_of_le
    (mem_smallRoots_of_mem_boundedFractions_pair (boundedFractions_eq_div.ge ?_) ha ha) (by omega)
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact ⟨_, power, 1, one_mem_smallPolyValues, by simp⟩
  · exact ⟨1, one_mem_smallPolyValues, _, power, by simp⟩

end Field

end Size
