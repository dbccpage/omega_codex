import Gln.ForMathlib.Elimination.Root.PrimitiveElement
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Valuation.Place.SpecializationExtension

open MvPolynomial Set

namespace Size

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s g : ℕ}
variable {S : Set k} {W Y : Set K} {a : K}

theorem isSmallFamily_smallRoots {ι : Type*} {τ : ι → K} (hσ : σ.Absorbs id)
    (hτ : AlgebraicIndependent k τ)
    (eq : W = algebraMap k K '' S ∪ range τ) (finite : W.Finite) (card : W.ncard ≤ σ.dim s) :
    IsSmallFamily σ (s + 7) S (smallRoots (σ s) W) := by
  obtain ⟨finite, count⟩ := ncard_smallRoots_le finite card
  subst eq
  exact .of_algebraicIndepOn_of_subset hτ.to_subtype_range (by small) finite
    (hσ.le_dim_succ_of_le_size (hσ.le_of_le_two_pow count)) (by small)

theorem IsSmallFamily.exists_relation_of_not_algebraicIndependent (h : IsSmallFamily σ s S W)
    {ι : Type*} [Finite ι] {l : ι → K} (linear : ∀ i, l i ∈ Submodule.span k W)
    (dependent : ¬ AlgebraicIndependent k l) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ P.totalDegree ≤ σ (s + 23) ∧ aeval l P = 0 := by
  have small (i) : l i ∈ smallPolyValues (σ (s + 2)) (algebraMap k K '' univ ∪ W) := by
    have card := h.ncard_le
    lift W to Finset K using h.finite
    obtain ⟨c, -, eq⟩ := Submodule.mem_span_finset.1 (linear i)
    simp only [← eq, Algebra.smul_def, ncard_coe_finset] at card ⊢
    small
  have family : IsSmallFamily σ (s + 2) univ W := h.mono le_self_add (subset_univ S) subset_rfl
  exact (family.hasSmallRelation_of_not_algebraicIndependent small dependent).exists_totalDegree_le
    (image_subset_range ..)

theorem leadingCoeff_mul_mem_smallPolyValues {P : Polynomial K} (root : P.IsRoot a)
    (small : P ∈ smallPolyValues g (insert .X (Polynomial.C '' Y))) :
    P.leadingCoeff * a ∈ smallPolyValues (g + 2 * g) (insert a⁻¹ Y) := by
  obtain rfl | ne := eq_or_ne a 0
  · simpa using zero_mem_smallPolyValues
  let Q := P.reverse.divX
  have hQ : Q ∈ smallPolyValues (g + 2 * g) (insert .X (Polynomial.C '' Y)) :=
    polynomial_mem_smallPolyValues_of_coeff
    (Polynomial.natDegree_divX_le.trans
      (P.reverse_natDegree_le.trans (natDegree_le_of_mem_smallPolyValues small)))
    fun i ↦ by
      simpa only [Q, Polynomial.coeff_divX, P.coeff_reverse] using
        polynomial_coeff_mem_smallPolyValues small _
  have := invertibleOfNonzero ne
  have reversed : a⁻¹ * Q.eval a⁻¹ + P.leadingCoeff = 0 := by
    have zero := (Polynomial.eval₂_reverse_eq_zero_iff (.id K) a P).2 root
    rw [← P.reverse.X_mul_divX_add] at zero
    simpa using zero
  rw [show P.leadingCoeff * a = -Q.eval a⁻¹ by grind]
  exact neg_mem_smallPolyValues
    (map_mem_smallPolyValues (Polynomial.evalRingHom a⁻¹) (by simp +contextual [MapsTo]) hQ)

section LinearForms

variable {ι κ F : Type*} [Fintype ι] [Field F] [Algebra k F] {w : ι → K} {x : κ → K} {ξ : κ → F}

theorem _root_.MvPolynomial.aeval_eq_zero_of_linear_of_totalDegree_le {z : ι → F} {d : ℕ}
    (forms : ∀ j, ∃ v : ι → k, ∑ i, v i • w i = x j ∧ ∑ i, v i • z i = ξ j)
    (hz : ∀ P : MvPolynomial ι k, P.totalDegree ≤ d → aeval w P = 0 → aeval z P = 0)
    {Q : MvPolynomial κ k} (degree : Q.totalDegree ≤ d) (root : aeval x Q = 0) : aeval ξ Q = 0 := by
  choose c at_w at_z using forms
  have linear (j) : (∑ i, c j i • X i : MvPolynomial ι k).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_smul_le _ _).trans (totalDegree_X i).le
  simpa [comp_aeval_apply, at_w, at_z, root, -aeval_eq_bind₁] using
    hz _ ((totalDegree_aeval_le_mul linear Q).trans (by simpa))

theorem _root_.SpecializesOver.exists_specializesOver_of_isIntegral [IsAlgClosed F]
    (h : SpecializesOver k x ξ) (hY : Y ⊆ range x)
    (integral : ∀ i, IsIntegral (Algebra.adjoin k Y) (w i)) : ∃ z, SpecializesOver k w z ∧
      ∀ j (v : ι → k), ∑ i, v i • w i = x j → ∑ i, v i • z i = ξ j := by
  obtain ⟨π, hπ⟩ := h.exists_placeOver
  have finite (i) : w i ∈ π.ring := isIntegral_adjoin_iff_forall_valuationSubring.1 (integral i) _
    π.algebraMap_mem (hY.trans (range_subset_iff.2 fun j ↦ (hπ j).1))
  refine ⟨_, π.specializesOver finite, fun j v eq ↦ ?_⟩
  rw [← (hπ j).2, ← eq]
  exact (π.isAlgHomOn.map_sum_smul v fun i _ ↦ finite i).symm

end LinearForms

variable [Infinite k]

theorem _root_.specializesOver_of_relations {ι F : Type*} [Fintype ι] [Field F] [IsAlgClosed F]
    [Algebra k F] {w : ι → K} {p : ι → F} {d : ℕ}
    (related : ∀ n (θ : K) (y : Fin n → K),
      (∀ o : Option _, o.elim θ y ∈ Submodule.span k (range w)) → AlgebraicIndependent k y →
      (∀ a ∈ Algebra.adjoin k (range w), IsIntegral (Algebra.adjoin k (range y)) a) →
      ∃ P : MvPolynomial _ k, P ≠ 0 ∧ P.totalDegree ≤ d ∧ aeval (Option.elim · θ y) P = 0)
    (hp : ∀ P : MvPolynomial ι k, P.totalDegree ≤ d → aeval w P = 0 → aeval p P = 0) :
    SpecializesOver k w p := by
  classical
  obtain ⟨n, c, -, free, integral⟩ := exists_linear_noetherNormalization w (univ : Set k)
  set y := (∑ i, c · i • w i)
  have mem (u : ι → k) : ∑ i, u i • w i ∈ Submodule.span k (range w) :=
    (Submodule.mem_span_range_iff_exists_fun k).2 ⟨u, rfl⟩
  choose Q monic relation using fun u ↦ exists_monic_forall_aeval_eq_zero_iff_dvd free
    (integral _ (Algebra.span_le_adjoin k _ (mem u)))
  have low (u) : (Q u).totalDegree ≤ d := by
    obtain ⟨P, ne, degree, root⟩ := related n _ y (Option.rec (mem u) (mem <| c ·)) free integral
    exact (totalDegree_le_of_dvd_of_isDomain ((relation u P).1 root) ne).trans degree
  let η := (∑ i, c · i • p i)
  let Z := {z : ι → F | (∑ i, c · i • z i) = η ∧
    ∀ P : MvPolynomial ι k, P.totalDegree ≤ d → aeval w P = 0 → aeval z P = 0}
  have holds (u) {z} (hz : z ∈ Z) : aeval (Option.elim · (∑ i, u i • z i) η) (Q u) = 0 :=
    aeval_eq_zero_of_linear_of_totalDegree_le
      (Option.rec ⟨u, rfl, rfl⟩ fun j ↦ ⟨c j, rfl, congrFun hz.1 j⟩) hz.2 (low u)
      ((relation u _).2 dvd_rfl)
  have finite : Z.Finite := by
    refine (Finite.pi' fun i ↦ Polynomial.finite_setOfPred_isRoot
      ((monic (Pi.single i 1)).map (aeval η).toRingHom).ne_zero).subset fun z hz i ↦ ?_
    simpa [aeval_optionElim, Pi.single_apply] using holds (Pi.single i 1) hz
  obtain ⟨u, separates⟩ := finite.exists_injOn_sum_smul k
  have projection : SpecializesOver k (Option.elim · (∑ i, u i • w i) y)
      (Option.elim · (∑ i, u i • p i) η) := fun P root ↦ by
    obtain ⟨V, rfl⟩ := (relation u P).1 root
    rw [map_mul, holds u ⟨rfl, hp⟩, zero_mul]
  obtain ⟨z, special, above⟩ := projection.exists_specializesOver_of_isIntegral
    (range_comp_subset_range some _) fun i ↦ integral _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  have z_mem : z ∈ Z := ⟨funext fun j ↦ above (some j) (c j) rfl, fun P _ ↦ special P⟩
  rwa [separates z_mem ⟨rfl, hp⟩ (above none u rfl)] at special

theorem IsSmallFamily.specializesOver_of_totalDegree_le (h : IsSmallFamily σ s S W) {ι F : Type*}
    [Fintype ι] [Field F] [Algebra k F] {w : ι → K} (hw : range w ⊆ Submodule.span k W) {p : ι → F}
    (hp : ∀ P : MvPolynomial ι k, P.totalDegree ≤ σ (s + 70) → aeval w P = 0 → aeval p P = 0) :
    SpecializesOver k w p := by
  let φ := IsScalarTower.toAlgHom k F (AlgebraicClosure F)
  suffices SpecializesOver k w (φ ∘ p) from this.trans (.of_injective p φ φ.injective)
  refine specializesOver_of_relations (d := σ (s + 23)) (fun n θ y linear _ integral ↦ ?_)
    fun P degree root ↦ SpecializesOver.algHom_comp p φ P (hp P (degree.trans (by small)) root)
  have dependent : ¬ AlgebraicIndependent k (Option.elim · θ y) := fun free ↦
    (AlgebraicIndependent.option_iff.1 free).2
      (integral θ (Algebra.span_le_adjoin k _ (linear none))).isAlgebraic
  exact h.exists_relation_of_not_algebraicIndependent (Submodule.span_le.2 hw <| linear ·) dependent

omit [Infinite k]

variable [CharZero k] {S₀ : Set k} (h : IsSmallFamily σ s S₀ W)
include h

theorem IsSmallFamily.specializesOver (hσ : σ.Absorbs id)
    (factors : factorCoeffs (σ (s + 102)) S₀ ⊆ smallPolyValues (σ (s + 106)) S) {ι F : Type*}
    [Fintype ι]
    (card : Fintype.card ι ≤ σ.dim (s + 70)) [Field F] [Algebra k F] {w : ι → K} (hw : range w ⊆ W)
    {p : ι → F} (hp : ∀ P ∈ smallPolysOver (σ (s + 110)) S ι, aeval w P = 0 → aeval p P = 0) :
    SpecializesOver k w p := by
  have rel : HasSmallLinearRelations (σ (s + 72)) (smallPolyValues (σ (s + 108)) S)
      (smallPolyValues (σ (s + 72)) W) := (h.hasSmallLinearRelations hσ le_self_add).mono
    (fun _ mem ↦ mem_smallPolyValues_trans (by small) factors) subset_rfl
  refine h.specializesOver_of_totalDegree_le (hw.trans Submodule.subset_span) fun R deg root ↦ ?_
  have spanned : R ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (s + 110)) S ι | Q.support ⊆ R.support ∧ aeval w Q = 0} :=
    rel.mem_span_smallPolysOver (L := (aeval w).toLinearMap) (by omega) card deg
      (fun _ ↦ aeval_monomial_mem_smallPolyValues hw (by small)) root
  refine LinearMap.eqOn_span (f := (aeval p).toLinearMap) (g := 0) ?_ spanned
  exact fun Q ⟨small, _, zero⟩ ↦ hp Q small zero

theorem IsSmallFamily.exists_noetherNormalization (hY : Y ⊆ W) :
    ∃ n ≤ σ.dim s, ∃ y : Fin n → K, (∀ j, y j ∈ smallPolyValues (σ (s + 25)) Y) ∧
      AlgebraicIndependent k y ∧ ∀ a ∈ Y, IsIntegral (Algebra.adjoin k (range y)) a := by
  obtain ⟨m, w, rfl⟩ := (h.finite.subset hY).fin_embedding
  have card : m ≤ σ.dim s := by simpa using h.card_le w.injective hY
  obtain ⟨n, c, natural, independent, integral⟩ := exists_linear_noetherNormalization w
    (Nat.cast '' Iic (σ (s + 23)) : Set k) fun _ y linear dependent ↦
      have ⟨P, ne, degree, root⟩ :=
        h.exists_relation_of_not_algebraicIndependent (Submodule.span_mono hY <| linear ·) dependent
      ⟨P, ne, Nat.lt_encard_image_cast_Iic degree, root⟩
  choose c' (le : ∀ j l, c' j l ≤ σ (s + 23)) eq using natural
  have small (j) : ∑ l, c j l • w l ∈ smallPolyValues (σ (s + 25)) (range w) := by
    simp only [← eq, Algebra.smul_def, map_natCast]
    small
  have free : LinearIndependent k c :=
    independent.linearIndependent.of_comp (Fintype.linearCombination k w)
  have few : n ≤ m := by simpa using free.fintype_card_le_finrank
  exact ⟨n, few.trans card, _, small, independent, fun a ha ↦ integral a (Algebra.subset_adjoin ha)⟩

variable (factors : factorCoeffs (σ (s + 51)) S₀ ⊆ smallPolyValues (σ (s + 80)) S)
include factors

theorem IsSmallFamily.exists_isRoot_of_isIntegral (hY : insert a Y ⊆ W)
    (ha : IsIntegral (Algebra.adjoin k Y) a) : ∃ d ∈ smallPolyValues (σ (s + 80)) S, d ≠ 0 ∧
      ∃ P ∈ smallPolyValues (σ (s + 84)) (insert .X (Polynomial.C '' (algebraMap k K '' S ∪ Y))),
        P.IsRoot a ∧ P.leadingCoeff = algebraMap k K d := by
  obtain ⟨a_mem, subset⟩ := insert_subset_iff.1 hY
  obtain ⟨n, few, y, y_small, independent, integral⟩ := h.exists_noetherNormalization subset
  replace ha := ha.of_adjoin_of_forall_isIntegral integral
  obtain ⟨Q, monic, ker⟩ := exists_monic_forall_aeval_eq_zero_iff_dvd independent ha
  have members : ∀ o : Option (Fin n),
      o.elim a y ∈ smallPolyValues (σ (s + 25)) (algebraMap k K '' S₀ ∪ W)
    | none => mem_smallPolyValues_of_mem (.inr a_mem)
    | some j => smallPolyValues_mono le_rfl (subset.trans subset_union_right) (y_small j)
  have related : HasSmallRelation (σ (s + 46)) (algebraMap k K '' S₀) (Option.elim · a y) :=
    (h.mono le_self_add subset_rfl subset_rfl).hasSmallRelation_of_not_algebraicIndependent members
      fun free ↦ (AlgebraicIndependent.option_iff.1 free).2 ha.isAlgebraic
  obtain ⟨R, R_small, ne, root⟩ := hasSmallRelation_iff_exists_aeval_eq_zero.1 related
  obtain ⟨d, d_ne, degree, multiple⟩ :=
    exists_smul_coeff_mem_factorCoeffs (by small) R_small ne ((ker R).1 root)
  have coeff_mem (α) : (d • Q).coeff α ∈ smallPolyValues (σ (s + 80)) S := factors (multiple α)
  have small : d • Q ∈ smallPolysOver (σ (s + 82)) S _ :=
    mem_smallPolysOver_of_coeff (by small) (by small) coeff_mem
  set e := optionEquivLeft k (Fin n)
  have d_small : d ∈ smallPolyValues (σ (s + 80)) S := by
    simpa [← optionEquivLeft_coeff_coeff, e, monic.leadingCoeff, -natDegree_optionEquivLeft,
      -Finsupp.optionElim_zero] using coeff_mem (.optionElim (e Q).natDegree 0)
  let ψ := (Polynomial.mapAlgHom (aeval y)).comp e.toAlgHom
  let T : Set (Polynomial K) := insert .X (.C '' (algebraMap k K '' S ∪ Y))
  have images : MapsTo ψ (C '' S ∪ range X) (smallPolyValues (σ (s + 82)) T) := by
    rintro _ (⟨c, hc, rfl⟩ | ⟨_ | j, rfl⟩)
    · exact mem_smallPolyValues_of_mem (by simp [ψ, e, T, hc])
    · exact mem_smallPolyValues_of_mem (by simp [ψ, e, T])
    · simpa [ψ, e] using polynomial_C_mem_smallPolyValues (a := y j) (by small)
  have image : ψ (d • Q) ∈ smallPolyValues (σ (s + 84)) T :=
    mem_smallPolyValues_trans (map_mem_smallPolyValues ψ images small) subset_rfl
  have zero : (ψ (d • Q)).IsRoot a := (aeval_optionElim ..).symm.trans (by simp [(ker Q).2])
  have leading : (ψ (d • Q)).leadingCoeff = algebraMap k K d := by
    rw [map_smul, ← algebraMap_smul K, Polynomial.smul_eq_C_mul]
    exact (monic.map _).leadingCoeff_C_mul _
  exact ⟨d, d_small, d_ne, ψ (d • Q), image, zero, leading⟩

theorem IsSmallFamily.exists_mul_mem_of_isIntegral (hY : insert a Y ⊆ W) (inverse : a⁻¹ ∈ Y)
    (ha : IsIntegral (Algebra.adjoin k Y) a) : ∃ d ∈ smallPolyValues (σ (s + 160)) S, d ≠ 0 ∧
      algebraMap k K d * a ∈ smallPolyValues (σ (s + 160)) (algebraMap k K '' S ∪ Y) := by
  obtain ⟨d, hd, ne, P, small, root, leading⟩ := h.exists_isRoot_of_isIntegral factors hY ha
  refine ⟨d, by small, ne, ?_⟩
  rw [← leading]
  exact smallPolyValues_mono
    (by small) (by simp [inverse]) (leadingCoeff_mul_mem_smallPolyValues root small)

end Size
