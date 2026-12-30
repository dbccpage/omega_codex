import Gln.ForMathlib.Elimination.Ball

open MvPolynomial Set

namespace Size

variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {σ : GrowthScale} {s t g g' : ℕ}
    {S T : Set R}
  {a b : R} {P : MvPolynomial τ R}

theorem totalDegree_le_of_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) :
    P.totalDegree ≤ g := by
  refine IsSignedMonomialSum.totalDegree_le ?_ hP
  rintro _ (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
  · simp
  · exact (totalDegree_monomial_le _ _).trans (by simp)

theorem finite_smallPolysOver [Finite τ] (hS : S.Finite) : (smallPolysOver g S τ).Finite :=
  (ncard_smallPolyValues_le ((hS.image C).union (finite_range X))).1

theorem _root_.Set.ncard_range_le_card {α κ : Type*} [Fintype κ] (y : κ → α) :
    (range y).ncard ≤ Fintype.card κ :=
  (Finite.card_range_le y).trans_eq Nat.card_eq_fintype_card

theorem ncard_smallPolysOver_le_two_pow [Fintype τ] (hS : S.Finite)
    (card : S.ncard + Fintype.card τ ≤ σ.dim s) :
    (smallPolysOver (σ s) S τ).ncard ≤ 2 ^ σ (s + 3) := by
  refine ncard_smallPolyValues_le_two_pow ((hS.image C).union (finite_range X))
    (σ.le_dim_of_level_le ?_ s.le_succ)
  grw [ncard_union_le, ncard_image_le hS, ncard_range_le_card, card]

theorem coeff_mem_smallPolyValues (hP : P ∈ smallPolysOver g S τ) (m : τ →₀ ℕ) :
    P.coeff m ∈ smallPolyValues g S :=
  hP.coeff m

theorem smallPolysOver_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallPolysOver g S τ ⊆ smallPolysOver g' T τ :=
  smallPolyValues_mono hg (by gcongr)

theorem X_mem_smallPolysOver (i : τ) : X i ∈ smallPolysOver 1 S τ :=
  mem_smallPolyValues_self le_rfl (.inr (mem_range_self i))

theorem C_mem_smallPolysOver (ha : a ∈ smallPolyValues g S) : C a ∈ smallPolysOver g S τ :=
  map_mem_smallPolyValues C (fun _ hx => Or.inl (mem_image_of_mem _ hx)) ha

theorem monomial_mem_smallPolysOver_add (ha : a ∈ smallPolyValues g S) {m : τ →₀ ℕ}
    (hm : m.degree ≤ g') : monomial m a ∈ smallPolysOver (g + g') S τ :=
  (ha.monomial m).mem_smallPolyValues (Nat.pow_le_pow_right two_pos le_self_add)
    (by gcongr)

theorem mem_smallPolysOver_of_coeff [Fintype τ] (hτ : Fintype.card τ ≤ σ s)
    (deg : P.totalDegree ≤ σ s)
    (hP : ∀ m, P.coeff m ∈ smallPolyValues (σ s) S) : P ∈ smallPolysOver (σ (s + 2)) S τ := by
  rw [P.as_sum]
  refine sum_mem_smallPolyValues ((card_support_le_pow_of_totalDegree_le deg).trans
    (GrowthScale.pow_le_two_pow Nat.lt_two_pow_self hτ)) fun m hm => ?_
  exact smallPolysOver_mono (GrowthScale.add_le le_rfl le_rfl) Subset.rfl
    (monomial_mem_smallPolysOver_add (hP m) ((le_totalDegree hm).trans deg))

theorem mem_smallPolyValues_union_range {x : τ → R} :
    a ∈ smallPolyValues g (S ∪ range x) ↔ ∃ P ∈ smallPolysOver g S τ, eval x P = a := by
  have image : S ∪ range x = eval x '' (C '' S ∪ range X) := by
    simp [image_union, image_image, ← range_comp, Function.comp_def]
  rw [image, ← image_smallPolyValues]
  rfl

theorem mem_smallPolysOver_singleton {F : MvPolynomial τ R} : F ∈ smallPolysOver g {a} τ ↔
    ∃ P : MvPolynomial (Option τ) ℤ, PolySizeLE g P ∧ aeval (fun o => o.elim (C a) X) P = F := by
  have range_eq : C '' {a} ∪ range X = range fun o : Option τ => o.elim (C a) X := by
    simp [Option.range_eq, Function.comp_def]
  rw [smallPolysOver, range_eq, mem_smallPolyValues_range]
  congr!

theorem _root_.MvPolynomial.eval_aeval_optionElim (P : MvPolynomial (Option τ) ℤ) (a : R)
    (x : τ → R) :
    eval x (aeval (fun o => o.elim (C a) X) P) = aeval (fun o => o.elim a x) P := by
  rw [RingHom.map_aeval_int]
  congr 2 with (_ | i) <;> simp

theorem eval_mem_smallPolyValues (hP : P ∈ smallPolysOver g S τ) (x : τ → R) :
    eval x P ∈ smallPolyValues g (S ∪ range x) := mem_smallPolyValues_union_range.2 ⟨P, hP, rfl⟩

theorem bind₁_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (hg' : 0 < g')
    {u : τ → MvPolynomial ι R}
    (hu : ∀ l, u l ∈ smallPolysOver g' S ι) : bind₁ u P ∈ smallPolysOver (g * (g' + 1)) S ι := by
  refine smallPolyValues_smallPolyValues_subset (map_mem_smallPolyValues (bind₁ u) ?_ hP)
  rintro _ (⟨c, hc, rfl⟩ | ⟨l, rfl⟩)
  · exact mem_smallPolyValues_self hg' (.inl ⟨c, hc, by simp⟩)
  · simpa [smallPolysOver] using hu l

theorem pderiv_mem_smallPolysOver_add (hP : P ∈ smallPolysOver g S τ) (hg : g ≤ 2 ^ g') (i : τ) :
    pderiv i P ∈ smallPolysOver (g + g') S τ := by
  classical
  refine derivation_mem_smallPolyValues_add (g' := 0) (pderiv i) hP ?_ hg
  rintro _ (⟨c, -, rfl⟩ | ⟨j, rfl⟩) <;>
    simp [Pi.single_apply, apply_ite, one_mem_smallPolyValues, zero_mem_smallPolyValues]

theorem pderiv_mem_smallPolysOver (hP : P ∈ smallPolysOver (σ s) S τ) (i : τ) :
    pderiv i P ∈ smallPolysOver (σ (s + 1)) S τ :=
  smallPolysOver_mono (GrowthScale.add_le le_rfl le_rfl) Subset.rfl
    (pderiv_mem_smallPolysOver_add hP Nat.lt_two_pow_self.le i)

theorem rename_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (f : τ → ι) :
    rename f P ∈ smallPolysOver g S ι := by
  refine map_mem_smallPolyValues (rename f) ?_ hP
  rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
  · exact .inl ⟨a, ha, (rename_C f a).symm⟩
  · exact .inr ⟨f i, (rename_X f i).symm⟩

theorem image_map_smallPolysOver (φ : R →+* R') :
    map φ '' smallPolysOver g S τ = smallPolysOver g (φ '' S) τ := by
  simp [smallPolysOver, image_smallPolyValues, image_union, image_image, ← range_comp,
    Function.comp_def]

theorem mem_smallPolyValues_iff_uniqueAlgEquiv {P : Polynomial R} :
    P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' S)) ↔
      ∃ Q ∈ smallPolysOver g S Unit, uniqueAlgEquiv R Unit Q = P := by
  have image : insert Polynomial.X (Polynomial.C '' S) =
      (uniqueAlgEquiv R Unit : MvPolynomial Unit R →+* Polynomial R) '' (C '' S ∪ range X) := by
    simp [image_image, range_unique, image_insert_eq]
  rw [image, ← image_smallPolyValues]
  rfl

theorem natDegree_le_of_mem_smallPolyValues {P : Polynomial R}
    (hP : P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' S))) : P.natDegree ≤ g := by
  obtain ⟨Q, hQ, rfl⟩ := mem_smallPolyValues_iff_uniqueAlgEquiv.1 hP
  exact (aeval_natDegree_le Q (totalDegree_le_of_mem_smallPolysOver hQ) _
    fun _ => Polynomial.natDegree_X_le).trans_eq (mul_one g)

theorem polynomial_coeff_mem_smallPolyValues {P : Polynomial R}
    (hP : P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' S))) (i : ℕ) :
    P.coeff i ∈ smallPolyValues g S := by
  obtain ⟨Q, hQ, rfl⟩ := mem_smallPolyValues_iff_uniqueAlgEquiv.1 hP
  rw [coeff_uniqueAlgEquiv]
  exact coeff_mem_smallPolyValues hQ _

theorem polynomial_C_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    Polynomial.C a ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' S)) :=
  map_mem_smallPolyValues Polynomial.C (fun _ hx => Or.inr (mem_image_of_mem _ hx)) ha

theorem polynomial_mem_smallPolyValues_of_coeff {P : Polynomial R} {n : ℕ} (deg : P.natDegree ≤ n)
    (hP : ∀ i, P.coeff i ∈ smallPolyValues g S) :
    P ∈ smallPolyValues (g + 2 * n) (insert Polynomial.X (Polynomial.C '' S)) := by
  rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le deg), show g + 2 * n = n + (g + n) by ring]
  refine sum_mem_smallPolyValues_add (by simpa using Nat.lt_two_pow_self) fun i hi => ?_
  have power : .X ^ i ∈ smallPolyValues n (insert Polynomial.X (Polynomial.C '' S)) :=
    (IsSignedMonomialSum.pow_of_mem (mem_insert ..) i).mem_smallPolyValues Nat.one_le_two_pow
      (Finset.mem_range_succ_iff.1 hi)
  exact mul_mem_smallPolyValues_add (polynomial_C_mem_smallPolyValues (hP i)) power

theorem reverse_mem_smallPolyValues {P : Polynomial R}
    (hP : P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' S))) :
    P.reverse ∈ smallPolyValues (3 * g) (insert Polynomial.X (Polynomial.C '' S)) :=
  smallPolyValues_mono (by omega) subset_rfl <| polynomial_mem_smallPolyValues_of_coeff
    (P.reverse_natDegree_le.trans (natDegree_le_of_mem_smallPolyValues hP))
    fun i => P.coeff_reverse i ▸ polynomial_coeff_mem_smallPolyValues hP _

theorem image_polynomialMap_smallPolyValues (φ : R →+* R') :
    Polynomial.map φ '' smallPolyValues g (insert Polynomial.X (Polynomial.C '' S)) =
      smallPolyValues g (insert Polynomial.X (Polynomial.C '' (φ '' S))) := by
  simpa [image_insert_eq,
    image_image] using image_smallPolyValues (g := g) (Polynomial.mapRingHom φ)
    (S := insert Polynomial.X (Polynomial.C '' S))

theorem PolySizeLE.mono {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) (hg : g ≤ g') :
    PolySizeLE g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem PolySizeLE.pderiv {P : MvPolynomial ι ℤ} (hP : PolySizeLE (σ s) P) (j : ι) :
    PolySizeLE (σ (s + 1)) (pderiv j P) := by
  simpa [smallPolysOver, mem_smallPolyValues_range_X] using pderiv_mem_smallPolysOver (S := ∅)
    (P := P) (by simpa [smallPolysOver, mem_smallPolyValues_range_X]) j

theorem polySizeLE_rename {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) (f : ι → τ) :
    PolySizeLE g (rename f P) := by
  rw [← mem_smallPolyValues_range_X] at hP ⊢
  exact map_mem_smallPolyValues (rename f) (mapsTo_range_iff.2 fun i ↦
    ⟨f i, (rename_X f i).symm⟩) hP

end Size
