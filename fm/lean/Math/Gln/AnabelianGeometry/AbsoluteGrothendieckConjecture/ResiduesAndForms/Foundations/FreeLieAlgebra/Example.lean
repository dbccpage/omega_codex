import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.FreeLieAlgebra.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Lie

variable {K : Type*} [Field K] {m g : ℕ}

theorem wordCoeff_add (x y : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) :
    coeff (x + y) v = coeff x v + coeff y v := by
  simp [coeff]

theorem wordCoeff_smul (r : K) (x : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) :
    coeff (r • x) v = r * coeff x v := by
  simp [coeff]

theorem wordCoeff_zero (v : List (Gen m g)) : coeff (0 : FreeAlgebraOnGenerators K m g) v = 0 := by
  simp [coeff]

theorem wordCoeff_neg (x : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) : coeff (-x) v = -coeff x v := by
  have h := wordCoeff_smul (-1 : K) x v
  simpa using h

theorem wordCoeff_sub (x y : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) :
    coeff (x - y) v = coeff x v - coeff y v := by
  rw [sub_eq_add_neg, wordCoeff_add, wordCoeff_neg, sub_eq_add_neg]

theorem wordCoeff_mul (x y : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) :
    coeff (x * y) v = ∑ i ∈ Finset.range (v.length + 1),
      coeff x (v.take i) * coeff y (v.drop i) := by
  classical
  unfold coeff
  rw [map_mul, MonoidAlgebra.coeff_mul_antidiag _ _ _
    ((Finset.range (v.length + 1)).image
      (fun i => (FreeMonoid.ofList (v.take i), FreeMonoid.ofList (v.drop i))))]
  · rw [Finset.sum_image]
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 := congrArg (fun p => (FreeMonoid.toList p.1).length) h
    simp only [FreeMonoid.toList_ofList, List.length_take] at h1
    omega
  · intro p
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩
      rw [← FreeMonoid.ofList_append, List.take_append_drop]
    · intro h
      have h2 : FreeMonoid.toList p.1 ++ FreeMonoid.toList p.2 = v := by
        rw [← FreeMonoid.toList_mul, h, FreeMonoid.toList_ofList]
      refine ⟨(FreeMonoid.toList p.1).length, by rw [← h2]; simp, ?_⟩
      ext1
      · simp only
        rw [← h2, List.take_left, FreeMonoid.ofList_toList]
      · simp only
        rw [← h2, List.drop_left, FreeMonoid.ofList_toList]

theorem wordCoeff_letter (a : Gen m g) (v : List (Gen m g)) :
    coeff (freeAlgebraLetter K a) v = if v = [a] then 1 else 0 := by
  classical
  have hE : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι K a) =
      MonoidAlgebra.of K (FreeMonoid (Gen m g)) (FreeMonoid.of a) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  unfold coeff freeAlgebraLetter
  rw [hE, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : v = [a]
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    have := congrArg FreeMonoid.toList h'
    simpa [eq_comm] using this

def hasNoWordsBelowLength (k : ℕ) (x : FreeAlgebraOnGenerators K m g) : Prop :=
  ∀ v : List (Gen m g), v.length < k → coeff x v = 0

theorem hasNoWordsBelowLength_zero (k : ℕ) : hasNoWordsBelowLength k (0 : FreeAlgebraOnGenerators K m g) := fun v _ => wordCoeff_zero v

theorem hasNoWordsBelowLength_add {k : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : hasNoWordsBelowLength k x) (hy : hasNoWordsBelowLength k y) :
    hasNoWordsBelowLength k (x + y) := fun v hv => by rw [wordCoeff_add, hx v hv, hy v hv, add_zero]

theorem hasNoWordsBelowLength_neg {k : ℕ} {x : FreeAlgebraOnGenerators K m g} (hx : hasNoWordsBelowLength k x) : hasNoWordsBelowLength k (-x) :=
  fun v hv => by rw [wordCoeff_neg, hx v hv, neg_zero]

theorem hasNoWordsBelowLength_sub {k : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : hasNoWordsBelowLength k x) (hy : hasNoWordsBelowLength k y) :
    hasNoWordsBelowLength k (x - y) := fun v hv => by rw [wordCoeff_sub, hx v hv, hy v hv, sub_zero]

theorem hasNoWordsBelowLength_mono {k l : ℕ} {x : FreeAlgebraOnGenerators K m g} (h : hasNoWordsBelowLength k x) (hl : l ≤ k) : hasNoWordsBelowLength l x :=
  fun v hv => h v (by omega)

theorem hasNoWordsBelowLength_mul {i j : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : hasNoWordsBelowLength i x) (hy : hasNoWordsBelowLength j y) :
    hasNoWordsBelowLength (i + j) (x * y) := fun v hv => by
  rw [wordCoeff_mul]
  refine Finset.sum_eq_zero fun n hn => ?_
  simp only [Finset.mem_range] at hn
  by_cases h : n < i
  · rw [hx _ (by simp; omega), zero_mul]
  · rw [hy _ (by simp; omega), mul_zero]

theorem hasNoWordsBelowLength_bracket {i j : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : hasNoWordsBelowLength i x) (hy : hasNoWordsBelowLength j y) :
    hasNoWordsBelowLength (i + j) (br x y) := by
  unfold br
  exact hasNoWordsBelowLength_sub (hasNoWordsBelowLength_mul hx hy) (by rw [add_comm]; exact hasNoWordsBelowLength_mul hy hx)

theorem hasNoWordsBelowLength_one_letter (a : Gen m g) : hasNoWordsBelowLength 1 (freeAlgebraLetter K a) := fun v hv => by
  rw [wordCoeff_letter, if_neg]; intro h; subst h; simp at hv

theorem hasWt_zero (e : ℕ) : HasWt (0 : FreeAlgebraOnGenerators K m g) e := fun v hv => by
  rw [wordCoeff_zero] at hv; exact absurd rfl hv

theorem hasWt_add {e : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : HasWt x e) (hy : HasWt y e) :
    HasWt (x + y) e := fun v hv => by
  rw [wordCoeff_add] at hv
  by_cases h : coeff x v = 0
  · rw [h, zero_add] at hv; exact hy v hv
  · exact hx v h

theorem hasWt_neg {e : ℕ} {x : FreeAlgebraOnGenerators K m g} (hx : HasWt x e) : HasWt (-x) e := fun v hv => by
  rw [wordCoeff_neg, neg_ne_zero] at hv; exact hx v hv

theorem hasWt_sub {e : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : HasWt x e) (hy : HasWt y e) :
    HasWt (x - y) e := by
  rw [sub_eq_add_neg]; exact hasWt_add hx (hasWt_neg hy)

theorem hasWt_mul {e f : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : HasWt x e) (hy : HasWt y f) :
    HasWt (x * y) (e + f) := fun v hv => by
  rw [wordCoeff_mul] at hv
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have e1 := hx _ (left_ne_zero_of_mul hi)
  have e2 := hy _ (right_ne_zero_of_mul hi)
  unfold wordWt at e1 e2 ⊢
  rw [← List.take_append_drop i v, List.map_append, List.sum_append, e1, e2]

theorem hasWt_bracket {e f : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : HasWt x e) (hy : HasWt y f) :
    HasWt (br x y) (e + f) := by
  unfold br
  exact hasWt_sub (hasWt_mul hx hy) (by rw [add_comm]; exact hasWt_mul hy hx)

theorem hasWt_letter (a : Gen m g) : HasWt (freeAlgebraLetter K a) a.wt := fun v hv => by
  rw [wordCoeff_letter] at hv
  split_ifs at hv with h
  · subst h; simp [wordWt]
  · exact absurd rfl hv

theorem isLie_zero (a : Gen m g) : IsLie (0 : FreeAlgebraOnGenerators K m g) := by
  have h : (0 : FreeAlgebraOnGenerators K m g) = (0 : K) • freeAlgebraLetter K a := by simp
  rw [h]; exact IsLie.smul _ (IsLie.letter a)

noncomputable def derivationMatrixHom (f : Gen m g → FreeAlgebraOnGenerators K m g) :
    FreeAlgebraOnGenerators K m g →ₐ[K] Matrix (Fin 2) (Fin 2) (FreeAlgebraOnGenerators K m g) :=
  FreeAlgebra.lift K (fun a => !![freeAlgebraLetter K a, f a; 0, freeAlgebraLetter K a])

theorem derivationMatrixHom_diag (f : Gen m g → FreeAlgebraOnGenerators K m g) (x : FreeAlgebraOnGenerators K m g) :
    derivationMatrixHom f x 0 0 = x ∧ derivationMatrixHom f x 1 1 = x ∧ derivationMatrixHom f x 1 0 = 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [derivationMatrixHom, Matrix.algebraMap_matrix_apply]
  | grade1 a => simp [derivationMatrixHom]
  | mul a b ha hb =>
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1,
      hb.2.2]
  | add a b ha hb => simp [map_add, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

noncomputable def letterExtendedDerivation (f : Gen m g → FreeAlgebraOnGenerators K m g) : FreeAlgebraOnGenerators K m g →ₗ[K] FreeAlgebraOnGenerators K m g where
  toFun x := derivationMatrixHom f x 0 1
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

theorem letterExtendedDerivation_mul (f : Gen m g → FreeAlgebraOnGenerators K m g) (x y : FreeAlgebraOnGenerators K m g) :
    letterExtendedDerivation f (x * y) = letterExtendedDerivation f x * y + x * letterExtendedDerivation f y := by
  have hx := derivationMatrixHom_diag f x
  have hy := derivationMatrixHom_diag f y
  simp only [letterExtendedDerivation, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Matrix.mul_apply,
    Fin.sum_univ_two, hx.1, hy.2.1]
  exact add_comm _ _

theorem letterExtendedDerivation_letter (f : Gen m g → FreeAlgebraOnGenerators K m g) (a : Gen m g) : letterExtendedDerivation f (freeAlgebraLetter K a) = f a := by
  simp [letterExtendedDerivation, derivationMatrixHom]

theorem letterExtendedDerivation_bracket (f : Gen m g → FreeAlgebraOnGenerators K m g) (x y : FreeAlgebraOnGenerators K m g) :
    letterExtendedDerivation f (br x y) = br (letterExtendedDerivation f x) y + br x (letterExtendedDerivation f y) := by
  unfold br
  rw [map_sub, letterExtendedDerivation_mul, letterExtendedDerivation_mul]
  abel

noncomputable def tripleBracketWord : FreeAlgebraOnGenerators ℚ 1 2 :=
  br (br (br (freeAlgebraLetter ℚ (.w 0)) (freeAlgebraLetter ℚ (.u 0))) (freeAlgebraLetter ℚ (.u 0))) (freeAlgebraLetter ℚ (.u 0))

noncomputable def exampleDerivationOnLetters (a : Gen 1 2) : FreeAlgebraOnGenerators ℚ 1 2 := if a = .w 0 then tripleBracketWord else 0

noncomputable def exampleDerivation : FreeAlgebraOnGenerators ℚ 1 2 →ₗ[ℚ] FreeAlgebraOnGenerators ℚ 1 2 := letterExtendedDerivation exampleDerivationOnLetters

noncomputable def exampleBetaBrackets : Fin 2 → FreeAlgebraOnGenerators ℚ 1 2 :=
  ![0, br (br (br (freeAlgebraLetter ℚ (.u 0)) (freeAlgebraLetter ℚ (.u 1))) (freeAlgebraLetter ℚ (.u 1))) (freeAlgebraLetter ℚ (.u 1))]

noncomputable def exampleGammaLetter : Fin 1 → FreeAlgebraOnGenerators ℚ 1 2 := fun _ => freeAlgebraLetter ℚ (.u 0)

noncomputable def exampleRho : FreeAlgebraOnGenerators ℚ 1 2 := br (br (freeAlgebraLetter ℚ (.w 0)) (freeAlgebraLetter ℚ (.u 0))) (freeAlgebraLetter ℚ (.u 0))

theorem hasNoWordsBelowLength_tripleBracketWord : hasNoWordsBelowLength 4 tripleBracketWord :=
  hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_one_letter _) (hasNoWordsBelowLength_one_letter _)) (hasNoWordsBelowLength_one_letter _))
    (hasNoWordsBelowLength_one_letter _)

theorem hasNoWordsBelowLength_exampleDerivationOnLetters (a : Gen 1 2) : hasNoWordsBelowLength 4 (exampleDerivationOnLetters a) := by
  unfold exampleDerivationOnLetters; split_ifs
  · exact hasNoWordsBelowLength_tripleBracketWord
  · exact hasNoWordsBelowLength_zero 4

theorem exampleDerivation_letter (a : Gen 1 2) : exampleDerivation (freeAlgebraLetter ℚ a) = exampleDerivationOnLetters a := letterExtendedDerivation_letter exampleDerivationOnLetters a

theorem hasNoWordsBelowLength_exampleDerivation_letter (a : Gen 1 2) : hasNoWordsBelowLength 4 (exampleDerivation (freeAlgebraLetter ℚ a)) := by
  rw [exampleDerivation_letter]; exact hasNoWordsBelowLength_exampleDerivationOnLetters a

theorem hasNoWordsBelowLength_exampleDerivation_bracket (a b : Gen 1 2) : hasNoWordsBelowLength 5 (exampleDerivation (br (freeAlgebraLetter ℚ a) (freeAlgebraLetter ℚ b))) := by
  unfold exampleDerivation; rw [letterExtendedDerivation_bracket]
  exact hasNoWordsBelowLength_add (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_exampleDerivation_letter a) (hasNoWordsBelowLength_one_letter b))
    (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_one_letter a) (hasNoWordsBelowLength_exampleDerivation_letter b))

theorem example_last_letter_eq : lastCusp exampleGammaLetter exampleRho =
    -freeAlgebraLetter ℚ (.xi 0) - (br (freeAlgebraLetter ℚ (.w 0)) (freeAlgebraLetter ℚ (.u 0)) + br (freeAlgebraLetter ℚ (.w 1)) (freeAlgebraLetter ℚ (.u 1))
      + br (freeAlgebraLetter ℚ (.xi 0)) (freeAlgebraLetter ℚ (.u 0))) + exampleRho := by
  simp [lastCusp, exampleGammaLetter, Fin.sum_univ_two]

theorem hasNoWordsBelowLength_lastCusp : hasNoWordsBelowLength 1 (lastCusp exampleGammaLetter exampleRho) := by
  rw [example_last_letter_eq]
  have hb : ∀ a b : Gen 1 2, hasNoWordsBelowLength 1 (br (freeAlgebraLetter ℚ a) (freeAlgebraLetter ℚ b)) := fun a b =>
    hasNoWordsBelowLength_mono (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_one_letter a) (hasNoWordsBelowLength_one_letter b)) (by norm_num)
  exact hasNoWordsBelowLength_add (hasNoWordsBelowLength_sub (hasNoWordsBelowLength_neg (hasNoWordsBelowLength_one_letter _))
    (hasNoWordsBelowLength_add (hasNoWordsBelowLength_add (hb _ _) (hb _ _)) (hb _ _)))
    (hasNoWordsBelowLength_mono (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_one_letter _) (hasNoWordsBelowLength_one_letter _)) (hasNoWordsBelowLength_one_letter _))
      (by norm_num))

theorem hasNoWordsBelowLength_exampleDerivation_lastCusp : hasNoWordsBelowLength 5 (exampleDerivation (lastCusp exampleGammaLetter exampleRho)) := by
  rw [example_last_letter_eq, map_add, map_sub, map_neg, map_add, map_add]
  refine hasNoWordsBelowLength_add (hasNoWordsBelowLength_sub (hasNoWordsBelowLength_neg ?_)
    (hasNoWordsBelowLength_add (hasNoWordsBelowLength_add (hasNoWordsBelowLength_exampleDerivation_bracket _ _) (hasNoWordsBelowLength_exampleDerivation_bracket _ _)) (hasNoWordsBelowLength_exampleDerivation_bracket _ _))) ?_
  · rw [exampleDerivation_letter]; simp only [exampleDerivationOnLetters, reduceCtorEq, if_false]; exact hasNoWordsBelowLength_zero 5
  · unfold exampleRho
    have h := letterExtendedDerivation_bracket exampleDerivationOnLetters (br (freeAlgebraLetter ℚ (.w 0)) (freeAlgebraLetter ℚ (.u 0))) (freeAlgebraLetter ℚ (.u 0))
    unfold exampleDerivation; rw [h]
    exact hasNoWordsBelowLength_add
      (hasNoWordsBelowLength_mono (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_exampleDerivation_bracket _ _) (hasNoWordsBelowLength_one_letter _)) (by norm_num))
      (hasNoWordsBelowLength_mono (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_one_letter _) (hasNoWordsBelowLength_one_letter _)) (hasNoWordsBelowLength_exampleDerivation_letter _))
        (by norm_num))

theorem hasNoWordsBelowLength_exampleBetaBrackets_last : hasNoWordsBelowLength 4 (exampleBetaBrackets (Fin.last 1)) :=
  hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_one_letter _) (hasNoWordsBelowLength_one_letter _)) (hasNoWordsBelowLength_one_letter _))
    (hasNoWordsBelowLength_one_letter _)

theorem eqLow_of_hasNoWordsBelowLength_five {x y : FreeAlgebraOnGenerators ℚ 1 2} (hx : hasNoWordsBelowLength 5 x) (hy : hasNoWordsBelowLength 5 y) : EqLow x y :=
  fun v hv => by rw [hx v (by omega), hy v (by omega)]

theorem tripleBracketWord_ne : tripleBracketWord ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => coeff x [Gen.w 0, Gen.u 0, Gen.u 0, Gen.u 0]) h
  simp [tripleBracketWord, br, wordCoeff_sub, wordCoeff_mul, Finset.sum_range_succ, wordCoeff_letter,
    wordCoeff_zero] at h1

theorem exampleBetaBrackets_ne : exampleBetaBrackets (Fin.last 1) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => coeff x [Gen.u 0, Gen.u 1, Gen.u 1, Gen.u 1]) h
  simp [exampleBetaBrackets, br, wordCoeff_sub, wordCoeff_mul, Finset.sum_range_succ, wordCoeff_letter,
    wordCoeff_zero] at h1

theorem exampleRho_ne : exampleRho ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => coeff x [Gen.w 0, Gen.u 0, Gen.u 0]) h
  simp [exampleRho, br, wordCoeff_sub, wordCoeff_mul, Finset.sum_range_succ, wordCoeff_letter,
    wordCoeff_zero] at h1

theorem exampleGammaLetter_ne : exampleGammaLetter 0 ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => coeff x [Gen.u 0]) h
  simp [exampleGammaLetter, wordCoeff_letter, wordCoeff_zero] at h1

theorem freeLieDerivationCoreExample_holds :
    ∃ (N : FreeAlgebraOnGenerators ℚ 1 2 →ₗ[ℚ] FreeAlgebraOnGenerators ℚ 1 2) (β : Fin 2 → FreeAlgebraOnGenerators ℚ 1 2) (γ : Fin 1 → FreeAlgebraOnGenerators ℚ 1 2)
      (ρ : FreeAlgebraOnGenerators ℚ 1 2) (c₀ : Fin 2),
      (∀ x y : FreeAlgebraOnGenerators ℚ 1 2, N (x * y) = N x * y + x * N y) ∧
      (∀ a : Gen 1 2, IsLie (N (freeAlgebraLetter ℚ a))) ∧
      (∀ a : Gen 1 2, HasWt (N (freeAlgebraLetter ℚ a)) a.wt) ∧
      (∀ (a : Gen 1 2) (v : List (Gen 1 2)), v.length ≤ 2 → coeff (N (freeAlgebraLetter ℚ a)) v = 0) ∧
      (∀ (a b : Gen 1 2) (i j : Fin 2),
        coeff (N (freeAlgebraLetter ℚ a)) [b, .u i, .u j] + coeff (N (freeAlgebraLetter ℚ a)) [b, .u j, .u i] = 0) ∧
      (∀ c, IsLie (β c)) ∧ (∀ c, HasWt (β c) 0) ∧
      (∀ c, γ c ∈ Submodule.span ℚ (Set.range fun i : Fin 2 => freeAlgebraLetter ℚ (.u i : Gen 1 2))) ∧
      IsLie ρ ∧ HasWt ρ 1 ∧ (∀ v : List (Gen 1 2), v.length ≤ 2 → coeff ρ v = 0) ∧
      (∀ c : Fin 1, EqLow (N (freeAlgebraLetter ℚ (.xi c))) (br (freeAlgebraLetter ℚ (.xi c)) (β c.castSucc))) ∧
      EqLow (N (lastCusp γ ρ)) (br (lastCusp γ ρ) (β (Fin.last 1))) ∧
      β c₀ = 0 ∧
      N (freeAlgebraLetter ℚ (.w 0)) ≠ 0 ∧ β (Fin.last 1) ≠ 0 ∧ γ 0 ≠ 0 ∧ ρ ≠ 0 := by
  have hL : ∀ a b : Gen 1 2, IsLie (br (freeAlgebraLetter ℚ a) (freeAlgebraLetter ℚ b)) := fun a b =>
    IsLie.br (IsLie.letter a) (IsLie.letter b)
  refine ⟨exampleDerivation, exampleBetaBrackets, exampleGammaLetter, exampleRho, 0, fun x y => letterExtendedDerivation_mul exampleDerivationOnLetters x y,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [exampleDerivation_letter]; unfold exampleDerivationOnLetters; split_ifs
    · exact IsLie.br (IsLie.br (hL _ _) (IsLie.letter _)) (IsLie.letter _)
    · exact isLie_zero a
  · intro a
    rw [exampleDerivation_letter]; unfold exampleDerivationOnLetters; split_ifs with h
    · subst h
      have := hasWt_bracket (hasWt_bracket (hasWt_bracket (hasWt_letter (K := ℚ) (Gen.w (0 : Fin 2) : Gen 1 2))
        (hasWt_letter (Gen.u 0))) (hasWt_letter (Gen.u 0))) (hasWt_letter (Gen.u 0))
      simpa [Gen.wt, tripleBracketWord] using this
    · exact hasWt_zero _
  · intro a v hv; exact hasNoWordsBelowLength_exampleDerivation_letter a v (by omega)
  · intro a b i j
    rw [hasNoWordsBelowLength_exampleDerivation_letter a _ (by simp), hasNoWordsBelowLength_exampleDerivation_letter a _ (by simp), add_zero]
  · intro c
    fin_cases c
    · exact isLie_zero (Gen.u 0)
    · exact IsLie.br (IsLie.br (hL _ _) (IsLie.letter _)) (IsLie.letter _)
  · intro c
    fin_cases c
    · exact hasWt_zero 0
    · have := hasWt_bracket (hasWt_bracket (hasWt_bracket (hasWt_letter (K := ℚ) (Gen.u (0 : Fin 2) : Gen 1 2))
        (hasWt_letter (Gen.u 1))) (hasWt_letter (Gen.u 1))) (hasWt_letter (Gen.u 1))
      simpa [Gen.wt, exampleBetaBrackets] using this
  · intro c
    exact Submodule.subset_span ⟨0, rfl⟩
  · exact IsLie.br (hL _ _) (IsLie.letter _)
  · have := hasWt_bracket (hasWt_bracket (hasWt_letter (K := ℚ) (Gen.w (0 : Fin 2) : Gen 1 2))
      (hasWt_letter (Gen.u 0))) (hasWt_letter (Gen.u 0))
    simpa [Gen.wt, exampleRho] using this
  · intro v hv
    exact hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_bracket (hasNoWordsBelowLength_one_letter _) (hasNoWordsBelowLength_one_letter _)) (hasNoWordsBelowLength_one_letter _) v
      (by omega)
  · intro c v _
    have hc : c.castSucc = (0 : Fin 2) := by
      rw [Subsingleton.elim c 0]; rfl
    rw [hc, exampleDerivation_letter]
    simp [exampleDerivationOnLetters, exampleBetaBrackets, br, wordCoeff_zero]
  · exact eqLow_of_hasNoWordsBelowLength_five hasNoWordsBelowLength_exampleDerivation_lastCusp
      (hasNoWordsBelowLength_mono (hasNoWordsBelowLength_bracket hasNoWordsBelowLength_lastCusp hasNoWordsBelowLength_exampleBetaBrackets_last) (by norm_num))
  · rfl
  · rw [exampleDerivation_letter]; simpa [exampleDerivationOnLetters] using tripleBracketWord_ne
  · exact exampleBetaBrackets_ne
  · exact exampleGammaLetter_ne
  · exact exampleRho_ne

example := (@freeLieDerivationCoreExample_holds : freeLieDerivationCoreExample)

end AbsoluteGrothendieck.ResiduesAndForms.C.Lie
