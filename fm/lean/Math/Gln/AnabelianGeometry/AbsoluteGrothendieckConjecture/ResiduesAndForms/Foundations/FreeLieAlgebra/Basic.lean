import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.FreeLieAlgebra.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Lie

variable {K : Type*} [Field K] {m g : ℕ}

open FreeAlgebra

theorem wordCoeff_add₃ (x y : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) :
    coeff (x + y) v = coeff x v + coeff y v := by
  simp [coeff]

theorem wordCoeff_smul₃ (r : K) (x : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) :
    coeff (r • x) v = r * coeff x v := by
  simp [coeff]

theorem wordCoeff_zero₃ (v : List (Gen m g)) : coeff (0 : FreeAlgebraOnGenerators K m g) v = 0 := by
  simp [coeff]

theorem wordCoeff_neg₃ (x : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) : coeff (-x) v = -coeff x v := by
  have h := wordCoeff_smul₃ (-1 : K) x v
  simpa using h

theorem wordCoeff_sub₃ (x y : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) :
    coeff (x - y) v = coeff x v - coeff y v := by
  rw [sub_eq_add_neg, wordCoeff_add₃, wordCoeff_neg₃, sub_eq_add_neg]

theorem wordCoeff_sum₂ {ι : Type*} (s : Finset ι) (f : ι → FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) :
    coeff (∑ i ∈ s, f i) v = ∑ i ∈ s, coeff (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wordCoeff_zero₃]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wordCoeff_add₃, ih]

theorem wordCoeff_mul₃ (x y : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) :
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

theorem wordCoeff_letter₂ (a : Gen m g) (v : List (Gen m g)) :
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

def LowZero (k : ℕ) (x : FreeAlgebraOnGenerators K m g) : Prop :=
  ∀ v : List (Gen m g), v.length < k → coeff x v = 0

theorem lowZero_add {k : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : LowZero k x) (hy : LowZero k y) :
    LowZero k (x + y) := fun v hv => by rw [wordCoeff_add₃, hx v hv, hy v hv, add_zero]

theorem lowZero_neg {k : ℕ} {x : FreeAlgebraOnGenerators K m g} (hx : LowZero k x) : LowZero k (-x) :=
  fun v hv => by rw [wordCoeff_neg₃, hx v hv, neg_zero]

theorem lowZero_sub {k : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : LowZero k x) (hy : LowZero k y) :
    LowZero k (x - y) := fun v hv => by rw [wordCoeff_sub₃, hx v hv, hy v hv, sub_zero]

theorem lowZero_smul {k : ℕ} (r : K) {x : FreeAlgebraOnGenerators K m g} (hx : LowZero k x) :
    LowZero k (r • x) := fun v hv => by rw [wordCoeff_smul₃, hx v hv, mul_zero]

theorem lowZero_zero (k : ℕ) : LowZero k (0 : FreeAlgebraOnGenerators K m g) := fun v _ => wordCoeff_zero₃ v

theorem lowZero_sum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → FreeAlgebraOnGenerators K m g)
    (h : ∀ i ∈ s, LowZero k (f i)) : LowZero k (∑ i ∈ s, f i) := fun v hv => by
  rw [wordCoeff_sum₂]; exact Finset.sum_eq_zero fun i hi => h i hi v hv

theorem lowZero_mono {k l : ℕ} {x : FreeAlgebraOnGenerators K m g} (h : LowZero k x) (hl : l ≤ k) : LowZero l x :=
  fun v hv => h v (by omega)

theorem lowZero_mul {i j : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : LowZero i x) (hy : LowZero j y) :
    LowZero (i + j) (x * y) := fun v hv => by
  rw [wordCoeff_mul₃]
  refine Finset.sum_eq_zero fun n hn => ?_
  simp only [Finset.mem_range] at hn
  by_cases h : n < i
  · rw [hx _ (by simp; omega), zero_mul]
  · rw [hy _ (by simp; omega), mul_zero]

theorem lowZero_bracket {i j : ℕ} {x y : FreeAlgebraOnGenerators K m g} (hx : LowZero i x) (hy : LowZero j y) :
    LowZero (i + j) (br x y) := by
  unfold br
  exact lowZero_sub (lowZero_mul hx hy) (by rw [add_comm]; exact lowZero_mul hy hx)

theorem lowZero_letter (a : Gen m g) : LowZero 1 (freeAlgebraLetter K a) := fun v hv => by
  rw [wordCoeff_letter₂, if_neg]; intro h; subst h; simp at hv

theorem isLie_ids {x : FreeAlgebraOnGenerators K m g} (hx : IsLie x) :
    coeff x [] = 0 ∧ (∀ a b, coeff x [a, b] + coeff x [b, a] = 0) ∧
      (∀ a b c, coeff x [a, b, c] + coeff x [b, a, c] + coeff x [b, c, a] = 0) := by
  induction hx with
  | letter a =>
    refine ⟨?_, fun a' b' => ?_, fun a' b' c' => ?_⟩ <;> simp [wordCoeff_letter₂]
  | add _ _ h1 h2 =>
    obtain ⟨p0, p2, p3⟩ := h1
    obtain ⟨q0, q2, q3⟩ := h2
    refine ⟨?_, fun a b => ?_, fun a b c => ?_⟩
    · rw [wordCoeff_add₃, p0, q0, add_zero]
    · simp only [wordCoeff_add₃]; linear_combination p2 a b + q2 a b
    · simp only [wordCoeff_add₃]; linear_combination p3 a b c + q3 a b c
  | smul r _ h1 =>
    obtain ⟨p0, p2, p3⟩ := h1
    refine ⟨?_, fun a b => ?_, fun a b c => ?_⟩
    · rw [wordCoeff_smul₃, p0, mul_zero]
    · simp only [wordCoeff_smul₃]; linear_combination r * p2 a b
    · simp only [wordCoeff_smul₃]; linear_combination r * p3 a b c
  | @br x y _ _ h1 h2 =>
    obtain ⟨p0, p2, p3⟩ := h1
    obtain ⟨q0, q2, q3⟩ := h2
    refine ⟨?_, fun a b => ?_, fun a b c => ?_⟩
    · simp [AbsoluteGrothendieck.ResiduesAndForms.C.Lie.br, wordCoeff_sub₃, wordCoeff_mul₃, p0, q0]
    · simp [AbsoluteGrothendieck.ResiduesAndForms.C.Lie.br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, p0, q0]
      ring
    · simp [AbsoluteGrothendieck.ResiduesAndForms.C.Lie.br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, p0, q0]
      linear_combination (coeff y [c]) * p2 a b + (coeff x [b]) * q2 a c
        - (coeff x [c]) * q2 a b - (coeff y [b]) * p2 a c

noncomputable def mono (l : List (Gen m g)) : FreeAlgebraOnGenerators K m g := (l.map (freeAlgebraLetter K)).prod

theorem equiv_mono (l : List (Gen m g)) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (mono (K := K) l) =
      MonoidAlgebra.single (FreeMonoid.ofList l) 1 := by
  induction l with
  | nil => simp [mono, MonoidAlgebra.one_def]
  | cons a l ih =>
    rw [mono, List.map_cons, List.prod_cons, map_mul, ← mono, ih]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single]

theorem wordCoeff_monomial (l v : List (Gen m g)) :
    coeff (mono (K := K) l) v = if v = l then 1 else 0 := by
  classical
  unfold coeff
  rw [equiv_mono, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : v = l
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'; apply h
    have := congrArg FreeMonoid.toList h'
    simpa [eq_comm] using this

theorem lowZero_mono_word (l : List (Gen m g)) : LowZero l.length (mono (K := K) l) :=
  fun v hv => by rw [wordCoeff_monomial, if_neg]; rintro rfl; omega

theorem sum_mono (x : FreeAlgebraOnGenerators K m g) :
    x = ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid x).coeff.support,
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid x).coeff w • mono (K := K) (FreeMonoid.toList w) := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  rw [map_sum]
  simp only [map_smul, equiv_mono, FreeMonoid.ofList_toList, MonoidAlgebra.smul_single, smul_eq_mul,
    mul_one]
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (FreeAlgebra.equivMonoidAlgebraFreeMonoid x)]
  rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.Lie
