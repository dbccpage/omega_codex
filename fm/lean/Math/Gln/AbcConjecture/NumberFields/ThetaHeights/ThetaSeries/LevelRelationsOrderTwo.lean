module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.LevelRelations

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private theorem exists_fiber_sum {ι Q : Type*} [Fintype ι] [Fintype Q] {M : ℕ} (q : ι → Q) (l : ι → ℂ)
    (hl : ∀ p, l p ∈ cyclotomicIntegers M) :
    ∃ L : Q → ℂ, (∀ x, L x ∈ cyclotomicIntegers M) ∧ ∀ F : Q → ℂ, ∑ p, l p * F (q p) = ∑ x, L x * F x := by
  classical
  refine ⟨fun x => ∑ p, if q p = x then l p else 0, fun x => Subalgebra.sum_mem _ fun p _ => ?_, fun F => ?_⟩
  · split_ifs
    exacts [hl p, Subalgebra.zero_mem _]
  · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp

private theorem even_sum_sign_mul (ε n : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hn : Even (∑ i, n i)) :
    Even (∑ i, ε i * n i) := by
  have e : ∑ i, ε i * n i = ∑ i, n i - ∑ i, (1 - ε i) * n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : ∀ i, Even ((1 - ε i) * n i) := fun i => by
    rcases hε i with h | h
    · simp [h]
    · exact ⟨n i, by rw [h]; ring⟩
  have h4 : Even (∑ i, (1 - ε i) * n i) := by
    rw [Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  rw [e]
  exact hn.sub h4

private theorem even_sum_first {M : ℕ} {a b c d : Characteristic g M} (h : EvenSum a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → Characteristic g M) i).1 j : ℕ) : ℤ)) := by
  have := (h j).1.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem even_sum_second {M : ℕ} {a b c d : Characteristic g M} (h : EvenSum a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → Characteristic g M) i).2 j : ℕ) : ℤ)) := by
  have := (h j).2.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem thetaMoment_sign_mul {M : ℕ} (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Characteristic g M) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (z : Fin g → ℂ) :
    thetaMoment s τ (fun j => ((ε * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun j => z j + ((ε * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      (ε : ℂ) ^ s.card * levelMoment s M τ ((ε : ℂ) • z) c := by
  rcases hε with rfl | rfl
  · simp [levelMoment]
  · have e1 : (fun j => ((-1 * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) = -fun j => ((c.1 j : ℕ) : ℝ) / M := by
      funext j
      simp only [Pi.neg_apply]
      push_cast
      ring
    have e2 : (fun j => z j + ((-1 * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
        -fun j => (((-1 : ℤ) : ℂ) • z) j + ((c.2 j : ℕ) : ℂ) / M := by
      funext j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e1, e2, thetaMoment_neg, levelMoment, Int.cast_neg, Int.cast_one]

private theorem thetaProduct_sign_mul {M : ℕ} (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (χ : Fin 4 → Characteristic g M) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : Fin 4 → Fin g → ℂ) :
    thetaProduct S τ (fun i j => ((ε i * (((χ i).1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((ε i * (((χ i).2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      ∏ i, (ε i : ℂ) ^ (S i).card * levelMoment (S i) M τ ((ε i : ℂ) • z i) (χ i) :=
  Finset.prod_congr rfl fun i _ => thetaMoment_sign_mul (S i) τ (χ i) (ε i) (hε i) (z i)

private theorem exists_riemann_sign_eq {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (χ : Fin 4 → Characteristic g M)
    (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ₁ : ∀ t, Even (∑ i, (((χ i).1 t : ℕ) : ℤ)))
    (hχ₂ : ∀ t, Even (∑ i, (((χ i).2 t : ℕ) : ℤ))) :
    ∃ (q : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → Characteristic g M)
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, l p ∈ cyclotomicIntegers M) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin 4 → Fin g → ℂ,
        (2 : ℂ) ^ g * ∏ i, levelMoment 0 M τ ((ε i : ℂ) • z i) (χ i) =
            ∑ p, l p * ∏ k, levelMoment 0 M τ (fun t => ∑ r, (riemannMatrix k r : ℂ) * z r t) (q p k) ∧
          ∀ (i i' : Fin 4) (j j' : Fin g),
            (2 : ℂ) ^ g * ∏ m, (ε m : ℂ) ^ ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m).card *
                levelMoment ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  ((ε m : ℂ) • z m) (χ m) =
              ∑ p, l p * ∑ k, ∑ k', (riemannMatrix i k : ℂ) * (riemannMatrix i' k' : ℂ) *
                ∏ m, levelMoment ((Pi.single k {j} + Pi.single k' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  (fun t => ∑ r, (riemannMatrix m r : ℂ) * z r t) (q p m) := by
  obtain ⟨q, l, hl, h⟩ := exists_riemann_term_eq hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
    (fun i t => ε i * (((χ i).2 t : ℕ) : ℤ)) (fun t => even_sum_sign_mul ε _ hε (hχ₁ t))
    (fun t => even_sum_sign_mul ε _ hε (hχ₂ t))
  refine ⟨fun p => q p.1 p.2, fun p => l p.1 p.2, fun p => hl _ _, fun τ hτ z => ⟨?_, fun i i' j j' => ?_⟩⟩
  · have e := thetaProduct_sign_mul 0 τ χ ε hε z
    simp only [Pi.zero_apply, Multiset.card_zero, pow_zero, one_mul] at e
    rw [← e, thetaProduct_eq_sum hτ, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, h α β 0 τ z]
    rfl
  · rw [← thetaProduct_sign_mul _ τ χ ε hε z, thetaProduct_single_add_single_eq_sum hτ, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e := h α β (Pi.single k {j} + Pi.single k' {j'}) τ z
    linear_combination (riemannMatrix i k : ℂ) * (riemannMatrix i' k' : ℂ) * e

private theorem sum_hirota_riemannMatrix (Y : Fin 4 → Fin 4 → ℂ) :
    (∑ k, ∑ k', (riemannMatrix 0 k : ℂ) * (riemannMatrix 0 k' : ℂ) * Y k k') +
        (∑ k, ∑ k', (riemannMatrix 1 k : ℂ) * (riemannMatrix 1 k' : ℂ) * Y k k') -
        (∑ k, ∑ k', (riemannMatrix 0 k : ℂ) * (riemannMatrix 1 k' : ℂ) * Y k k') -
        (∑ k, ∑ k', (riemannMatrix 1 k : ℂ) * (riemannMatrix 0 k' : ℂ) * Y k k') =
      Y 2 2 + Y 3 3 + Y 2 3 + Y 3 2 := by
  simp [Fin.sum_univ_four, riemannMatrix]
  ring

private theorem sum_sum_riemannMatrix (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (riemannMatrix i k : ℂ) * (riemannMatrix i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, riemannMatrix]
  ring


private theorem vecFour_apply {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem sum_hirota {ι : Type*} [Fintype ι] (l : ι → ℂ) (Y : ι → Fin 4 → Fin 4 → ℂ) :
    (∑ p, l p * ∑ k, ∑ k', (riemannMatrix 0 k : ℂ) * (riemannMatrix 0 k' : ℂ) * Y p k k') +
        (∑ p, l p * ∑ k, ∑ k', (riemannMatrix 1 k : ℂ) * (riemannMatrix 1 k' : ℂ) * Y p k k') -
        (∑ p, l p * ∑ k, ∑ k', (riemannMatrix 0 k : ℂ) * (riemannMatrix 1 k' : ℂ) * Y p k k') -
        (∑ p, l p * ∑ k, ∑ k', (riemannMatrix 1 k : ℂ) * (riemannMatrix 0 k' : ℂ) * Y p k k') =
      ∑ p, l p * (Y p 2 2 + Y p 3 3 + Y p 2 3 + Y p 3 2) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← sum_hirota_riemannMatrix (Y p)]
  ring

private theorem sum_sum_sum_comm {ι : Type*} [Fintype ι] (f : Fin 4 → Fin 4 → ι → ℂ) :
    ∑ i, ∑ i', ∑ p, f i i' p = ∑ p, ∑ i, ∑ i', f i i' p :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private def signChoice (e : Fin 2 × Fin 2) : Fin 4 → ℤ := ![(-1) ^ (e.1 : ℕ), (-1) ^ (e.2 : ℕ), 1, 1]

private theorem signChoice_eq_or (e : Fin 2 × Fin 2) (i : Fin 4) : signChoice e i = 1 ∨ signChoice e i = -1 := by
  fin_cases i <;> simp [signChoice, neg_one_pow_eq_or]

private theorem sum_signChoice (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) :
    ∑ e, ((signChoice e 0 * signChoice e 1 : ℤ) : ℂ) * ∑ i, ∑ i', ∏ m,
        ((signChoice e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m =
      4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_four, signChoice,
    vecFour_apply, Pi.add_apply]
  simp +decide only [Pi.single_apply, add_zero, zero_add, Multiset.card_zero,
    Multiset.card_singleton, Multiset.card_add, Fin.val_zero, Fin.val_one, ↓reduceIte]
  ring

private theorem sum_signChoice_mul (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) (C : ℂ) :
    ∑ e, ((signChoice e 0 * signChoice e 1 : ℤ) : ℂ) * (C * ∑ i, ∑ i', ∏ m,
        ((signChoice e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m) =
      C * (4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3)) := by
  rw [← sum_signChoice, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem exists_hirota_eq_sum {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Characteristic g M}
    (h : EvenSum a b c d) :
    ∃ l : Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * levelMoment 0 M τ 0 c * levelMoment 0 M τ 0 d *
            (levelMoment 0 M τ z a * levelMoment 0 M τ z b) =
          ∑ x, l x * levelMoment 0 M τ z x.1 * levelMoment 0 M τ z x.2.1 *
            (levelMoment 0 M τ 0 x.2.2.1 * levelMoment 0 M τ 0 x.2.2.2) ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * levelMoment 0 M τ 0 c * levelMoment 0 M τ 0 d *
            (levelMoment {j, k} M τ z a * levelMoment 0 M τ z b + levelMoment 0 M τ z a * levelMoment {j, k} M τ z b -
              levelMoment {j} M τ z a * levelMoment {k} M τ z b - levelMoment {k} M τ z a * levelMoment {j} M τ z b) =
          ∑ x, l x * levelMoment 0 M τ z x.1 * levelMoment 0 M τ z x.2.1 *
            (levelMoment {j, k} M τ 0 x.2.2.1 * levelMoment 0 M τ 0 x.2.2.2 +
              levelMoment 0 M τ 0 x.2.2.1 * levelMoment {j, k} M τ 0 x.2.2.2 +
              levelMoment {j} M τ 0 x.2.2.1 * levelMoment {k} M τ 0 x.2.2.2 +
              levelMoment {k} M τ 0 x.2.2.1 * levelMoment {j} M τ 0 x.2.2.2) := by
  classical
  obtain ⟨q, l, hl, H⟩ := exists_riemann_sign_eq hM h2 ![a, b, c, d] (fun _ => 1) (fun _ => Or.inl rfl)
    (even_sum_first h) (even_sum_second h)
  obtain ⟨L, hL, hF⟩ := exists_fiber_sum (fun p => (q p 0, q p 1, q p 2, q p 3)) l hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hT : ∀ m : Fin 4, (fun t => ∑ r, (riemannMatrix m r : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) r t) =
      (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m := fun m => by
    funext t
    fin_cases m <;> simp [riemannMatrix, Fin.sum_univ_four] <;> ring
  obtain ⟨H0, H2⟩ := H τ hτ ![z, z, 0, 0]
  simp only [hT, Int.cast_one, one_smul, one_pow, one_mul] at H0 H2
  refine ⟨?_, fun j k => ?_⟩
  · simp only [Fin.prod_univ_four, vecFour_apply] at H0
    simp only [mul_assoc]
    rw [← hF fun x => levelMoment 0 M τ z x.1 * (levelMoment 0 M τ z x.2.1 *
      (levelMoment 0 M τ 0 x.2.2.1 * levelMoment 0 M τ 0 x.2.2.2))]
    refine Eq.trans ?_ (H0.trans ?_)
    · ring
    · exact Finset.sum_congr rfl fun p _ => by ring
  · have key := congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (H2 0 0 j k) (H2 1 1 j k))
      (H2 0 1 j k)) (H2 1 0 j k)
    simp only [sum_hirota] at key
    simp only [mul_assoc]
    rw [← hF fun x => levelMoment 0 M τ z x.1 * (levelMoment 0 M τ z x.2.1 *
      (levelMoment {j, k} M τ 0 x.2.2.1 * levelMoment 0 M τ 0 x.2.2.2 +
        levelMoment 0 M τ 0 x.2.2.1 * levelMoment {j, k} M τ 0 x.2.2.2 +
        levelMoment {j} M τ 0 x.2.2.1 * levelMoment {k} M τ 0 x.2.2.2 +
        levelMoment {k} M τ 0 x.2.2.1 * levelMoment {j} M τ 0 x.2.2.2))]
    refine Eq.trans ?_ (key.trans ?_)
    · simp +decide only [Fin.prod_univ_four, vecFour_apply, Pi.add_apply, Pi.single_apply,
        Multiset.insert_eq_cons, Multiset.singleton_add, ↓reduceIte, add_zero, zero_add]
      ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      simp +decide only [Fin.prod_univ_four, vecFour_apply, Pi.add_apply, Pi.single_apply,
        Multiset.insert_eq_cons, Multiset.singleton_add, ↓reduceIte, add_zero, zero_add]
      ring

theorem exists_gradient_mul_gradient_eq_sum {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Characteristic g M}
    (h : EvenSum a b c d) :
    ∃ l : Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∑ x, l x * levelMoment 0 M τ 0 x.1 * levelMoment 0 M τ 0 x.2.1 * levelMoment 0 M τ 0 x.2.2.1 *
          levelMoment 0 M τ 0 x.2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * levelMoment 0 M τ 0 c * levelMoment 0 M τ 0 d *
            (levelMoment {j} M τ 0 a * levelMoment {k} M τ 0 b + levelMoment {k} M τ 0 a * levelMoment {j} M τ 0 b) =
          ∑ x, l x * levelMoment 0 M τ 0 x.1 * levelMoment 0 M τ 0 x.2.1 * levelMoment 0 M τ 0 x.2.2.1 *
            levelMoment {j, k} M τ 0 x.2.2.2 := by
  classical
  choose q l hl H using fun e => exists_riemann_sign_eq hM h2 ![a, b, c, d] (signChoice e) (signChoice_eq_or e)
    (even_sum_first h) (even_sum_second h)
  obtain ⟨L, hL, hF⟩ := exists_fiber_sum (fun p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) =>
      (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0))
    (fun p => ((signChoice p.1 0 * signChoice p.1 1 : ℤ) : ℂ) * l p.1 p.2)
    fun p => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (hl _ _)
  refine ⟨L, hL, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((signChoice e 0 * signChoice e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      vecFour_apply] at key
    simp only [mul_assoc]
    rw [← hF fun x => levelMoment 0 M τ 0 x.1 * (levelMoment 0 M τ 0 x.2.1 *
      (levelMoment 0 M τ 0 x.2.2.1 * levelMoment 0 M τ 0 x.2.2.2)), Fintype.sum_prod_type]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, signChoice]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((signChoice e 0 * signChoice e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [sum_sum_sum_comm (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, sum_sum_riemannMatrix, Pi.zero_apply, smul_zero, mul_zero,
      Finset.sum_const_zero, hz] at key
    rw [sum_signChoice_mul (fun s m => levelMoment s M τ 0 (![a, b, c, d] m))] at key
    simp only [vecFour_apply] at key
    simp only [mul_assoc]
    rw [← hF fun x => levelMoment 0 M τ 0 x.1 * (levelMoment 0 M τ 0 x.2.1 *
      (levelMoment 0 M τ 0 x.2.2.1 * levelMoment {j, k} M τ 0 x.2.2.2)), Fintype.sum_prod_type]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

end AbcNumberFields.ThetaHeights
