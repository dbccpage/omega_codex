import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.Defs

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
variable {R V β : Type} [CommRing R] [Fintype V] [Fintype β] [DecidableEq β]
theorem degreeOf_matrix_mul_le {A B : Matrix β β (MvPolynomial V R)} {v d d'} (h : ∀ x y, (A x y).degreeOf v ≤ d) (h' : ∀ x y, (B x y).degreeOf v ≤ d') (x y) :
    ((A * B) x y).degreeOf v ≤ d + d' := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun z _ => ?_)
  exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (add_le_add (h _ _) (h' _ _))
theorem degreeOf_matrix_pow_le {A : Matrix β β (MvPolynomial V R)} {v d} (h : ∀ x y, (A x y).degreeOf v ≤ d) (n x y) : ((A ^ n) x y).degreeOf v ≤ n * d := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [MvPolynomial.degreeOf_one]; exact Nat.zero_le _
    · rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact degreeOf_matrix_mul_le ih h x y
theorem degreeOf_traceForm_le {a : Option β → Matrix β β (MvPolynomial V R)} {v d} (h : ∀ i x y, (a i x y).degreeOf v ≤ d) (x y) : (fT a x y).degreeOf v ≤ 3 * d := by
  show (∑ z, (a none * a (some x) * a (some y)) z z).degreeOf v ≤ 3 * d
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun z _ => ?_)
  rw [show 3 * d = d + d + d by ring]
  exact degreeOf_matrix_mul_le (degreeOf_matrix_mul_le (h none) (h (some x))) (h (some y)) z z
theorem fHt_ev (σ : R →+* ℂ) {d M : ℕ} {B : ℝ} {s : V → ℕ} {P : MvPolynomial V R}
    (h : ∀ v, P.degreeOf v ≤ d) (h' : ∀ m, ‖σ (P.coeff m)‖ ≤ B) (l : ∀ v, s v ≤ M) :
    ‖σ (MvPolynomial.eval (fun v => (s v : R)) P)‖ ≤ (d + 1) ^ Fintype.card V * (M + 1) ^ (d * Fintype.card V) * B := by
  classical
  have hB : 0 ≤ B := (norm_nonneg _).trans (h' 0)
  have card_bound : P.support.card ≤ (d + 1) ^ Fintype.card V := by
    calc P.support.card ≤ (Fintype.piFinset fun _ : V => Finset.range (d + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun m v => m v) (fun m hm => ?_) (fun m _ m' _ e => ?_)
          · simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
            intro v
            exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf v (Finset.mem_coe.1 hm)).trans (h v))
          · exact Finsupp.ext fun v => congrFun e v
      _ = (d + 1) ^ Fintype.card V := by simp
  have key : ∀ m ∈ P.support, ‖σ (P.coeff m * ∏ i, ((s i : R)) ^ m i)‖ ≤ B * ((M : ℝ) + 1) ^ (d * Fintype.card V) := by
    intro m hm
    rw [map_mul, norm_mul, map_prod, norm_prod]
    refine mul_le_mul (h' m) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
    calc ∏ i, ‖σ ((s i : R) ^ m i)‖ ≤ ∏ _i : V, ((M : ℝ) + 1) ^ d := by
          refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast]
          calc (s i : ℝ) ^ m i ≤ ((M : ℝ) + 1) ^ m i := by
                gcongr
                exact_mod_cast Nat.le_succ_of_le (l i)
            _ ≤ ((M : ℝ) + 1) ^ d := pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg M))
                ((MvPolynomial.monomial_le_degreeOf i hm).trans (h i))
      _ = ((M : ℝ) + 1) ^ (d * Fintype.card V) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  rw [MvPolynomial.eval_eq', map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, show ∀ a b c : ℝ, a * (b * c) = a * c * b from fun a b c => by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast card_bound) (by positivity)) hB
theorem norm_map_matrix_mul_entry_le {S : Type} [CommRing S] (f : S →+* ℂ) {P Q : Matrix β β S} {e e' : ℝ} (he : 0 ≤ e)
    (hP : ∀ i j, ‖f (P i j)‖ ≤ e) (hQ : ∀ i j, ‖f (Q i j)‖ ≤ e') (i j) :
    ‖f ((P * Q) i j)‖ ≤ (Fintype.card β : ℝ) * (e * e') := by
  rw [Matrix.mul_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖f (P i k * Q k j)‖ ≤ ∑ _k : β, e * e' := Finset.sum_le_sum fun k _ => by
        rw [map_mul, norm_mul]; exact mul_le_mul (hP _ _) (hQ _ _) (norm_nonneg _) he
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
theorem fHt_T {a : Option β → Matrix β β (MvPolynomial V R)} (σ : R →+* ℂ) {d M : ℕ} {B : ℝ} {s : V → ℕ} (h : ∀ i x y v, (a i x y).degreeOf v ≤ d)
    (h' : ∀ i x y m, ‖σ ((a i x y).coeff m)‖ ≤ B) (l : ∀ v, s v ≤ M) (x y) :
    ‖σ (MvPolynomial.eval (fun v => (s v : R)) (fT a x y))‖ ≤ (Fintype.card β * (d + 1) ^ Fintype.card V * (M + 1) ^ (d * Fintype.card V) * B) ^ 3 := by
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ((d : ℝ) + 1) ^ Fintype.card V * ((M : ℝ) + 1) ^ (d * Fintype.card V) * B := ⟨_, rfl⟩
  let g : MvPolynomial V R →+* ℂ := σ.comp (MvPolynomial.eval fun v => (s v : R))
  have hE : ∀ i x y, ‖g (a i x y)‖ ≤ E := fun i x y => by
    rw [hEdef]; exact fHt_ev σ (h i x y) (h' i x y) l
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE none x y)
  have h2 := norm_map_matrix_mul_entry_le g hE0 (hE none) (hE (some x))
  have h3 := norm_map_matrix_mul_entry_le g (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hE0 hE0)) h2 (hE (some y))
  show ‖g (∑ z, (a none * a (some x) * a (some y)) z z)‖ ≤ _
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _z : β, (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) * (E * E) * E) := Finset.sum_le_sum fun z _ => h3 z z
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hEdef]; ring
variable {R' : Type} [CommRing R'] (f : R →+* R') {a : Option β → Matrix β β R}
theorem traceForm_map : (fT a).map f = fT fun i => (a i).map f := by
  ext x y
  show f (trace (a none * a (some x) * a (some y))) = trace ((a none).map f * (a (some x)).map f * (a (some y)).map f)
  rw [AddMonoidHom.map_trace f, Matrix.map_mul, Matrix.map_mul]
theorem powerMatrix_map (n) : (fP a n).map f = fP (fun i => (a i).map f) n := by
  ext x' x
  show f ((a (some x) ^ n) x' x) = ((a (some x)).map f ^ n) x' x
  rw [← Matrix.map_pow]; rfl
theorem FAlg.map (h : FAlg a) : FAlg fun i => (a i).map f where
  mul c i := by
    show (a c).map f * (a (some i)).map f = ∑ x, (a c).map f x i • (a (some x)).map f
    rw [← Matrix.map_mul, h.mul]
    ext x y
    simp [Matrix.sum_apply, map_sum]
  sym c i x := congrArg f (h.sym c i x)
  comm c c' := (h.comm c c').map f.mapMatrix
theorem FAlg.of_map (i : Function.Injective f) (h : FAlg fun i => (a i).map f) : FAlg a where
  mul c j := by
    apply Matrix.map_injective i
    show (a c * a (some j)).map f = (∑ x, a c x j • a (some x)).map f
    rw [Matrix.map_mul]
    refine (h.mul c j).trans ?_
    ext x y
    simp [Matrix.sum_apply, map_sum]
  sym c j x := i (h.sym c j x)
  comm c c' := by
    show a c * a c' = a c' * a c
    apply Matrix.map_injective i
    show (a c * a c').map f = (a c' * a c).map f
    rw [Matrix.map_mul, Matrix.map_mul]
    exact (h.comm c c').eq

end MumfordTateTateForms.LU
