import Gln.Functoriality.Statements.CentreFiniteness.Defs
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.C
open AutomorphicRepresentation
section alg
variable {B : Type} [Ring B] [Algebra ℂ B] {ι : Type} (e : ι → B)
abbrev GeneratorSpan : Submodule ℂ B := Submodule.span ℂ (Set.range e)
theorem low_of {k d : ℕ} (h : k < d) : GeneratorSpan e ^ k ≤ Low e d := le_iSup₂_of_le k h le_rfl
theorem low_eq (d : ℕ) : Low e d = ⨆ k, ⨆ _ : k < d, GeneratorSpan e ^ k := rfl
theorem low_mul_pow (i j : ℕ) : Low e i * GeneratorSpan e ^ j ≤ Low e (i + j) := by
  rw [low_eq e i, Submodule.iSup_mul]
  refine iSup_le fun k => ?_
  rw [Submodule.iSup_mul]
  refine iSup_le fun hk => ?_
  rw [← pow_add]
  exact low_of e (by omega)
theorem pow_mul_low (i j : ℕ) : GeneratorSpan e ^ i * Low e j ≤ Low e (i + j) := by
  rw [low_eq e j, Submodule.mul_iSup]
  refine iSup_le fun k => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hk => ?_
  rw [← pow_add]
  exact low_of e (by omega)
theorem low_mul_low (i j : ℕ) : Low e i * Low e j ≤ Low e (i + j) := by
  rw [low_eq e j, Submodule.mul_iSup]
  refine iSup_le fun k => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hk => ?_
  exact (low_mul_pow e i k).trans (iSup₂_le fun l hl => low_of e (by omega))
theorem fst_mem {d : ℕ} {b : B} {p : MvPolynomial ι ℂ} (h : (b, p) ∈ GeneratorSymbolSpan e ^ d) : b ∈ GeneratorSpan e ^ d := by
  have h1 := Submodule.mem_map_of_mem (f := (AlgHom.fst ℂ B (MvPolynomial ι ℂ)).toLinearMap) h
  rw [Submodule.map_pow] at h1
  have h2 : Submodule.map (AlgHom.fst ℂ B (MvPolynomial ι ℂ)).toLinearMap (GeneratorSymbolSpan e) = GeneratorSpan e := by
    rw [GeneratorSymbolSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [h2] at h1
  exact h1
theorem symbol_zero₂ (d : ℕ) : HasSymbol₂ e d 0 0 :=
  ⟨0, (GeneratorSymbolSpan e ^ d).zero_mem, by rw [sub_zero]; exact (Low e d).zero_mem⟩
theorem symbol_add {d : ℕ} {b c : B} {p q : MvPolynomial ι ℂ} (h : HasSymbol₂ e d b p) (k : HasSymbol₂ e d c q) :
    HasSymbol₂ e d (b + c) (p + q) := by
  obtain ⟨b', h1, h2⟩ := h
  obtain ⟨c', k1, k2⟩ := k
  refine ⟨b' + c', (GeneratorSymbolSpan e ^ d).add_mem h1 k1, ?_⟩
  rw [add_sub_add_comm]
  exact (Low e d).add_mem h2 k2
theorem symbol_sum {α : Type} {d : ℕ} (s : Finset α) (f : α → B) (g : α → MvPolynomial ι ℂ)
    (h : ∀ x ∈ s, HasSymbol₂ e d (f x) (g x)) : HasSymbol₂ e d (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  induction s using Finset.induction_on with
  | empty => simpa using symbol_zero₂ e d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact symbol_add e (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
theorem symbol_zsmul {d : ℕ} {b : B} {p : MvPolynomial ι ℂ} (c : ℤ) (h : HasSymbol₂ e d b p) :
    HasSymbol₂ e d (c • b) (c • p) := by
  obtain ⟨b', h1, h2⟩ := h
  refine ⟨c • b', (GeneratorSymbolSpan e ^ d).toAddSubgroup.zsmul_mem h1 c, ?_⟩
  rw [← smul_sub]
  exact (Low e d).toAddSubgroup.zsmul_mem h2 c
theorem symbol_mul₂ {i j : ℕ} {b c : B} {p q : MvPolynomial ι ℂ} (h : HasSymbol₂ e i b p) (k : HasSymbol₂ e j c q) :
    HasSymbol₂ e (i + j) (b * c) (p * q) := by
  obtain ⟨b', h1, h2⟩ := h
  obtain ⟨c', k1, k2⟩ := k
  refine ⟨b' * c', ?_, ?_⟩
  · rw [pow_add]
    exact Submodule.mul_mem_mul h1 k1
  · have e1 : b * c - b' * c' = b' * (c - c') + (b - b') * c' + (b - b') * (c - c') := by
      noncomm_ring
    rw [e1]
    exact (Low e _).add_mem ((Low e _).add_mem
      (pow_mul_low e i j (Submodule.mul_mem_mul (fst_mem e h1) k2))
      (low_mul_pow e i j (Submodule.mul_mem_mul h2 (fst_mem e k1))))
      (low_mul_low e i j (Submodule.mul_mem_mul h2 k2))
theorem symbol_one₃ : HasSymbol₂ e 0 1 1 :=
  ⟨1, by rw [pow_zero]; exact Submodule.one_le.1 le_rfl, by rw [sub_self]; exact (Low e 0).zero_mem⟩
theorem symbol_generator (i : ι) : HasSymbol₂ e 1 (e i) (X i) :=
  ⟨e i, by rw [pow_one]; exact Submodule.subset_span ⟨i, rfl⟩,
    by rw [sub_self]; exact (Low e 1).zero_mem⟩
theorem symbol_generator_add_algebraMap (i : ι) (s : ℂ) : HasSymbol₂ e 1 (e i + algebraMap ℂ B s) (X i) :=
  ⟨e i, by rw [pow_one]; exact Submodule.subset_span ⟨i, rfl⟩, by
    rw [add_sub_cancel_left]
    refine low_of e (k := 0) (by omega) ?_
    rw [pow_zero]
    exact Submodule.algebraMap_mem s⟩
def PS (m : ℕ) (P : Polynomial B) (Q : Polynomial (MvPolynomial ι ℂ)) : Prop :=
  ∀ j, (m < j → P.coeff j = 0 ∧ Q.coeff j = 0) ∧ (j ≤ m → HasSymbol₂ e (m - j) (P.coeff j) (Q.coeff j))
theorem ps_one : PS e 0 1 1 := by
  intro j
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Polynomial.coeff_one, Polynomial.coeff_one, if_neg (by omega), if_neg (by omega)]
    exact ⟨rfl, rfl⟩
  · obtain rfl : j = 0 := by omega
    rw [Polynomial.coeff_one_zero, Polynomial.coeff_one_zero]
    exact symbol_one₃ e
theorem ps_sum {α : Type} {m : ℕ} (s : Finset α) (f : α → Polynomial B)
    (g : α → Polynomial (MvPolynomial ι ℂ)) (h : ∀ x ∈ s, PS e m (f x) (g x)) :
    PS e m (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  intro j
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine ⟨fun hj => ⟨Finset.sum_eq_zero fun x hx => ((h x hx j).1 hj).1,
    Finset.sum_eq_zero fun x hx => ((h x hx j).1 hj).2⟩,
    fun hj => symbol_sum e s _ _ fun x hx => (h x hx j).2 hj⟩
theorem ps_zsmul {m : ℕ} {P : Polynomial B} {Q : Polynomial (MvPolynomial ι ℂ)} (c : ℤ)
    (h : PS e m P Q) : PS e m (c • P) (c • Q) := by
  intro j
  rw [Polynomial.coeff_smul, Polynomial.coeff_smul]
  refine ⟨fun hj => ?_, fun hj => symbol_zsmul e c ((h j).2 hj)⟩
  rw [((h j).1 hj).1, ((h j).1 hj).2, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩
theorem ps_mul {a b : ℕ} {P P' : Polynomial B} {Q Q' : Polynomial (MvPolynomial ι ℂ)}
    (h : PS e a P Q) (k : PS e b P' Q') : PS e (a + b) (P * P') (Q * Q') := by
  intro j
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine ⟨fun hj => ⟨Finset.sum_eq_zero fun x hx => ?_, Finset.sum_eq_zero fun x hx => ?_⟩, fun hj => ?_⟩
  · have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rcases (by omega : a < x.1 ∨ b < x.2) with l | l
    · rw [((h _).1 l).1, zero_mul]
    · rw [((k _).1 l).1, mul_zero]
  · have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rcases (by omega : a < x.1 ∨ b < x.2) with l | l
    · rw [((h _).1 l).2, zero_mul]
    · rw [((k _).1 l).2, mul_zero]
  · refine symbol_sum e _ _ _ fun x hx => ?_
    have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases h1 : x.1 ≤ a
    · by_cases h2 : x.2 ≤ b
      · have := symbol_mul₂ e ((h x.1).2 h1) ((k x.2).2 h2)
        rwa [show a - x.1 + (b - x.2) = a + b - j by omega] at this
      · have l : b < x.2 := by omega
        rw [((k _).1 l).1, ((k _).1 l).2, mul_zero, mul_zero]
        exact symbol_zero₂ e _
    · have l : a < x.1 := by omega
      rw [((h _).1 l).1, ((h _).1 l).2, zero_mul, zero_mul]
      exact symbol_zero₂ e _
theorem ps_list {α : Type} (f : α → Polynomial B) (g : α → Polynomial (MvPolynomial ι ℂ))
    (h : ∀ a, PS e 1 (f a) (g a)) (l : List α) : PS e l.length (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => simpa using ps_one e
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [add_comm]
    exact ps_mul e (h a) ih
theorem ps_const (i : ι) : PS e 1 (Polynomial.C (e i)) (Polynomial.C (X i)) := by
  intro j
  rcases j with _ | _ | j
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    simpa using symbol_generator e i
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    simpa [Polynomial.coeff_C] using symbol_zero₂ e 0
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    simp
theorem ps_lin (i : ι) (s : ℂ) : PS e 1 (Polynomial.C (e i) + (Polynomial.X + Polynomial.C (algebraMap ℂ B s)))
    (Polynomial.C (X i) + Polynomial.X) := by
  intro j
  rcases j with _ | _ | j
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    simpa using symbol_generator_add_algebraMap e i s
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    simpa [Polynomial.coeff_C, Polynomial.coeff_X] using symbol_one₃ e
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    simp [Polynomial.coeff_X]
end alg
section mat
variable {B : Type} [Ring B] [Algebra ℂ B] {T : Type} {n : ℕ}
theorem cm_apply {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    charmatrix (-M) i j = Polynomial.C (M i j) + if i = j then Polynomial.X else 0 := by
  rw [charmatrix_apply, Matrix.diagonal_apply, Matrix.neg_apply, map_neg, sub_neg_eq_add, add_comm]
theorem ps_fac (E : T → Fin n → Fin n → B) (τ : T) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    PS (unc E) 1 (Cen.fac (E τ) σ b)
      (charmatrix (-(Matrix.of fun a b : Fin n => (X (τ, a, b) : MvPolynomial (MatrixTupleIndex T n) ℂ))) (σ b) b) := by
  rw [cm_apply, Cen.fac]
  by_cases h : σ b = b
  · rw [if_pos h, if_pos h]
    exact ps_lin (unc E) (τ, σ b, b) _
  · rw [if_neg h, if_neg h, add_zero, add_zero]
    exact ps_const (unc E) (τ, σ b, b)
end mat
end AutomorphicRepComparison.Z.C
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation
theorem z3c : Z3c := by
  intro B _ _ T n E τ k hk
  have h : C.PS (unc E) n (Cen.capelliPolynomial (E τ))
      (-(Matrix.of fun a b : Fin n => (X (τ, a, b) : MvPolynomial (MatrixTupleIndex T n) ℂ))).charpoly := by
    rw [Cen.capelliPolynomial, Matrix.charpoly, Matrix.det_apply]
    refine C.ps_sum _ _ _ _ fun σ _ => ?_
    have := C.ps_list (unc E) (Cen.fac (E τ) σ) _ (C.ps_fac E τ σ) (List.finRange n)
    rw [List.length_finRange] at this
    rw [Fin.prod_univ_def, Units.smul_def]
    exact C.ps_zsmul _ _ this
  have := (h (n - k)).2 (by omega)
  rwa [show n - (n - k) = k by omega] at this
end AutomorphicRepComparison.Z
