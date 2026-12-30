import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Basic
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Bott
open Matrix unitInterval
open scoped Kronecker
variable {X Y m n k l : Type} [TopologicalSpace X] [TopologicalSpace Y]

@[fun_prop] theorem cont_fromRows {a : X → Matrix m k ℂ} {b : X → Matrix n k ℂ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => fromRows (a x) (b x) := continuous_matrix (by rintro (i | i) j; exacts [ha.matrix_elem i j, hb.matrix_elem i j])
@[fun_prop] theorem cont_fromCols {a : X → Matrix k m ℂ} {b : X → Matrix k n ℂ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => fromCols (a x) (b x) := continuous_matrix (by rintro i (j | j); exacts [ha.matrix_elem i j, hb.matrix_elem i j])

def mat {a : X → Matrix m n ℂ} (h : Continuous a) : Matrix m n C(X, ℂ) := of fun i j => ⟨fun x => a x i j, h.matrix_elem i j⟩
@[simp] theorem mat_apply {a : X → Matrix m n ℂ} (h : Continuous a) (i j x) : mat h i j x = a x i j := rfl
theorem exists_mat (A : Matrix m n C(X, ℂ)) : ∃ (a : X → Matrix m n ℂ) (h : Continuous a), mat h = A :=
  ⟨fun x => of fun i j => A i j x, continuous_matrix fun i j => (A i j).2, rfl⟩
theorem mat_mul [Fintype n] {a : X → Matrix m n ℂ} {b : X → Matrix n k ℂ} {c : X → Matrix m k ℂ} {ha : Continuous a} {hb : Continuous b}
    {hc : Continuous c} : mat ha * mat hb = mat hc ↔ ∀ x, a x * b x = c x := by
  simp only [← Matrix.ext_iff, ContinuousMap.ext_iff, Matrix.mul_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply, mat_apply]
  exact ⟨fun h x i j => h i j x, fun h i j x => h x i j⟩

variable [Fintype m] [Fintype n] {e : X → Matrix m m ℂ} {f : X → Matrix n n ℂ}
structure IsIdempotentFamily (e : X → Matrix m m ℂ) : Prop where
  cont : Continuous e
  idem : ∀ x, e x * e x = e x

open Classical in
def kc (e : X → Matrix m m ℂ) : K X := if h : IsIdempotentFamily e then cls (mat h.1) (mat_mul.2 h.2) else 0
theorem IsIdempotentFamily.kc_eq_cls_mat (h : IsIdempotentFamily e) : kc e = cls (mat h.1) (mat_mul.2 h.2) := dif_pos h
theorem IsIdempotentFamily.comp (h : IsIdempotentFamily e) (g : C(Y, X)) : IsIdempotentFamily fun y => e (g y) := ⟨h.1.comp g.2, fun _ => h.2 _⟩
theorem IsIdempotentFamily.pull (h : IsIdempotentFamily e) (g : C(Y, X)) : pull g (kc e) = kc fun y => e (g y) := by
  rw [h.kc_eq_cls_mat, (h.comp g).kc_eq_cls_mat]; exact map_cls _ _
theorem IsIdempotentFamily.kc_eq_of_mul_eq (he : IsIdempotentFamily e) (hf : IsIdempotentFamily f) (a : X → Matrix m n ℂ) (b : X → Matrix n m ℂ) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x, a x * b x = e x) (h' : ∀ x, b x * a x = f x) : kc e = kc f := by
  rw [he.kc_eq_cls_mat, hf.kc_eq_cls_mat]; exact cls_eq _ _ (mat ha) (mat hb) (mat_mul.2 h) (mat_mul.2 h')
theorem IsIdempotentFamily.sum (he : IsIdempotentFamily e) (hf : IsIdempotentFamily f) : IsIdempotentFamily fun x => fromBlocks (e x) 0 0 (f x) :=
  ⟨by have := he.1; have := hf.1; fun_prop, by simp [fromBlocks_multiply, he.2, hf.2]⟩
theorem IsIdempotentFamily.mat_sum (he : IsIdempotentFamily e) (hf : IsIdempotentFamily f) : mat (he.sum hf).1 = fromBlocks (mat he.1) 0 0 (mat hf.1) := by ext (i | i) (j | j) x <;> rfl
theorem IsIdempotentFamily.kc_fromBlocks (he : IsIdempotentFamily e) (hf : IsIdempotentFamily f) : (kc fun x => fromBlocks (e x) 0 0 (f x)) = kc e + kc f := by
  simp only [he.kc_eq_cls_mat, hf.kc_eq_cls_mat, (he.sum hf).kc_eq_cls_mat, he.mat_sum hf]; exact cls_fromBlocks ..
theorem IsIdempotentFamily.kron (he : IsIdempotentFamily e) (hf : IsIdempotentFamily f) : IsIdempotentFamily fun x => e x ⊗ₖ f x :=
  ⟨continuous_matrix fun _ _ => (he.1.matrix_elem _ _).mul (hf.1.matrix_elem _ _), by simp [← mul_kronecker_mul, he.2, hf.2]⟩
theorem IsIdempotentFamily.kc_kronecker_eq_mul (he : IsIdempotentFamily e) (hf : IsIdempotentFamily f) : (kc fun x => e x ⊗ₖ f x) = kc e * kc f := by
  rw [he.kc_eq_cls_mat, hf.kc_eq_cls_mat, (he.kron hf).kc_eq_cls_mat]; exact cls_kronecker (e := mat he.1) (f := mat hf.1) ..
variable (X n) in
theorem isIdempotentFamily_zero : IsIdempotentFamily fun _ : X => (0 : Matrix n n ℂ) := ⟨continuous_const, by simp⟩
@[simp] theorem kc_const_zero : (kc fun _ : X => (0 : Matrix n n ℂ)) = 0 := by
  have h := isIdempotentFamily_zero X n
  have := (h.sum h).kc_eq_of_mul_eq h 0 0 continuous_const continuous_const (by simp) (by simp)
  rwa [h.kc_fromBlocks h, add_eq_left] at this
variable (X n) in
theorem isIdempotentFamily_one [DecidableEq n] : IsIdempotentFamily fun _ : X => (1 : Matrix n n ℂ) := ⟨continuous_const, by simp⟩
theorem mat_one [DecidableEq n] : mat (isIdempotentFamily_one X n).1 = 1 := by ext i j x; rw [mat_apply, one_apply, one_apply]; split_ifs <;> rfl
@[simp] theorem kc_one_eq_card [DecidableEq n] : (kc fun _ : X => (1 : Matrix n n ℂ)) = Fintype.card n := by
  simp only [(isIdempotentFamily_one X n).kc_eq_cls_mat, mat_one]; exact cls_one
theorem IsIdempotentFamily.compl [DecidableEq n] (h : IsIdempotentFamily f) : IsIdempotentFamily fun x => 1 - f x := ⟨continuous_const.sub h.1, by simp [mul_sub, sub_mul, h.2]⟩
theorem IsIdempotentFamily.kc_one_sub [DecidableEq n] (h : IsIdempotentFamily f) : (kc fun x => 1 - f x) = Fintype.card n - kc f := by
  have := h.1
  rw [eq_sub_iff_add_eq, ← h.compl.kc_fromBlocks h, ← kc_one_eq_card]
  refine (h.compl.sum h).kc_eq_of_mul_eq (isIdempotentFamily_one X n) (fun x => fromRows (1 - f x) (f x)) (fun x => fromCols (1 - f x) (f x)) (by fun_prop) (by fun_prop)
    (fun x => ?_) fun x => ?_
  · rw [fromRows_mul_fromCols]; simp [mul_sub, sub_mul, h.2]
  · rw [fromCols_mul_fromRows]; simp [mul_sub, sub_mul, h.2]
theorem exists_eq_kc_sub_natCast (ξ : K X) : ∃ (n m : ℕ) (e : X → Matrix (Fin n) (Fin n) ℂ), IsIdempotentFamily e ∧ ξ = kc e - m := by
  obtain ⟨⟨n, E, i⟩, m, rfl⟩ := exists_cls ξ
  obtain ⟨e, h, rfl⟩ := exists_mat E
  have : IsIdempotentFamily e := ⟨h, mat_mul.1 i⟩
  exact ⟨n, m, e, this, by rw [this.kc_eq_cls_mat]⟩
theorem IsIdempotentFamily.stable (he : IsIdempotentFamily e) (hf : IsIdempotentFamily f) (h : kc e = kc f) : ∃ (k : ℕ) (a : X → Matrix (m ⊕ Fin k) (n ⊕ Fin k) ℂ)
    (b : X → Matrix (n ⊕ Fin k) (m ⊕ Fin k) ℂ), Continuous a ∧ Continuous b ∧ (∀ x, a x * b x = fromBlocks (e x) 0 0 1) ∧
    ∀ x, b x * a x = fromBlocks (f x) 0 0 1 := by
  rw [he.kc_eq_cls_mat, hf.kc_eq_cls_mat] at h
  obtain ⟨k, A, B, h, h'⟩ := stable_of_cls_eq _ _ h
  obtain ⟨a, ha, rfl⟩ := exists_mat A
  obtain ⟨b, hb, rfl⟩ := exists_mat B
  rw [← mat_one, ← IsIdempotentFamily.mat_sum ‹_› (isIdempotentFamily_one X _), mat_mul] at h'
  rw [← mat_one, ← he.mat_sum (isIdempotentFamily_one X _), mat_mul] at h
  exact ⟨k, a, b, ha, hb, h, h'⟩
theorem pull_ends [CompactSpace X] (ξ : K (I × X)) :
    pull ⟨fun x : X => (0, x), by fun_prop⟩ ξ = pull ⟨fun x : X => (1, x), by fun_prop⟩ ξ :=
  RingHom.congr_fun (pull_homotopic ⟨⟨.id _, fun _ => rfl, fun _ => rfl⟩⟩) ξ
variable (n) in
theorem isIdempotentFamily_hopf : IsIdempotentFamily fun e : ComplexProjectiveSpace n => e.1 := ⟨continuous_subtype_val, fun e => e.2.1⟩
theorem hopf_eq : hopf n = kc fun e : ComplexProjectiveSpace n => e.1 := (isIdempotentFamily_hopf n).kc_eq_cls_mat.symm
end ArtinAllFields.ComplexKTheory.Bott
