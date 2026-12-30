import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open MvPolynomial

namespace ArtinGaloisProofs.rhogam

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

abbrev MatrixCoordinateIndex (K : Type) [Field K] (n : ℕ) : Type := (K →+* ℂ) × Fin n × Fin n

def ent (k : (K →+* ℂ) → GL (Fin n) ℂ) : MatrixCoordinateIndex K n → ℂ :=
  fun x => (k x.1 : Matrix (Fin n) (Fin n) ℂ) x.2.1 x.2.2

def DetProduct₃ (k : (K →+* ℂ) → GL (Fin n) ℂ) : ℂ := ∏ ι, (k ι : Matrix (Fin n) (Fin n) ℂ).det

def blk (ι : K →+* ℂ) : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixCoordinateIndex K n) ℂ) := Matrix.of fun a b => X (ι, a, b)

def DetProductPolynomial₂ : MvPolynomial (MatrixCoordinateIndex K n) ℂ := ∏ ι, (blk (n := n) ι).det

theorem eval_blk (z : MatrixCoordinateIndex K n → ℂ) (ι : K →+* ℂ) :
    (eval z).mapMatrix (blk (n := n) ι) = Matrix.of fun a b => z (ι, a, b) := by
  ext a b; simp [blk]

theorem eval_det_blk (z : MatrixCoordinateIndex K n → ℂ) (ι : K →+* ℂ) :
    eval z (blk (n := n) ι).det = (Matrix.of fun a b => z (ι, a, b)).det := by
  rw [RingHom.map_det, eval_blk]

theorem eval_Dp (z : MatrixCoordinateIndex K n → ℂ) :
    eval z (DetProductPolynomial₂ (K := K) (n := n)) = ∏ ι, (Matrix.of fun a b => z (ι, a, b)).det := by
  simp only [DetProductPolynomial₂, map_prod, eval_det_blk]

theorem of_ent (k : (K →+* ℂ) → GL (Fin n) ℂ) (ι : K →+* ℂ) :
    (Matrix.of fun a b => ent k (ι, a, b)) = (k ι : Matrix (Fin n) (Fin n) ℂ) := by
  ext a b; rfl

theorem eval_Dp_ent (k : (K →+* ℂ) → GL (Fin n) ℂ) : eval (ent k) (DetProductPolynomial₂ (K := K) (n := n)) = DetProduct₃ k := by
  rw [eval_Dp]; simp only [of_ent]; rfl

theorem det_ne (g : GL (Fin n) ℂ) : (g : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem detProduct_ne_zero (k : (K →+* ℂ) → GL (Fin n) ℂ) : DetProduct₃ k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun ι _ => det_ne (k ι)

def IsRegularOnGLProduct (f : ((K →+* ℂ) → GL (Fin n) ℂ) → ℂ) : Prop :=
  ∃ (P : MvPolynomial (MatrixCoordinateIndex K n) ℂ) (m : ℕ), ∀ k, f k = eval (ent k) P / DetProduct₃ k ^ m

theorem isRegularOnGLProduct_congr {f g : ((K →+* ℂ) → GL (Fin n) ℂ) → ℂ} (hf : IsRegularOnGLProduct f) (h : ∀ k, g k = f k) : IsRegularOnGLProduct g := by
  obtain ⟨P, m, hP⟩ := hf
  exact ⟨P, m, fun k => by rw [h, hP]⟩

theorem isRegularOnGLProduct_eval_entries (P : MvPolynomial (MatrixCoordinateIndex K n) ℂ) : IsRegularOnGLProduct (fun k => eval (ent k) P) :=
  ⟨P, 0, fun k => by simp⟩

theorem isRegularOnGLProduct_const (c : ℂ) : IsRegularOnGLProduct (K := K) (n := n) (fun _ => c) := ⟨C c, 0, fun k => by simp⟩

theorem isRegularOnGLProduct_add {f g : ((K →+* ℂ) → GL (Fin n) ℂ) → ℂ} (hf : IsRegularOnGLProduct f) (hg : IsRegularOnGLProduct g) :
    IsRegularOnGLProduct (fun k => f k + g k) := by
  obtain ⟨P, m, hP⟩ := hf
  obtain ⟨Q, l, hQ⟩ := hg
  refine ⟨P * DetProductPolynomial₂ ^ l + Q * DetProductPolynomial₂ ^ m, m + l, fun k => ?_⟩
  have h := detProduct_ne_zero k
  show f k + g k = _
  rw [hP, hQ, map_add, map_mul, map_mul, map_pow, map_pow, eval_Dp_ent]
  field_simp
  ring

theorem isRegularOnGLProduct_sub {f g : ((K →+* ℂ) → GL (Fin n) ℂ) → ℂ} (hf : IsRegularOnGLProduct f) (hg : IsRegularOnGLProduct g) :
    IsRegularOnGLProduct (fun k => f k - g k) := by
  obtain ⟨P, m, hP⟩ := hf
  obtain ⟨Q, l, hQ⟩ := hg
  refine ⟨P * DetProductPolynomial₂ ^ l - Q * DetProductPolynomial₂ ^ m, m + l, fun k => ?_⟩
  have h := detProduct_ne_zero k
  show f k - g k = _
  rw [hP, hQ, map_sub, map_mul, map_mul, map_pow, map_pow, eval_Dp_ent]
  field_simp
  ring

theorem isRegularOnGLProduct_mul {f g : ((K →+* ℂ) → GL (Fin n) ℂ) → ℂ} (hf : IsRegularOnGLProduct f) (hg : IsRegularOnGLProduct g) :
    IsRegularOnGLProduct (fun k => f k * g k) := by
  obtain ⟨P, m, hP⟩ := hf
  obtain ⟨Q, l, hQ⟩ := hg
  exact ⟨P * Q, m + l, fun k => by show f k * g k = _; rw [hP, hQ, map_mul, pow_add, div_mul_div_comm]⟩

theorem isRegularOnGLProduct_entry (x : MatrixCoordinateIndex K n) : IsRegularOnGLProduct (fun k : (K →+* ℂ) → GL (Fin n) ℂ => ent k x) :=
  ⟨X x, 0, fun k => by simp⟩

theorem isRegularOnGLProduct_eval {τ : Type} (g : τ → ((K →+* ℂ) → GL (Fin n) ℂ) → ℂ) (hg : ∀ t, IsRegularOnGLProduct (g t))
    (P : MvPolynomial τ ℂ) : IsRegularOnGLProduct (fun k => eval (fun t => g t k) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using isRegularOnGLProduct_const c
  | add p q hp hq => simpa only [map_add] using isRegularOnGLProduct_add hp hq
  | mul_X p t hp => simpa only [map_mul, eval_X] using isRegularOnGLProduct_mul hp (hg t)

theorem isRegularOnGLProduct_inv_det (ι : K →+* ℂ) : IsRegularOnGLProduct (K := K) (n := n) (fun k => ((k ι : Matrix (Fin n) (Fin n) ℂ).det)⁻¹) := by
  refine ⟨∏ ι' ∈ Finset.univ.erase ι, (blk ι').det, 1, fun k => ?_⟩
  rw [map_prod, pow_one]
  simp only [eval_det_blk, of_ent]
  rw [DetProduct₃, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ι)]
  have h1 := det_ne (k ι)
  have h2 : ∏ ι' ∈ Finset.univ.erase ι, (k ι' : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => det_ne _
  field_simp

theorem inv_entry (g : GL (Fin n) ℂ) (a b : Fin n) :
    ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a b =
      ((g : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ * (g : Matrix (Fin n) (Fin n) ℂ).adjugate a b := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

theorem eval_adj (k : (K →+* ℂ) → GL (Fin n) ℂ) (ι : K →+* ℂ) (a b : Fin n) :
    eval (ent k) ((blk ι).adjugate a b) = (k ι : Matrix (Fin n) (Fin n) ℂ).adjugate a b := by
  have h := RingHom.map_adjugate (eval (ent k)) (blk (n := n) ι)
  rw [eval_blk, of_ent] at h
  rw [← h]; rfl

theorem isRegularOnGLProduct_inv_entry (x : MatrixCoordinateIndex K n) :
    IsRegularOnGLProduct (fun k : (K →+* ℂ) → GL (Fin n) ℂ => (((k x.1)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) x.2.1 x.2.2) :=
  isRegularOnGLProduct_congr (isRegularOnGLProduct_mul (isRegularOnGLProduct_inv_det x.1) (isRegularOnGLProduct_eval_entries ((blk x.1).adjugate x.2.1 x.2.2))) fun k => by
    rw [inv_entry, eval_adj]

theorem detProduct_inv (k : (K →+* ℂ) → GL (Fin n) ℂ) : DetProduct₃ k⁻¹ = (DetProduct₃ k)⁻¹ := by
  simp only [DetProduct₃, Pi.inv_apply, Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    Finset.prod_inv_distrib]

theorem isRegularOnGLProduct_comp_eval_div_detProduct_pow (Ψ : ((K →+* ℂ) → GL (Fin n) ℂ) → ((K →+* ℂ) → GL (Fin n) ℂ))
    (h1 : ∀ x, IsRegularOnGLProduct (fun k => ent (Ψ k) x)) (h2 : ∀ x, IsRegularOnGLProduct (fun k => ent (Ψ k)⁻¹ x))
    (P : MvPolynomial (MatrixCoordinateIndex K n) ℂ) (m : ℕ) : IsRegularOnGLProduct (fun k => eval (ent (Ψ k)) P / DetProduct₃ (Ψ k) ^ m) := by
  have a1 := isRegularOnGLProduct_eval (fun x k => ent (Ψ k) x) h1 P
  have a2 := isRegularOnGLProduct_eval (fun x k => ent (Ψ k)⁻¹ x) h2 (DetProductPolynomial₂ ^ m)
  refine isRegularOnGLProduct_congr (isRegularOnGLProduct_mul a1 a2) fun k => ?_
  simp only [map_pow]
  rw [eval_Dp_ent, detProduct_inv, inv_pow, div_eq_mul_inv]

end ArtinGaloisProofs.rhogam
