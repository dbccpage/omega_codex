import Mathlib
namespace ArtinSoluble.R.Divides
open Matrix
variable {A B n ι K K' : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  [Fintype K] [Fintype K'] {a : Matrix ι n A} {b : Matrix K ι A} {c : Matrix K' ι A}

variable (a b c) in
def SplitKer : Prop := ∃ (r : Matrix n ι A) (σ : Matrix ι K A) (τ : Matrix ι K' A), r * a = 1 ∧ a * r + σ * b + τ * c = 1

theorem SplitKer.map (h : SplitKer a b c) (f : A →+* B) : SplitKer (a.map f) (b.map f) (c.map f) := by
  obtain ⟨r, σ, τ, h1, h2⟩ := h
  refine ⟨r.map f, σ.map f, τ.map f, ?_⟩
  simp only [← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h1, h2]
  simp

theorem SplitKer.of_map (f : A →+* B) [IsLocalHom f] (hf : Function.Surjective f) (hb : b * a = 0) (hc : c * a = 0)
    (h : SplitKer (a.map f) (b.map f) (c.map f)) : SplitKer a b c := by
  have lift : ∀ {i j : Type} (X : Matrix i j B), ∃ Y : Matrix i j A, Y.map f = X := fun X =>
    ⟨X.map (Function.surjInv hf), by ext; simp [Function.surjInv_eq]⟩
  have inv : ∀ {i : Type} [Fintype i] [DecidableEq i] {X : Matrix i i A}, X.map f = 1 → ∃ Y, Y * X = 1 := fun h =>
    ((isUnit_iff_isUnit_det _).2 (.of_map f _ (by simp [f.map_det, h]))).exists_left_inv
  obtain ⟨r, σ, τ, h1, h2⟩ := h
  obtain ⟨r, rfl⟩ := lift r
  obtain ⟨σ, rfl⟩ := lift σ
  obtain ⟨τ, rfl⟩ := lift τ
  simp only [← Matrix.map_mul, ← Matrix.map_add _ (map_add f)] at h1 h2
  obtain ⟨V, hV⟩ := inv h1
  obtain ⟨U, hU⟩ := inv h2
  have h3 : (a * r + σ * b + τ * c) * a = a * (r * a) := by simp [Matrix.add_mul, Matrix.mul_assoc, hb, hc]
  have h4 : a * V = U * a := by
    conv_lhs => rw [← Matrix.one_mul a, ← hU, Matrix.mul_assoc U, h3, ← Matrix.mul_assoc U, Matrix.mul_assoc,
      mul_eq_one_comm.1 hV, Matrix.mul_one]
  refine ⟨V * r, U * σ, U * τ, by rwa [Matrix.mul_assoc], ?_⟩
  simpa only [Matrix.mul_add, ← Matrix.mul_assoc, h4] using hU

theorem SplitKer.of_exact (hb : b * a = 0) (hc : c * a = 0) (j : Matrix ι K' A) (hj : c * (j * c) = c)
    (inj : ∀ x, a *ᵥ x = 0 → x = 0) (mid : ∀ y, b *ᵥ y = 0 → c *ᵥ y = 0 → ∃ x, a *ᵥ x = y)
    (surj : ∀ z, ∃ y, c *ᵥ y = 0 ∧ b *ᵥ y = z) : SplitKer a b c := by
  classical
  obtain ⟨σ, h1, h2⟩ : ∃ σ : Matrix ι K A, c * σ = 0 ∧ b * σ = 1 := by
    choose y h1 h2 using fun k => surj fun i => (1 : Matrix K K A) i k
    exact ⟨.of fun i k => y k i, funext₂ fun i k => congrFun (h1 k) i, funext₂ fun i k => congrFun (h2 k) i⟩
  have h3 : ∀ P : Matrix ι ι A, b * P = 0 → c * P = 0 → ∃ r : Matrix n ι A, a * r = P := fun P h h' => by
    choose x hx using fun k => mid (fun i => P i k) (funext fun i => congrFun₂ h i k) (funext fun i => congrFun₂ h' i k)
    exact ⟨.of fun i k => x k i, funext₂ fun i k => congrFun (hx k) i⟩
  obtain ⟨r, hr⟩ := h3 ((1 - σ * b) * (1 - j * c))
    (by rw [← Matrix.mul_assoc, Matrix.mul_sub b, ← Matrix.mul_assoc b, h2]; simp)
    (by rw [← Matrix.mul_assoc, Matrix.mul_sub c, ← Matrix.mul_assoc c, h1]; simp [Matrix.mul_sub, hj])
  refine ⟨r, σ, (1 - σ * b) * j, ?_, by rw [hr, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel⟩
  have h4 : a * (r * a - 1) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hr]
    simp [Matrix.sub_mul, Matrix.mul_assoc, hb, hc]
  exact sub_eq_zero.1 (funext₂ fun i k => congrFun (inj (fun i => (r * a - 1 : Matrix n n A) i k)
    (funext fun i => congrFun₂ h4 i k)) i)

end ArtinSoluble.R.Divides
