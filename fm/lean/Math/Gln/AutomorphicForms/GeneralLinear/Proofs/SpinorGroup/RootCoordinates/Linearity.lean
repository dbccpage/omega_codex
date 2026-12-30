import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorRootCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

def up (x : RadicalRoot d n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j => if h : i < j then x ⟨(i, j), .inl h⟩ else 0

theorem sh_add (x y : RadicalRoot d n → R) : sh (x + y) = sh x + sh y := by
  funext i; unfold sh; split_ifs <;> simp

theorem sh_smul (c : R) (x : RadicalRoot d n → R) : sh (c • x) = c • sh x := by
  funext i; unfold sh; split_ifs <;> simp

theorem sk_add (x y : RadicalRoot d n → R) : sk (x + y) = sk x + sk y := by
  ext i j; simp only [sk, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp [add_comm]

theorem sk_smul (c : R) (x : RadicalRoot d n → R) : sk (c • x) = c • sk x := by
  ext i j; simp only [sk, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem sk_eq (x : RadicalRoot d n → R) : sk x = up x - (up x)ᵀ := by
  ext i j; simp only [sk, up, Matrix.sub_apply, transpose_apply, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, lt_asymm h]
  · simp
  · simp [h, lt_asymm h]

theorem sh_false (x : RadicalRoot d n → R) (hd : d = false) : sh x = 0 := by
  funext j; simp [sh, hd]

theorem sh_diag (x : RadicalRoot d n → R) (α : RadicalRoot d n) (h : α.1.1 = α.1.2) : sh x α.1.1 = x α := by
  obtain ⟨⟨a, b⟩, hα⟩ := α
  simp only at h ⊢
  subst h
  have hd : d = true := by
    rcases hα with h | h
    · exact absurd h (lt_irrefl _)
    · exact h.2
  simp [sh, hd]

theorem sk_off (x : RadicalRoot d n → R) (α : RadicalRoot d n) (h : α.1.1 ≠ α.1.2) : sk x α.1.1 α.1.2 = x α := by
  obtain ⟨⟨a, b⟩, hα⟩ := α
  simp only at h ⊢
  have hab : a < b := by
    rcases hα with h' | h'
    · exact h'
    · exact absurd h'.1 h
  simp [sk, hab]

theorem act_add (h : GL (Fin n) R) (x y : RadicalRoot d n → R) : act h (x + y) = act h x + act h y := by
  funext α; simp only [act, sh_add, sk_add, mulVec_add, Matrix.mul_add, Matrix.add_mul, Pi.add_apply]
  split_ifs <;> simp [Matrix.add_apply]

theorem act_smul (h : GL (Fin n) R) (c : R) (x : RadicalRoot d n → R) : act h (c • x) = c • act h x := by
  funext α; simp only [act, sh_smul, sk_smul, mulVec_smul, Matrix.mul_smul, Matrix.smul_mul, Pi.smul_apply]
  split_ifs <;> simp [Matrix.smul_apply]

theorem lin (h : GL (Fin n) R) : IsLinearMap R (act (d := d) h) := ⟨act_add h, act_smul h⟩

theorem sh_act (h : GL (Fin n) R) (x : RadicalRoot d n → R) : sh (act h x) = h.val *ᵥ sh x := by
  by_cases hd : d = true
  · funext i; simp [sh, hd, act]
  · have hd' : d = false := by simpa using hd
    rw [sh_false _ hd', sh_false _ hd', mulVec_zero]

theorem conj_skew (h : GL (Fin n) R) (x : RadicalRoot d n → R) :
    h.val * sk x * h.valᵀ = h.val * up x * h.valᵀ - (h.val * up x * h.valᵀ)ᵀ := by
  simp only [sk_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem sk_act (h : GL (Fin n) R) (x : RadicalRoot d n → R) : sk (act h x) = h.val * sk x * h.valᵀ := by
  have hoff : ∀ α : RadicalRoot d n, α.1.1 ≠ α.1.2 → act h x α = (h.val * sk x * h.valᵀ) α.1.1 α.1.2 :=
    fun α hα => by simp [act, hα]
  have hM := conj_skew h x
  set M := h.val * sk x * h.valᵀ with hMdef
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := hoff ⟨(i, j), .inl hij⟩ (ne_of_lt hij)
    simp only [sk, of_apply, dif_pos hij]; exact this
  · simp only [sk, of_apply, lt_irrefl, dif_neg, not_false_eq_true]; rw [hM, Matrix.sub_apply, transpose_apply, sub_self]
  · have := hoff ⟨(j, i), .inl hij⟩ (ne_of_lt hij)
    simp only [sk, of_apply, dif_neg (lt_asymm hij), dif_pos hij]; rw [this]; dsimp only
    rw [hM, Matrix.sub_apply, Matrix.sub_apply, transpose_apply, transpose_apply, neg_sub]

end GeneralLinearForms.Proofs₂.SpinorRootCoordinates
