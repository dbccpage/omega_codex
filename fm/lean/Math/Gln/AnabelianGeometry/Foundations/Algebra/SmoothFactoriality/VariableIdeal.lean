import Mathlib

noncomputable section
open Classical MvPolynomial

namespace PadicSections.G.FunctionFieldLanglands.AugmentationIdealMembership

variable {k : Type} [Field k] {d : ℕ}

def J (k : Type) [Field k] (d : ℕ) : Ideal (MvPolynomial (Fin (d + 1)) k) :=
  Ideal.span (Set.range fun i : Fin d => (X i.succ : MvPolynomial (Fin (d + 1)) k))

def ε (k : Type) [Field k] (d : ℕ) : MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  aeval (Fin.cases (X 0) (fun _ => 0))

theorem sub_ε_mem (a : MvPolynomial (Fin (d + 1)) k) : a - ε k d a ∈ J k d := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [ε]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have e1 : p * X i - ε k d (p * X i) = (p - ε k d p) * X i + ε k d p * (X i - ε k d (X i)) := by
      rw [map_mul]; ring
    rw [e1]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    cases i using Fin.cases with
    | zero => simp [ε]
    | succ j =>
      simp only [ε, aeval_X, Fin.cases_succ, sub_zero]
      exact Ideal.subset_span ⟨j, rfl⟩

theorem ε_eq (a : MvPolynomial (Fin (d + 1)) k) :
    ε k d a = Polynomial.aeval (X 0 : MvPolynomial (Fin (d + 1)) k)
      ((finSuccEquiv k d a).map (eval (0 : Fin d → k))) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [ε, finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, hp, hq, map_add, Polynomial.map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, hp, map_mul, Polynomial.map_mul, map_mul]
    congr 1
    cases i using Fin.cases with
    | zero => simp [ε, finSuccEquiv_X_zero]
    | succ j => simp [ε, finSuccEquiv_X_succ]

theorem ε_mem (I : Ideal (MvPolynomial (Fin (d + 1)) k)) (a : MvPolynomial (Fin (d + 1)) k)
    (ha : a ∈ I) : ε k d a ∈ I ⊔ J k d := by
  have : ε k d a = a - (a - ε k d a) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left ha) (Ideal.mem_sup_right (sub_ε_mem a))

theorem X_zero_mem_sup (I : Ideal (MvPolynomial (Fin (d + 1)) k)) (F G : MvPolynomial (Fin (d + 1)) k)
    (hF : F ∈ I) (hG : G ∈ I) (H0 : Polynomial k) (hH0 : H0.eval 0 ≠ 0)
    (hqF : (finSuccEquiv k d F).map (eval (0 : Fin d → k)) = Polynomial.X * H0)
    (c : k) (hc : c ≠ 0) (e : ℕ)
    (hqG : (finSuccEquiv k d G).map (eval (0 : Fin d → k)) = Polynomial.C c * Polynomial.X ^ e) :
    (X 0 : MvPolynomial (Fin (d + 1)) k) ∈ I ⊔ J k d := by
  have hεF := ε_mem I F hF
  have hεG := ε_mem I G hG
  rw [ε_eq, hqF] at hεF
  rw [ε_eq, hqG] at hεG
  have hXe : (X 0 : MvPolynomial (Fin (d + 1)) k) ^ e ∈ I ⊔ J k d := by
    have : (X 0 : MvPolynomial (Fin (d + 1)) k) ^ e =
        C c⁻¹ * Polynomial.aeval (X 0 : MvPolynomial (Fin (d + 1)) k) (Polynomial.C c * Polynomial.X ^ e) := by
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, algebraMap_eq, ← mul_assoc,
        ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
    rw [this]; exact Ideal.mul_mem_left _ _ hεG
  have hcop : IsCoprime (Polynomial.X ^ e) H0 := by
    apply IsCoprime.pow_left
    rw [Polynomial.irreducible_X.coprime_iff_not_dvd, Polynomial.X_dvd_iff]
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact hH0
  obtain ⟨A, B', hAB⟩ := hcop
  have hX : (Polynomial.X : Polynomial k) = A * Polynomial.X ^ e * Polynomial.X + B' * (Polynomial.X * H0) := by
    linear_combination (-Polynomial.X : Polynomial k) * hAB
  have := congrArg (Polynomial.aeval (X 0 : MvPolynomial (Fin (d + 1)) k)) hX
  rw [Polynomial.aeval_X] at this
  rw [this, map_add, map_mul, map_mul, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_X]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ ?_)
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hXe)
  · exact hεF

end PadicSections.G.FunctionFieldLanglands.AugmentationIdealMembership
