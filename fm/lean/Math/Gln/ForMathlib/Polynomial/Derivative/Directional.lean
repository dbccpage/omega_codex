import Gln.ForMathlib.Derivation.Basic

namespace MvPolynomial

variable {σ τ R A : Type*} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A]

noncomputable def derivAlong (x v : σ → A) (P : MvPolynomial σ R) : A :=
  ∑ l, v l * aeval x (pderiv l P)

variable (x v v' : σ → A) (P Q : MvPolynomial σ R)

@[simp] theorem derivAlong_C (r : R) : derivAlong x v (C r : MvPolynomial σ R) = 0 := by
  simp [derivAlong]

@[simp] theorem derivAlong_one : derivAlong x v (1 : MvPolynomial σ R) = 0 := by
  simp [derivAlong]

@[simp] theorem derivAlong_X (l : σ) : derivAlong x v (X l : MvPolynomial σ R) = v l := by
  classical
  simp [derivAlong, Pi.single_apply, apply_ite]

@[simp] theorem derivAlong_add : derivAlong x v (P + Q) = derivAlong x v P + derivAlong x v Q := by
  simp [derivAlong, mul_add, Finset.sum_add_distrib]

@[simp] theorem derivAlong_sub : derivAlong x v (P - Q) = derivAlong x v P - derivAlong x v Q := by
  simp [derivAlong, mul_sub]

theorem derivAlong_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial σ R) :
    derivAlong x v (∑ i ∈ s, P i) = ∑ i ∈ s, derivAlong x v (P i) := by
  simp only [derivAlong, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem derivAlong_mul :
    derivAlong x v (P * Q) = derivAlong x v P * aeval x Q + aeval x P * derivAlong x v Q := by
  simp only [derivAlong, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (aeval x P)]

theorem derivAlong_add_direction :
    derivAlong x (v + v') P = derivAlong x v P + derivAlong x v' P := by
  simp only [derivAlong, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem derivAlong_smul_direction (c : A) : derivAlong x (c • v) P = c * derivAlong x v P := by
  simp only [derivAlong, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem derivAlong_bind₁ [Fintype τ] (f : τ → MvPolynomial σ R) (P : MvPolynomial τ R) :
    derivAlong x v (bind₁ f P) =
      derivAlong (fun t => aeval x (f t)) (fun t => derivAlong x v (f t)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P t hP => simp [derivAlong_mul, hP, aeval_bind₁]

theorem derivAlong_rename [Fintype τ] (f : τ → σ) (P : MvPolynomial τ R) :
    derivAlong x v (rename f P) = derivAlong (x ∘ f) (v ∘ f) P := by
  simpa [rename_eq_aeval, Function.comp_def] using derivAlong_bind₁ x v (X ∘ f) P

theorem _root_.Derivation.apply_aeval_eq_derivAlong (D : Derivation R A A) (x : σ → A)
    (P : MvPolynomial σ R) : D (aeval x P) = derivAlong x (D ∘ x) P := by
  simp [D.map_aeval_eq_sum_pderiv, derivAlong, mul_comm]

theorem _root_.HasDerivAt.eval_mvPolynomial {𝕜 B : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing B] [NormedAlgebra 𝕜 B] {γ : 𝕜 → σ → B} {v : σ → B} {t : 𝕜}
    (hγ : HasDerivAt γ v t) (P : MvPolynomial σ B) :
    HasDerivAt (fun t => eval (γ t) P) (derivAlong (γ t) v P) t := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const t r
  | add P Q hP hQ => simpa using hP.fun_add hQ
  | mul_X P l hP => simpa [derivAlong_mul] using hP.fun_mul (hasDerivAt_pi.1 hγ l)

theorem map_derivAlong {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) :
    φ (derivAlong x v P) = derivAlong (φ ∘ x) (φ ∘ v) P := by
  simp only [derivAlong, map_sum, map_mul, comp_aeval_apply, Function.comp_def]

theorem derivAlong_map {S : Type*} [CommRing S] (φ : S →+* A) (P : MvPolynomial σ S) :
    derivAlong x v (map φ P) = ∑ l, v l * eval₂ φ x (pderiv l P) := by
  simp [derivAlong, pderiv_map]

theorem aeval_and_derivAlong_eq_zero_of_mem_span {I : Set (MvPolynomial σ R)} {y u : σ → A}
    {φ : MvPolynomial σ R} (hφ : φ ∈ Submodule.span R I)
    (zero : ∀ ρ ∈ I, aeval y ρ = 0 ∧ derivAlong y u ρ = 0) :
    aeval y φ = 0 ∧ derivAlong y u φ = 0 := by
  induction hφ using Submodule.span_induction with
  | mem ρ hρ => exact zero ρ hρ
  | zero => simp [derivAlong]
  | add P Q _ _ hP hQ => simp [hP, hQ]
  | smul a P _ hP => simp [smul_eq_C_mul, derivAlong_mul, hP]

end MvPolynomial
