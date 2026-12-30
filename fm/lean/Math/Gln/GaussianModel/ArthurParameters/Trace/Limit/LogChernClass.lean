import Gln.GaussianModel.Ramanujan.Cycles.ChernClass

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Limit
open Polynomial LaurentPolynomial RamanujanBound.Variety.Test
variable {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] {n : ℕ}

def log (n : ℕ) (x : R) : R := (∑ i ∈ .range n, (i + 1 : ℂ)⁻¹ • (1 - x) ^ i) * (1 - x)

theorem map_log (f : R →ₐ[ℂ] S) (x) : f (log n x) = log n (f x) := by simp [log]

theorem log_mul {R : Type} [CommRing R] [Algebra ℂ R] {x y : R} (a : (1 - x) ^ n = 0) (b : (1 - y) ^ n = 0) (c : (1 - x * y) ^ n = 0) :
    log n (x * y) = log n x + log n y := by
  obtain ⟨⟨P, p, p'⟩, ⟨Q, q, q'⟩, U, u, u'⟩ := And.intro (exists_pow_polynomial a) (And.intro (exists_pow_polynomial b) (exists_pow_polynomial c))
  have := congr(coeff $(polynomial_eq_zero (P := P * Q - U) (by simp [p, q, u, mul_pow])) 1)
  rw [coeff_sub, mul_coeff_one, p', q', u', show P.coeff 0 = 1 by simpa [coeff_zero_eq_eval_zero] using p 0,
    show Q.coeff 0 = 1 by simpa [coeff_zero_eq_eval_zero] using q 0, Polynomial.coeff_zero] at this
  unfold log; linear_combination this

def atOne : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ ℤ 1

@[simp] theorem atOne_T (m : ℤ) : atOne (T m) = 1 := (AddMonoidAlgebra.lift_single ..).trans (by simp)

theorem dvd_log (n : ℕ) (m : ℤ) : (T 1 - 1 : ℂ[T;T⁻¹]) ^ n ∣ log n (T (-m)) - m • log n (T (-1)) := by
  let π := Ideal.Quotient.mkₐ ℂ (.span {(T 1 - 1 : ℂ[T;T⁻¹]) ^ n})
  have d (m : ℤ) : (T 1 - 1 : ℂ[T;T⁻¹]) ∣ 1 - T m := by
    have step (m : ℤ) : (1 - T (m + 1) : ℂ[T;T⁻¹]) = 1 - T m - (T 1 - 1) * T m := by rw [T_add]; ring
    induction m with
    | zero => simp
    | succ m h => rw [step]; exact h.sub (dvd_mul_right ..)
    | pred m h => exact (dvd_sub_left (dvd_mul_right _ (T _))).1 (by rwa [← step, sub_add_cancel])
  have z (m : ℤ) : (1 - π (T m)) ^ n = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (pow_dvd_pow_of_dvd (d m) n)
  let l : ℤ →+ _ := .mk' (fun m => log n (π (T m))) fun a b => by rw [T_add, map_mul]; exact log_mul (z a) (z b) (by rw [← map_mul, ← T_add, z])
  refine (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (show π _ = 0 from ?_)
  rw [map_sub, map_zsmul, map_log, map_log, sub_eq_zero]
  exact .trans (congrArg l (by simp)) (map_zsmul l m (-1))

variable {G I : Type} [AddCommGroup G] [Fintype I]

def atPoint (w : G →+ ℤ) : AddMonoidAlgebra ℂ (G × ℤ) →ₐ[ℂ] ℂ[T;T⁻¹] := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (w.coprod (.id ℤ))

def scalar : ℂ[T;T⁻¹] →ₐ[ℂ] AddMonoidAlgebra ℂ (G × ℤ) := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (.inr G ℤ)

theorem atPoint_single (w : G →+ ℤ) (g) : atPoint w (.single g 1) = T (w g.1 + g.2) := by simp [atPoint, T, -single_eq_C_mul_T]
theorem scalar_T (m) : scalar (G := G) (T m) = .single (0, m) 1 := by simp [scalar, T, -single_eq_C_mul_T]

@[simp] theorem atPoint_scalar (w : G →+ ℤ) (r) : atPoint w (scalar r) = r :=
  congr($(AddMonoidAlgebra.algHom_ext (φ₁ := (atPoint w).comp scalar) (φ₂ := .id ..) (fun m => show atPoint w (scalar (T m)) = T m by
    simp [scalar_T, atPoint_single]) (by ext)) r)

theorem exists_conductor (wt : I → G →+ ℤ) : ∃ Δ ≠ 0, ∀ v : (G →+ ℤ) → ℂ[T;T⁻¹], ∃ f, ∀ i, atPoint (wt i) f = Δ * v (wt i) := by
  classical
  have (a b : G →+ ℤ) : ∃ f, atPoint a f ≠ 0 ∧ (a ≠ b → atPoint b f = 0) := by
    obtain rfl | ne := eq_or_ne a b
    · exact ⟨1, by simp⟩
    obtain ⟨g, ne⟩ := DFunLike.ne_iff.1 ne
    exact ⟨.single (g, 0) 1 - scalar (T (b g)), by simpa [atPoint_single, sub_eq_zero] using fun e => ne (by simpa using congr(($e).degree))⟩
  choose f ne zero using this
  let S := Finset.univ.image wt
  refine ⟨∏ a ∈ S, ∏ j, atPoint a (f a (wt j)), by simp [Finset.prod_eq_zero_iff, ne], fun v =>
    ⟨∑ a ∈ S, scalar (v a * ∏ b ∈ S.erase a, ∏ j, atPoint b (f b (wt j))) * ∏ j, f a (wt j), fun i => ?_⟩⟩
  have m : wt i ∈ S := by simp [S]
  simp only [map_sum, map_mul, map_prod, atPoint_scalar]
  rw [Finset.sum_eq_single_of_mem _ m fun a _ n => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (zero _ _ n)), ← S.prod_erase_mul _ m]
  ring

theorem exists_logarithm (wt : I → G →+ ℤ) (d : ℕ) : ∃ n > d, ∃ h u, atOne h = 0 ∧ atOne u = 1 ∧
    ∀ g, ∃ f, ∀ i, atPoint (wt i) (scalar u * log n (.single (-g, 0) 1) - scalar (T 1 - 1) * f) = (wt i g : ℂ) • h := by
  obtain ⟨Δ, ne, lift⟩ := exists_conductor wt
  obtain ⟨m, P, e⟩ := Δ.exists_T_pow
  obtain ⟨Q, f, no⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (fun z => mul_ne_zero ne (isUnit_T m).ne_zero (by simp [← e, z])) 1
  generalize P.rootMultiplicity 1 = N at f
  have one : atOne Q.toLaurent = Q.eval 1 := congr($(Polynomial.algHom_ext (f := atOne.comp toLaurentAlg) (g := aeval 1) (by simp)) Q)
  choose r hr using dvd_log (N + d + 1)
  refine ⟨N + d + 1, by omega, (Q.eval 1)⁻¹ • Q.toLaurent * log (N + d + 1) (T (-1)), (Q.eval 1)⁻¹ • Q.toLaurent, by simp [log],
    by rw [map_smul, one]; exact inv_mul_cancel₀ (mt dvd_iff_isRoot.2 no), fun g => ?_⟩
  refine (lift fun w => (Q.eval 1)⁻¹ • T m * (T 1 - 1) ^ d * r (w g)).imp fun _ h i => ?_
  simp only [f, map_mul, map_pow, map_sub, toLaurent_X, map_one] at e
  rw [map_sub, map_mul, map_mul, atPoint_scalar, atPoint_scalar, map_log, atPoint_single, h, map_neg, add_zero, eq_add_of_sub_eq (hr (wt i g)), Int.cast_smul_eq_zsmul]
  simp only [Algebra.smul_def (R := ℂ), zsmul_eq_mul]
  linear_combination algebraMap ℂ _ (Q.eval 1)⁻¹ * (T 1 - 1) ^ (d + 1) * r (wt i g) * e

end ArthurParameters.Limit
