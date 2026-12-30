import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Statement

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

theorem aeval_mul_of_isHomogeneous₂ {k : Type} [Field k] {n : ℕ} {R : Type} [CommRing R] [Algebra k R]
    (t : R) (Y : Fin n → R) (e : ℕ) (P : MvPolynomial (Fin n) k) (hP : P.IsHomogeneous e) :
    aeval (fun j => t * Y j) P = t ^ e * aeval Y P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg := hP (mem_support_iff.mp hs)
  have hsum : ∑ j, s j = e := by
    rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

theorem aeval_C_eq_C_eval {k : Type} [Field k] {n : ℕ} (q : Fin n → k) (P : MvPolynomial (Fin n) k) :
    aeval (fun j => (C (q j) : MvPolynomial (Fin n) k)) P = C (eval q P) := by
  have h : (aeval (fun j => (C (q j) : MvPolynomial (Fin n) k)) : MvPolynomial (Fin n) k →ₐ[k] _) =
      (Algebra.ofId k (MvPolynomial (Fin n) k)).comp (aeval q) := by
    ext j
    simp [Algebra.ofId_apply, algebraMap_eq]
  rw [h, AlgHom.comp_apply, Algebra.ofId_apply, algebraMap_eq]
  rfl

theorem aeval_sub_aeval_mem_pointIdeal {k : Type} [Field k] {n : ℕ} (q : Fin n → k) (a : Fin n)
    (P : MvPolynomial (Fin n) k) :
    aeval (fun j => C (q a) * X j) P - aeval (fun j => C (q j) * X a) P ∈
      Ideal.span (Set.range fun j => (C (q a) * X j - C (q j) * X a : MvPolynomial (Fin n) k)) := by
  set J := Ideal.span (Set.range fun j => (C (q a) * X j - C (q j) * X a : MvPolynomial (Fin n) k))
  rw [← Ideal.Quotient.eq]
  have h : (Ideal.Quotient.mkₐ k J).comp (aeval fun j => C (q a) * X j) =
      (Ideal.Quotient.mkₐ k J).comp (aeval fun j => C (q j) * X a) := by
    ext j
    simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨j, rfl⟩
  have := congrArg (fun φ : MvPolynomial (Fin n) k →ₐ[k] _ => φ P) h
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this

theorem homogeneous_sub_eval_mul_X_pow_mem_pointIdeal {k : Type} [Field k] {n : ℕ} (q : Fin n → k) (a : Fin n) (e : ℕ)
    (P : MvPolynomial (Fin n) k) (hP : P.IsHomogeneous e) :
    C (q a ^ e) * P - C (eval q P) * X a ^ e ∈
      Ideal.span (Set.range fun j => (C (q a) * X j - C (q j) * X a : MvPolynomial (Fin n) k)) := by
  have h := aeval_sub_aeval_mem_pointIdeal q a P
  rw [aeval_mul_of_isHomogeneous₂ (C (q a)) X e P hP, aeval_X_left_apply] at h
  have h2 : aeval (fun j => C (q j) * X a) P = C (eval q P) * X a ^ e := by
    rw [show (fun j => (C (q j) * X a : MvPolynomial (Fin n) k)) = fun j => X a * C (q j) from
      funext fun j => mul_comm _ _, aeval_mul_of_isHomogeneous₂ (X a) (fun j => C (q j)) e P hP, aeval_C_eq_C_eval,
      mul_comm]
  rw [h2, ← map_pow] at h
  exact h

theorem homogeneousTaylorExpansion_holds : homogeneousTaylorExpansion := by
  intro k _ n q a hqa m A B hA hB hBq N
  obtain ⟨β, hβ⟩ : ∃ β, β = eval q B := ⟨_, rfl⟩
  rw [← hβ] at hBq
  obtain ⟨T, hT⟩ : ∃ T : MvPolynomial (Fin n) k, T = C β * X a ^ m := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : MvPolynomial (Fin n) k, E = T - C (q a ^ m) * B := ⟨_, rfl⟩
  have hE : E ∈ Ideal.span (Set.range fun j => (C (q a) * X j - C (q j) * X a : MvPolynomial (Fin n) k)) := by
    have h := neg_mem (homogeneous_sub_eval_mul_X_pow_mem_pointIdeal q a m B hB)
    rw [hEdef, hT, hβ]
    convert h using 1
    ring
  have hTh : T.IsHomogeneous m := hT ▸ isHomogeneous_C_mul_X_pow β a m
  have hEh : E.IsHomogeneous m := hEdef ▸ hTh.sub (hB.C_mul _)
  obtain ⟨S, hS⟩ : ∃ S : MvPolynomial (Fin n) k, S = ∑ i ∈ Finset.range N, T ^ i * E ^ (N - 1 - i) :=
    ⟨_, rfl⟩
  have hgeom : S * (T - E) = T ^ N - E ^ N := hS ▸ geom_sum₂_mul T E N
  have hTE : T - E = C (q a ^ m) * B := by rw [hEdef]; ring
  refine ⟨m * N, C (q a ^ m * β⁻¹ ^ N) * A * S, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      rw [hS, Finset.range_zero, Finset.sum_empty, mul_zero]
      exact isHomogeneous_zero _ _ _
    · have hSh : S.IsHomogeneous (m * (N - 1)) := hS ▸ IsHomogeneous.sum _ _ _ fun i hi => by
        have hi' := Finset.mem_range.mp hi
        have := (hTh.pow i).mul (hEh.pow (N - 1 - i))
        rwa [← mul_add, show i + (N - 1 - i) = N - 1 by omega] at this
      have hC : (C (q a ^ m * β⁻¹ ^ N) : MvPolynomial (Fin n) k).IsHomogeneous 0 := isHomogeneous_C _ _
      have := (hC.mul hA).mul hSh
      have e : 0 + m + m * (N - 1) = m * N := by
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      rwa [e] at this
  · have h1 : (C (q a ^ m * β⁻¹ ^ N) : MvPolynomial (Fin n) k) = C (β⁻¹ ^ N) * C (q a ^ m) := by
      rw [← map_mul, mul_comm]
    have h4 : T ^ N = C (β ^ N) * X a ^ (m * N) := by rw [hT, mul_pow, ← map_pow, ← pow_mul]
    have h5 : (C (β⁻¹ ^ N) : MvPolynomial (Fin n) k) * C (β ^ N) = 1 := by
      rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hBq, one_pow, map_one]
    have key : A * X a ^ (m * N) - C (q a ^ m * β⁻¹ ^ N) * A * S * B = C (β⁻¹ ^ N) * A * E ^ N := by
      linear_combination (-(A * S * B)) * h1 + (C (β⁻¹ ^ N) * A * S) * hTE
        + (-(C (β⁻¹ ^ N) * A)) * hgeom + (-(C (β⁻¹ ^ N) * A)) * h4 + (-(A * X a ^ (m * N))) * h5
    rw [key]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hE N)

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
