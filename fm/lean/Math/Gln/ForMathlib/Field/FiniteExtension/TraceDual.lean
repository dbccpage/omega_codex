import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

namespace Module.Basis

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [Finite ι] [DecidableEq ι] (b : Basis ι K L)

theorem trace_traceDual_mul_eq_repr (i : ι) (x : L) :
    Algebra.trace K L (b.traceDual i * x) = b.repr x i := by
  simpa [mul_comm] using (b.traceDual.traceDual_repr_apply x i).symm

open Classical in
theorem sum_apply_mul_apply_traceDual [Fintype ι] {Ω : Type*} [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω]
    (σ τ : L →ₐ[K] Ω) : ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  let A : Matrix ι (L →ₐ[K] Ω) Ω := .of fun i τ ↦ τ (b.traceDual i)
  let B : Matrix (L →ₐ[K] Ω) ι Ω := .of fun σ i ↦ σ (b i)
  have traces : A * B = 1 := Matrix.ext fun i j ↦ by
    simp [A, B, Matrix.mul_apply, ← map_mul, ← trace_eq_sum_embeddings, b.trace_traceDual_mul,
      Matrix.one_apply, eq_comm]
  have square : Fintype.card ι = Fintype.card (L →ₐ[K] Ω) := by
    rw [AlgHom.card, finrank_eq_card_basis b]
  exact congr($((Matrix.mul_eq_one_comm_of_card_eq _ _ _ square).1 traces) σ τ)

end Module.Basis

open Finset IntermediateField Polynomial in
theorem Algebra.sum_trace_mul_coeff_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] {θ : L} (primitive : K⟮θ⟯ = ⊤) {Q : L[X]}
    (mem : ∀ j, ((X - C θ) * Q).coeff j ∈ (algebraMap K L).range) (f : L) :
    ∑ i ∈ Q.support, algebraMap K L (trace K L (f * θ ^ i)) * Q.coeff i = Q.eval θ * f := by
  let Ω := AlgebraicClosure K
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  have separates : ∀ ψ : L →ₐ[K] Ω, φ θ = ψ θ → φ = ψ :=
    (Field.primitive_element_iff_algHom_eq_of_eval K Ω (fun _ ↦ IsAlgClosed.splits _) θ φ).1
      primitive
  have root (ψ : L →ₐ[K] Ω) (ne : ψ ≠ φ) : Q.eval₂ φ (ψ θ) = 0 := by
    have same : ((X - C θ) * Q).map (φ : L →+* Ω) = ((X - C θ) * Q).map ψ := by
      ext j
      obtain ⟨c, eq⟩ := mem j
      simp [← eq, -Polynomial.map_mul]
    have product : (ψ θ - φ θ) * Q.eval₂ φ (ψ θ) = 0 := by
      simpa [eval_map, -mul_eq_zero] using congr(($same).eval (ψ θ))
    exact (mul_eq_zero.1 product).resolve_left (sub_ne_zero.2 (mt (separates ψ ·.symm) ne.symm))
  refine φ.injective ?_
  calc _ = ∑ ψ : L →ₐ[K] Ω, Q.eval₂ φ (ψ θ) * ψ f := by
        simp [mul_left_comm, trace_eq_sum_embeddings, eval₂_eq_sum, Polynomial.sum, mul_sum, sum_comm (s := univ),
          mul_assoc, mul_comm]
    _ = Q.eval₂ φ (φ θ) * φ f := Fintype.sum_eq_single φ fun ψ ne ↦ by simp [root ψ ne]
    _ = φ (Q.eval θ * f) := by simp [eval₂_eq_sum, eval_eq_sum, Polynomial.sum]
