import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Matrix Family Polynomial

theorem toricQuotient_of (flat : Parallelogram) (inv : Invariance) (hom : Functoriality)
    (lattice : PeriodLattice) : ToricQuotient := by
  intro p g hp ι Ω odd hΩ bad
  obtain ⟨good, isometry⟩ := inv p g ι Ω odd hΩ
  obtain ⟨divisible, lipschitz⟩ := hom p g ι Ω odd hΩ
  obtain ⟨r, a, C, hr, onto, rational, fixed⟩ := lattice p _ _ odd (flat p g ι Ω odd hΩ).1
    (mt good.2 bad) (divisible p hp.out.ne_zero)
  exact ⟨r, a, C, hr, onto, fun φ hφ => rational φ (lipschitz g Ω φ hΩ hφ),
    fun γ hγ => fixed γ (isometry a γ hγ) hγ.1⟩

theorem goodReductionOfQuotient_of (flat : Parallelogram) (inv : Invariance) (hom : Functoriality) :
    GoodReductionOfQuotient := by
  intro p g g' _ ι Ω Ω' φ odd hΩ hΩ' hφ onto good
  obtain ⟨C, hC⟩ := (hom p g ι Ω odd hΩ).2 g' Ω' φ hΩ' hφ
  refine (inv p g' ι Ω' odd hΩ').1.2 (funext fun y => ?_)
  obtain ⟨x, rfl⟩ := onto y
  exact le_antisymm (by simpa [(inv p g ι Ω odd hΩ).1.1 good] using hC x)
    ((flat p g' ι Ω' odd hΩ').1.nonneg _)

theorem exists_eigenvector {E : Type} [Field E] [CharZero E] {r d : ℕ} (hr : 0 < r)
    {C : Matrix (Fin r) (Fin d) E} {S : Matrix (Fin d) (Fin r) E} (hS : C * S = 1)
    {φ : Matrix (Fin d) (Fin d) ℚ} {ψ : Matrix (Fin r) (Fin r) ℚ}
    (h : C * φ.map (algebraMap ℚ E) = ψ.map (algebraMap ℚ E) * C) {P : ℚ[X]} (hP : Irreducible P)
    (hφ : aeval φ P = 0) {θ : E} (hθ : aeval θ P = 0) :
    ∃ v : Fin r → E, v ≠ 0 ∧ v ᵥ* ψ.map (algebraMap ℚ E) = θ • v := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have comm (R : ℚ[X]) : C * (Algebra.ofId ℚ E).mapMatrix (aeval φ R) =
      (Algebra.ofId ℚ E).mapMatrix (aeval ψ R) * C := by
    induction R using Polynomial.induction_on with
    | C c => simp only [aeval_C, Algebra.algebraMap_eq_smul_one, _root_.map_smul, map_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    | add a b ha hb => simp only [map_add, Matrix.mul_add, Matrix.add_mul, ha, hb]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc]
      generalize Polynomial.C c * X ^ n = R at ih ⊢
      simp only [map_mul, aeval_X]
      rw [← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg _ h
  have hψ : aeval ψ P = 0 := by
    have := congrArg (· * S) (comm P)
    simp only [hφ, map_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, hS,
      Matrix.mul_one] at this
    ext i j
    simpa using (congrFun₂ this i j).symm
  have dvd : P ∣ ψ.charpoly := (hP.dvd_iff_aeval_eq_zero hψ).1 ψ.aeval_self_charpoly
  have det : (scalar (Fin r) θ - ψ.map (algebraMap ℚ E)).det = 0 := by
    rw [← eval_charpoly, charpoly_map, eval_map_algebraMap]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero dvd hθ
  obtain ⟨v, hv, h⟩ := exists_vecMul_eq_zero_iff.2 det
  rw [vecMul_sub, sub_eq_zero] at h
  exact ⟨v, hv, by rw [← h]; ext i; simp [mul_comm]⟩

theorem goodReductionCriterion_of (toric : ToricQuotient) : GoodReductionCriterion := by
  intro p g _ ι Ω φ P E _ _ _ θ odd hΩ hφ hP kills hθ none
  by_contra bad
  obtain ⟨r, a, C, hr, onto, rational, fixed⟩ := toric p g ι Ω odd hΩ bad
  obtain ⟨ψ, hψ⟩ := rational φ hφ
  obtain ⟨S, hS⟩ := mulVec_surjective_iff_exists_right_inverse.1 onto
  let f := algebraMap ℚ_[p] E
  have inv : C.map f * S.map f = 1 := by rw [← Matrix.map_mul, hS]; simp
  have comm : C.map f * φ.map (Int.cast : ℤ → E) = ψ.map (algebraMap ℚ E) * C.map f := by
    have := congrArg (·.map f) hψ
    simp only [Matrix.map_mul] at this
    convert this using 2 <;> ext <;> simp
  obtain ⟨v, hv, eigen⟩ := exists_eigenvector hr inv (ψ := ψ)
    (by rw [← comm]; congr 1; ext; simp) hP kills hθ
  have := none a (v ᵥ* C.map f) (by rw [vecMul_vecMul, comm, ← vecMul_vecMul, eigen, smul_vecMul])
    fun γ hγ => by
      conv_rhs => rw [← fixed γ hγ, Matrix.map_mul]
      exact vecMul_vecMul ..
  exact hv (by rw [← vecMul_one v, ← inv, ← vecMul_vecMul, this, zero_vecMul])

end MainClauses.AnabelianReciprocity.ProP.Reduction
