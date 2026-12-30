import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.Defs

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J MvPowerSeries

noncomputable section

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {g R : ℕ}

def jetExtendByZero {k : ℕ} (y : Fin R × multiIndexDegLe g k → 𝕜) (l : Fin R) (K : Fin g →₀ ℕ) : 𝕜 :=
  if h : K ∈ multiIndicesDegreeLe g k then y (l, ⟨K, h⟩) else 0

theorem jetExtendByZero_add {k : ℕ} (y y' : Fin R × multiIndexDegLe g k → 𝕜) (l : Fin R) (K : Fin g →₀ ℕ) :
    jetExtendByZero (y + y') l K = jetExtendByZero y l K + jetExtendByZero y' l K := by
  unfold jetExtendByZero; split_ifs <;> simp

theorem jetExtendByZero_smul {k : ℕ} (c : 𝕜) (y : Fin R × multiIndexDegLe g k → 𝕜) (l : Fin R)
    (K : Fin g →₀ ℕ) : jetExtendByZero (c • y) l K = c * jetExtendByZero y l K := by
  unfold jetExtendByZero; split_ifs <;> simp

def truncCoeffLinearMap (k : ℕ) : (Fin R → MvPowerSeries (Fin g) 𝕜) →ₗ[𝕜]
    (Fin R × multiIndexDegLe g k → 𝕜) where
  toFun x jK := coeff jK.2.1 (x jK.1)
  map_add' x y := by funext jK; simp
  map_smul' c x := by funext jK; simp

theorem truncCoeffLinearMap_apply (k : ℕ) (x : Fin R → MvPowerSeries (Fin g) 𝕜) (jK : Fin R × multiIndexDegLe g k) :
    truncCoeffLinearMap k x jK = coeff jK.2.1 (x jK.1) := rfl

theorem jetExtendByZero_truncCoeffLinearMap {k : ℕ} (x : Fin R → MvPowerSeries (Fin g) 𝕜) (l : Fin R)
    {K : Fin g →₀ ℕ} (hK : K ∈ multiIndicesDegreeLe g k) : jetExtendByZero (truncCoeffLinearMap k x) l K = coeff K (x l) := by
  unfold jetExtendByZero; rw [dif_pos hK]; rfl

theorem mem_vanishingToDegree_iff_truncCoeffLinearMap_eq_zero {k : ℕ} (x : Fin R → MvPowerSeries (Fin g) 𝕜) :
    x ∈ vanishingToDegree 𝕜 g R k ↔ truncCoeffLinearMap k x = 0 := by
  constructor
  · intro hx
    funext jK
    exact hx jK.1 jK.2.1 (mem_multiIndicesDegreeLe_iff.1 jK.2.2)
  · intro hx r I hI
    have := congrFun hx (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
    exact this

def eulerOperatorTrunc (i0 : Fin g) (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) 𝕜)) (k : ℕ) :
    (Fin R × multiIndexDegLe g k → 𝕜) →ₗ[𝕜] (Fin R × multiIndexDegLe g k → 𝕜) where
  toFun y jK := ((jK.2.1 i0 : ℕ) : 𝕜) * y jK +
    ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1, coeff q.1 (A jK.1 l) * jetExtendByZero y l q.2
  map_add' y y' := by
    funext jK
    simp only [Pi.add_apply, jetExtendByZero_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    funext jK
    simp only [Pi.smul_apply, jetExtendByZero_smul, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring

theorem truncCoeffLinearMap_Th (i0 : Fin g) (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) 𝕜))
    (k : ℕ) (x : Fin R → MvPowerSeries (Fin g) 𝕜) :
    truncCoeffLinearMap k (eulerPlusMatrixEnd i0 A x) = eulerOperatorTrunc i0 A k (truncCoeffLinearMap k x) := by
  funext jK
  rw [truncCoeffLinearMap_apply, eulerPlusMatrixEnd_apply, map_add, coeff_X_mul_pderiv₃]
  show _ = ((jK.2.1 i0 : ℕ) : 𝕜) * truncCoeffLinearMap k x jK +
    ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1, coeff q.1 (A jK.1 l) * jetExtendByZero (truncCoeffLinearMap k x) l q.2
  rw [truncCoeffLinearMap_apply]
  congr 1
  show coeff jK.2.1 (∑ l, A jK.1 l * x l) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [jetExtendByZero_truncCoeffLinearMap x l (snd_mem_multiIndicesDegreeLe_of_mem_antidiagonal jK.2.2 hq)]

theorem map_aeval_end_apply_of_semiconj {M N : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N]
    [Module 𝕜 N] (f : M →ₗ[𝕜] N) (Θ : Module.End 𝕜 M) (Θ' : Module.End 𝕜 N)
    (h : ∀ x, f (Θ x) = Θ' (f x)) (P : Polynomial 𝕜) :
    ∀ x, f (Polynomial.aeval Θ P x) = Polynomial.aeval Θ' P (f x) := by
  induction P using Polynomial.induction_on with
  | C a =>
    intro x
    rw [Polynomial.aeval_C, Polynomial.aeval_C, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | add P Q hP hQ =>
    intro x
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hP, hQ]
  | monomial n a hP =>
    intro x
    have e : (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial 𝕜) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
    conv_lhs => rw [e, map_mul, Module.End.mul_apply, Polynomial.aeval_X]
    conv_rhs => rw [e, map_mul, Module.End.mul_apply, Polynomial.aeval_X]
    rw [hP, h]

theorem aeval_end_apply_eq_eval_smul_of_eigenvector {M : Type*} [AddCommGroup M] [Module 𝕜 M] (Θ : Module.End 𝕜 M)
    {x : M} {μ : 𝕜} (hx : Θ x = μ • x) (P : Polynomial 𝕜) :
    Polynomial.aeval Θ P x = P.eval μ • x := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Module.algebraMap_end_apply, Polynomial.eval_C]
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply, hP, hQ, Polynomial.eval_add, add_smul]
  | monomial n a hP =>
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, Polynomial.aeval_X, hx, map_smul,
      hP, smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
