import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.EigenvectorLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Intertwining

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g R : ℕ}

abbrev multiIndexDegLe (g k : ℕ) : Type := {K : Fin g →₀ ℕ // K ∈ multiIndicesDegreeLe g k}

def extendByZeroMultiIndex {k : ℕ} (y : Fin R × multiIndexDegLe g k → ℂ_[p]) (l : Fin R) (K : Fin g →₀ ℕ) : ℂ_[p] :=
  if h : K ∈ multiIndicesDegreeLe g k then y (l, ⟨K, h⟩) else 0

theorem extendByZeroMultiIndex_add {k : ℕ} (y y' : Fin R × multiIndexDegLe g k → ℂ_[p]) (l : Fin R) (K : Fin g →₀ ℕ) :
    extendByZeroMultiIndex (y + y') l K = extendByZeroMultiIndex y l K + extendByZeroMultiIndex y' l K := by
  unfold extendByZeroMultiIndex; split_ifs <;> simp

theorem extendByZeroMultiIndex_smul {k : ℕ} (c : ℂ_[p]) (y : Fin R × multiIndexDegLe g k → ℂ_[p]) (l : Fin R)
    (K : Fin g →₀ ℕ) : extendByZeroMultiIndex (c • y) l K = c * extendByZeroMultiIndex y l K := by
  unfold extendByZeroMultiIndex; split_ifs <;> simp

theorem multiIndicesDegreeLe_le {k : ℕ} {K K' : Fin g →₀ ℕ} (hK : K ∈ multiIndicesDegreeLe g k)
    (h : (K', K - K') ∈ Finset.HasAntidiagonal.antidiagonal K ∨ multiIndexTotalDegree K' ≤ multiIndexTotalDegree K) :
    multiIndexTotalDegree K' ≤ k := by
  rcases h with h | h
  · have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 h
    have := multiIndexTotalDegree_add_eq K' (K - K')
    rw [h1] at this
    have := mem_multiIndicesDegreeLe_iff.1 hK
    omega
  · exact h.trans (mem_multiIndicesDegreeLe_iff.1 hK)

theorem snd_mem_multiIndicesDegreeLe_of_mem_antidiagonal {k : ℕ} {K : Fin g →₀ ℕ} (hK : K ∈ multiIndicesDegreeLe g k)
    {q : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)} (hq : q ∈ Finset.HasAntidiagonal.antidiagonal K) : q.2 ∈ multiIndicesDegreeLe g k := by
  rw [mem_multiIndicesDegreeLe_iff]
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  have := multiIndexTotalDegree_add_eq q.1 q.2
  rw [h1] at this
  have := mem_multiIndicesDegreeLe_iff.1 hK
  omega

def truncateDegree (k : ℕ) : (Fin R → MvPowerSeries (Fin g) ℂ_[p]) →ₗ[ℂ_[p]]
    (Fin R × multiIndexDegLe g k → ℂ_[p]) where
  toFun x jK := coeff jK.2.1 (x jK.1)
  map_add' x y := by funext jK; simp
  map_smul' c x := by funext jK; simp

theorem truncateDegree_apply (k : ℕ) (x : Fin R → MvPowerSeries (Fin g) ℂ_[p]) (jK : Fin R × multiIndexDegLe g k) :
    truncateDegree k x jK = coeff jK.2.1 (x jK.1) := rfl

theorem extendByZeroMultiIndex_truncateDegree {k : ℕ} (x : Fin R → MvPowerSeries (Fin g) ℂ_[p]) (l : Fin R)
    {K : Fin g →₀ ℕ} (hK : K ∈ multiIndicesDegreeLe g k) : extendByZeroMultiIndex (truncateDegree k x) l K = coeff K (x l) := by
  unfold extendByZeroMultiIndex; rw [dif_pos hK]; rfl

theorem mem_Mk_iff {k : ℕ} (x : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    x ∈ vanishingToDegree ℂ_[p] g R k ↔ truncateDegree k x = 0 := by
  constructor
  · intro hx
    funext jK
    exact hx jK.1 jK.2.1 (mem_multiIndicesDegreeLe_iff.1 jK.2.2)
  · intro hx r I hI
    have := congrFun hx (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
    exact this

def eulerOpOnTruncation (i0 : Fin g) (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])) (k : ℕ) :
    (Fin R × multiIndexDegLe g k → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe g k → ℂ_[p]) where
  toFun y jK := ((jK.2.1 i0 : ℕ) : ℂ_[p]) * y jK +
    ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1, coeff q.1 (A jK.1 l) * extendByZeroMultiIndex y l q.2
  map_add' y y' := by
    funext jK
    simp only [Pi.add_apply, extendByZeroMultiIndex_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    funext jK
    simp only [Pi.smul_apply, extendByZeroMultiIndex_smul, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring

theorem truncateDegree_Th (i0 : Fin g) (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (k : ℕ) (x : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    truncateDegree k (eulerPlusMatrixEnd i0 A x) = eulerOpOnTruncation i0 A k (truncateDegree k x) := by
  funext jK
  rw [truncateDegree_apply, eulerPlusMatrixEnd_apply, map_add, coeff_X_mul_pderiv₃]
  show _ = ((jK.2.1 i0 : ℕ) : ℂ_[p]) * truncateDegree k x jK +
    ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1, coeff q.1 (A jK.1 l) * extendByZeroMultiIndex (truncateDegree k x) l q.2
  rw [truncateDegree_apply]
  congr 1
  show coeff jK.2.1 (∑ l, A jK.1 l * x l) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [extendByZeroMultiIndex_truncateDegree x l (snd_mem_multiIndicesDegreeLe_of_mem_antidiagonal jK.2.2 hq)]

theorem map_aeval_eq_aeval_map_of_intertwines {M N : Type*} [AddCommGroup M] [Module ℂ_[p] M] [AddCommGroup N]
    [Module ℂ_[p] N] (f : M →ₗ[ℂ_[p]] N) (Θ : Module.End ℂ_[p] M) (Θ' : Module.End ℂ_[p] N)
    (h : ∀ x, f (Θ x) = Θ' (f x)) (P : Polynomial ℂ_[p]) :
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
    have e : (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℂ_[p]) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
    conv_lhs => rw [e, map_mul, Module.End.mul_apply, Polynomial.aeval_X]
    conv_rhs => rw [e, map_mul, Module.End.mul_apply, Polynomial.aeval_X]
    rw [hP, h]

theorem aeval_apply_eq_eval_smul_of_eigenvector {M : Type*} [AddCommGroup M] [Module ℂ_[p] M] (Θ : Module.End ℂ_[p] M)
    {x : M} {μ : ℂ_[p]} (hx : Θ x = μ • x) (P : Polynomial ℂ_[p]) :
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

def twistedActOnTruncation (i0 : Fin g) (B : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])) (c : ℂ_[p])
    (k : ℕ) : (Fin R × multiIndexDegLe g k → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe g k → ℂ_[p]) where
  toFun y jK := ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1,
    coeff q.1 (B jK.1 l) * c ^ (q.2 i0) * extendByZeroMultiIndex y l q.2
  map_add' y y' := by
    funext jK
    simp only [Pi.add_apply, extendByZeroMultiIndex_add, mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    funext jK
    simp only [Pi.smul_apply, extendByZeroMultiIndex_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
    ring

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
