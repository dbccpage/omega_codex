import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraitOperators
open IsLocalRing Matrix

variable {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] {h h' : ℕ}

theorem pow_mulVec_eigen {K : Type} [Field K] (A : Matrix (Fin h) (Fin h) K) (u : Fin h → K) (c : K)
    (e : A *ᵥ u = c • u) (n : ℕ) : (A ^ n) *ᵥ u = c ^ n • u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

omit [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] in
theorem aeval_mulVec_eigen {K : Type} [Field K] [Algebra 𝔒 K] (A : Matrix (Fin h) (Fin h) K) (u : Fin h → K) (c : K)
    (e : A *ᵥ u = c • u) (q : Polynomial 𝔒) : (Polynomial.aeval A q) *ᵥ u = Polynomial.aeval c q • u := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_one_smul]
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mulVec, hp, hq, add_smul]
  | monomial n a ih =>
    have h1 : Polynomial.aeval A (Polynomial.C a * Polynomial.X ^ (n + 1)) = Polynomial.aeval A (Polynomial.C a * Polynomial.X ^ n) * A := by
      rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval A), Polynomial.aeval_X]
    have h2 : Polynomial.aeval c (Polynomial.C a * Polynomial.X ^ (n + 1)) = Polynomial.aeval c (Polynomial.C a * Polynomial.X ^ n) * c := by
      rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval c), Polynomial.aeval_X]
    rw [h1, h2, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, ih, smul_smul, mul_comm]

theorem not_isNilpotent_reduce (𝔄 : Subalgebra 𝔒 (Matrix (Fin h) (Fin h) (FractionRing 𝔒))) [Module.Finite 𝔒 𝔄]
    (b : Module.Basis (Fin h') 𝔒 𝔄) (ζ : 𝔄) (l : 𝔒) (hl : IsUnit l) (u : Fin h → FractionRing 𝔒) (hu : u ≠ 0)
    (eig : (ζ : Matrix (Fin h) (Fin h) (FractionRing 𝔒)) *ᵥ u = algebraMap 𝔒 (FractionRing 𝔒) l • u) :
    ¬ IsNilpotent ((LinearMap.toMatrixAlgEquiv b (Algebra.lmul 𝔒 𝔄 ζ)).map (residue 𝔒)) := by
  rintro ⟨N, hN⟩
  set a := ζ ^ N
  have hρ : (LinearMap.toMatrixAlgEquiv b (Algebra.lmul 𝔒 𝔄 a)).map (residue 𝔒) = 0 := by
    rw [map_pow, map_pow, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hN]
  have hent : ∀ i j, b.repr (a * b j) i ∈ maximalIdeal 𝔒 := fun i j => by
    have := congrFun (congrFun hρ i) j
    rw [Matrix.map_apply, LinearMap.toMatrixAlgEquiv_apply, Matrix.zero_apply] at this
    exact (residue_eq_zero_iff _).1 this
  have hrep : ∀ i, b.repr a i ∈ maximalIdeal 𝔒 := fun i => by
    have e : a = ∑ j, b.repr 1 j • (a * b j) := by
      conv_lhs => rw [← mul_one a, ← b.sum_repr 1]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
    rw [e, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hent i j)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝔒
  have hm := IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ |>.1 hϖ
  have hc : ∀ i, ∃ c, c * ϖ = b.repr a i := fun i => Ideal.mem_span_singleton'.1 (hm ▸ hrep i)
  choose c hc using hc
  set a' : 𝔄 := ∑ i, c i • b i
  have ha : a = ϖ • a' := by
    conv_lhs => rw [← b.sum_repr a]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc i, smul_smul, mul_comm]
  obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := 𝔒) a'
  have hϖ0 : algebraMap 𝔒 (FractionRing 𝔒) ϖ ≠ 0 := fun h0 => hϖ.ne_zero (IsFractionRing.injective 𝔒 (FractionRing 𝔒) (h0.trans (map_zero _).symm))
  set μ := algebraMap 𝔒 (FractionRing 𝔒) l ^ N / algebraMap 𝔒 (FractionRing 𝔒) ϖ
  have e1 : ((a : Matrix (Fin h) (Fin h) (FractionRing 𝔒))) *ᵥ u = algebraMap 𝔒 (FractionRing 𝔒) l ^ N • u := by
    rw [show ((a : Matrix (Fin h) (Fin h) (FractionRing 𝔒))) = (ζ : Matrix (Fin h) (Fin h) (FractionRing 𝔒)) ^ N from Subalgebra.coe_pow _ _ _]
    exact pow_mulVec_eigen _ _ _ eig N
  have e2 : ((a' : Matrix (Fin h) (Fin h) (FractionRing 𝔒))) *ᵥ u = μ • u := by
    have : ((a : Matrix (Fin h) (Fin h) (FractionRing 𝔒))) = algebraMap 𝔒 (FractionRing 𝔒) ϖ • (a' : Matrix (Fin h) (Fin h) (FractionRing 𝔒)) := by
      rw [ha, Subalgebra.coe_smul, algebraMap_smul]
    rw [this, Matrix.smul_mulVec] at e1
    have e1' := congrArg (fun w => (algebraMap 𝔒 (FractionRing 𝔒) ϖ)⁻¹ • w) e1
    simp only [smul_smul, inv_mul_cancel₀ hϖ0, one_smul] at e1'
    rw [e1']; simp only [μ, div_eq_inv_mul]
  have e3 := aeval_mulVec_eigen _ u μ e2 p
  have e4 : Polynomial.aeval (a' : Matrix (Fin h) (Fin h) (FractionRing 𝔒)) p = 0 := by
    rw [show (a' : Matrix (Fin h) (Fin h) (FractionRing 𝔒)) = 𝔄.val a' from rfl, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_def, hpa, map_zero]
  rw [e4, Matrix.zero_mulVec, eq_comm, smul_eq_zero] at e3
  have hμ : IsIntegral 𝔒 μ := ⟨p, hp, by rw [← Polynomial.aeval_def]; exact e3.resolve_right hu⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hμ
  have : y * ϖ = l ^ N := IsFractionRing.injective 𝔒 (FractionRing 𝔒) (by
    rw [map_mul, hy, map_pow]; exact div_mul_cancel₀ _ hϖ0)
  have hmem : l ^ N ∈ maximalIdeal 𝔒 := hm ▸ Ideal.mem_span_singleton'.2 ⟨y, this⟩
  exact (mem_maximalIdeal _).1 hmem (hl.pow N)

end ArtinAllFieldsProofs.TraitOperators
