import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Statement

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial Matrix
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {Ψ : Type} [NontriviallyNormedField Ψ]
  [IsUltrametricDist Ψ] [NormedAlgebra CC Ψ] {m : ℕ}

def spl_E (D : Derivation CC Ψ Ψ) (l : CC) (v : Fin m → Ψ) : Fin m → Ψ := fun i => l⁻¹ • D (v i)

theorem spl_E_add (D : Derivation CC Ψ Ψ) (l : CC) (v w : Fin m → Ψ) :
    spl_E D l (v + w) = spl_E D l v + spl_E D l w := by
  funext i; simp [spl_E, smul_add]

theorem spl_E_smul (D : Derivation CC Ψ Ψ) (l c : CC) (v : Fin m → Ψ) :
    spl_E D l (c • v) = c • spl_E D l v := by
  funext i; simp [spl_E, smul_comm l⁻¹ c]

theorem spl_E_le (D : Derivation CC Ψ Ψ) (l : CC) (μ : ℝ) (hμ : 0 ≤ μ)
    (hD : ∀ f, ‖D f‖ ≤ μ * ‖f‖) (v : Fin m → Ψ) : ‖spl_E D l v‖ ≤ ‖l‖⁻¹ * μ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [spl_E, norm_smul, norm_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hD _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) hμ))
    (by positivity)

theorem spl_mulVec_le (U : Matrix (Fin m) (Fin m) Ψ) (hU : ∀ i j, ‖U i j‖ ≤ 1) (v : Fin m → Ψ) :
    ‖U *ᵥ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hU i j) (norm_le_pi_norm v j) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem spl_pow_mulVec_le (U : Matrix (Fin m) (Fin m) Ψ) (hU : ∀ i j, ‖U i j‖ ≤ 1) (k : ℕ)
    (v : Fin m → Ψ) : ‖(U ^ k) *ᵥ v‖ ≤ ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact (spl_mulVec_le U hU _).trans ih

def scaledDerivationAddMulVec (D : Derivation CC Ψ Ψ) (l : CC) (U : Matrix (Fin m) (Fin m) Ψ) :
    (Fin m → Ψ) →ₗ[CC] (Fin m → Ψ) where
  toFun v := spl_E D l v + U *ᵥ v
  map_add' v w := by rw [spl_E_add, Matrix.mulVec_add]; abel
  map_smul' c v := by
    rw [spl_E_smul, RingHom.id_apply, smul_add, Matrix.mulVec_smul]

theorem norm_scaledDerivationAddMulVec_le (D : Derivation CC Ψ Ψ) (l : CC) (U : Matrix (Fin m) (Fin m) Ψ) (μ : ℝ)
    (hμ : 0 ≤ μ) (hD : ∀ f, ‖D f‖ ≤ μ * ‖f‖) (hl : ‖l‖⁻¹ * μ ≤ 1) (hU : ∀ i j, ‖U i j‖ ≤ 1)
    (v : Fin m → Ψ) : ‖scaledDerivationAddMulVec D l U v‖ ≤ ‖v‖ := by
  show ‖spl_E D l v + U *ᵥ v‖ ≤ ‖v‖
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (spl_mulVec_le U hU v))
  exact (spl_E_le D l μ hμ hD v).trans (mul_le_of_le_one_left (norm_nonneg v) hl)

def spl_T (D : Derivation CC Ψ Ψ) (l : CC) (U : Matrix (Fin m) (Fin m) Ψ)
    (hb : ∀ v, ‖scaledDerivationAddMulVec D l U v‖ ≤ ‖v‖) : (Fin m → Ψ) →L[CC] (Fin m → Ψ) :=
  (scaledDerivationAddMulVec D l U).mkContinuous 1 (fun v => by rw [one_mul]; exact hb v)

theorem spl_T_apply (D : Derivation CC Ψ Ψ) (l : CC) (U : Matrix (Fin m) (Fin m) Ψ)
    (hb : ∀ v, ‖scaledDerivationAddMulVec D l U v‖ ≤ ‖v‖) (v : Fin m → Ψ) :
    spl_T D l U hb v = spl_E D l v + U *ᵥ v := rfl

theorem spl_T_norm (D : Derivation CC Ψ Ψ) (l : CC) (U : Matrix (Fin m) (Fin m) Ψ)
    (hb : ∀ v, ‖scaledDerivationAddMulVec D l U v‖ ≤ ‖v‖) : ‖spl_T D l U hb‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by rw [one_mul]; exact hb v)

theorem spl_pow_diff (D : Derivation CC Ψ Ψ) (l : CC) (U : Matrix (Fin m) (Fin m) Ψ) (μ : ℝ)
    (hμ : 0 ≤ μ) (hD : ∀ f, ‖D f‖ ≤ μ * ‖f‖) (hU : ∀ i j, ‖U i j‖ ≤ 1)
    (hb : ∀ v, ‖scaledDerivationAddMulVec D l U v‖ ≤ ‖v‖) (k : ℕ) (v : Fin m → Ψ) :
    ‖((spl_T D l U hb) ^ k) v - (U ^ k) *ᵥ v‖ ≤ ‖l‖⁻¹ * μ * ‖v‖ := by
  induction k with
  | zero =>
    simp only [pow_zero, ContinuousLinearMap.one_apply, Matrix.one_mulVec, sub_self, norm_zero]
    positivity
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ← Matrix.mulVec_mulVec]
    have e : spl_T D l U hb ((spl_T D l U hb ^ k) v) - U *ᵥ ((U ^ k) *ᵥ v) =
        spl_T D l U hb ((spl_T D l U hb ^ k) v - (U ^ k) *ᵥ v) + spl_E D l ((U ^ k) *ᵥ v) := by
      rw [map_sub]; simp only [spl_T_apply]; abel
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hb _).trans ih) ?_)
    exact (spl_E_le D l μ hμ hD _).trans
      (mul_le_mul_of_nonneg_left (spl_pow_mulVec_le U hU k v) (by positivity))

theorem spl_aeval_T (A : (Fin m → Ψ) →L[CC] (Fin m → Ψ)) (p : CC[X]) (v : Fin m → Ψ) :
    (aeval A p) v = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (A ^ k) v := by
  rw [aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
  rfl

theorem spl_aeval_U {R : Type} [CommRing R] [Algebra R Ψ] (U : Matrix (Fin m) (Fin m) Ψ) (p : R[X])
    (v : Fin m → Ψ) :
    (aeval U p) *ᵥ v = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • ((U ^ k) *ᵥ v) := by
  rw [aeval_eq_sum_range, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mulVec]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
