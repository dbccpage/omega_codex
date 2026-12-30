import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ConjugatePeriodRatio.RootOfUnity
noncomputable section
namespace ArtinAllFieldsProofs.ConjugateCharacterPeriod
open PadicHodge PadicHodge.W ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime]

def HasQuadraticFieldCoefficients (x : ArtinSoluble.P.BdRScalarExtension p) : Prop :=
  x ∈ Submodule.span ℤ_[p] {y : ArtinSoluble.P.BdRScalarExtension p | ∃ (a : Qp p) (b : BdR p), a ∈ K p ∧ y = a ⊗ₜ b}

variable (p) in
theorem exists_proj : ∃ π : Qp p →ₗ[K p] K p, π 1 = 1 := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (K p) (Qp p))
    (LinearMap.ker_eq_bot.2 (algebraMap (K p) (Qp p)).injective)
  refine ⟨π, ?_⟩
  have := LinearMap.congr_fun hπ 1
  simpa using this

variable (π : Qp p →ₗ[K p] K p)

def pc : Qp p →ₗ[ℤ_[p]] Qp p where
  toFun a := (π a : Qp p)
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by
    have e : ∀ z : Qp p, c • z = (algebraMap ℚ_[p] (K p) (c : ℚ_[p])) • z := fun z => by
      change c • z = ((algebraMap ℚ_[p] (K p) (c : ℚ_[p])) : Qp p) * z
      rw [Algebra.smul_def]; rfl
    rw [e a, π.map_smul, RingHom.id_apply, e]
    rfl

def pr : BdRScalarExtension p →ₗ[ℤ_[p]] BdRScalarExtension p := TensorProduct.map (pc π) .id

theorem coefficientProjection_tmul (a : Qp p) (b : BdR p) : pr π (a ⊗ₜ b) = (π a : Qp p) ⊗ₜ b := rfl

theorem pr_ga_comm (g : Γ p) (x : BdRScalarExtension p) : pr π (ga g x) = ga g (pr π x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y a b => simp only [map_add, a, b]

theorem coefficientProjection_smul {a : Qp p} (ha : a ∈ K p) (x : BdRScalarExtension p) : pr π (a • x) = a • pr π x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c b =>
    rw [TensorProduct.smul_tmul', coefficientProjection_tmul, coefficientProjection_tmul, TensorProduct.smul_tmul']
    refine congrArg (· ⊗ₜ b) ?_
    rw [show a • c = (⟨a, ha⟩ : K p) • c from rfl, π.map_smul]
    rfl
  | add x y u v => simp only [smul_add, map_add, u, v]

theorem proj_mem₂ (x : BdRScalarExtension p) : HasQuadraticFieldCoefficients (pr π x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul a b => exact Submodule.subset_span ⟨_, b, (π a).2, coefficientProjection_tmul π a b⟩
  | add x y u v => rw [map_add]; exact add_mem u v

theorem coefficientProjection_mem_of_mem {x : BdRScalarExtension p} (h : x ∈ ee p) : pr π x ∈ ee p := by
  obtain ⟨n, a, b, hb, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 h
  simp only [map_sum, coefficientProjection_tmul]
  exact sum_mem fun i _ => tmul_mem_ee _ (hb i)

theorem coefficientProjection_one (h : π 1 = 1) : pr π 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, coefficientProjection_tmul, h]; rfl

theorem pr_mul_one_tmul (x : BdRScalarExtension p) (b : BdR p) : pr π (x * (1 ⊗ₜ b)) = pr π x * (1 ⊗ₜ b) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => rw [Algebra.TensorProduct.tmul_mul_tmul, coefficientProjection_tmul, coefficientProjection_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
  | add x y u v => simp only [add_mul, map_add, u, v]

theorem coefficientProjection_mul_of_hasQuadraticFieldCoefficients {t : BdRScalarExtension p} (ht : HasQuadraticFieldCoefficients t) (x : BdRScalarExtension p) : pr π (x * t) = pr π x * t := by
  induction ht using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, b, ha, rfl⟩ := hy
    have : (a ⊗ₜ[ℤ_[p]] b : BdRScalarExtension p) = a • (1 ⊗ₜ b) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, mul_smul_comm, mul_smul_comm, coefficientProjection_smul π ha, pr_mul_one_tmul]
  | zero => simp
  | add y z _ _ u v => simp only [mul_add, map_add, u, v]
  | smul c y _ u => rw [mul_smul_comm, mul_smul_comm, LinearMap.map_smul, u]

theorem exists_coefficientProjection_smul_ne_zero (h : π 1 = 1) {x y : BdRScalarExtension p} (e : y * x = 1) : ∃ a : Qp p, pr π (a • x) ≠ 0 := by
  by_contra n
  simp only [not_exists, not_not] at n
  have : ∀ z, pr π (z * x) = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have : (a ⊗ₜ[ℤ_[p]] b : BdRScalarExtension p) * x = (a • x) * (1 ⊗ₜ b) := by
        rw [smul_mul_assoc, mul_comm x, ← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, pr_mul_one_tmul, n a, zero_mul]
    | add u v a b => rw [add_mul, map_add, a, b, add_zero]
  have := this y
  rw [e, coefficientProjection_one π h] at this
  have := congrArg (cp 1) this
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end ArtinAllFieldsProofs.ConjugateCharacterPeriod
