import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.BruhatDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties transposeInverse₃ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' i j : ℕ}

def sqrtDelta (a : GLv v m) (b : GLv v m') : ℂ := ((√(‖a.val.det‖ ^ m' / ‖b.val.det‖ ^ m) : ℝ) : ℂ)
section
variable (a a' : GLv v m) (b b' : GLv v m') (τ : Irr v m) (τ' : Irr v m')
theorem norm_det_pos (g : GLv v n) : 0 < ‖g.val.det‖ := norm_pos_iff.2 g.det_ne_zero
theorem sqrtDelta_eq : sqrtDelta a b = absPow (m' / 2) (GeneralLinearGroup.det a) * absPow (-m / 2) (GeneralLinearGroup.det b) := by
  rw [show (m' / 2 : ℂ) = (m' * (1 / 2) : ℝ) by push_cast; ring, show (-m / 2 : ℂ) = -(m * (1 / 2) : ℝ) by push_cast; ring, absPow_neg, absPow_ofReal, absPow_ofReal, sqrtDelta,
    Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_natCast_mul (norm_nonneg _), Real.rpow_natCast_mul (norm_nonneg _), ofReal_div, div_eq_mul_inv]
  rfl
theorem sqrtDelta_ne_zero : sqrtDelta a b ≠ 0 := sqrtDelta_eq a b ▸ mul_ne_zero (absPow_ne_zero _ _) (absPow_ne_zero _ _)
theorem sqrtDelta_mul : sqrtDelta (a * a') (b * b') = sqrtDelta a b * sqrtDelta a' b' := by simp only [sqrtDelta_eq, map_mul, absPow_mul]; ring
theorem sqrtDelta_swap : sqrtDelta b a = (sqrtDelta a b)⁻¹ := by rw [sqrtDelta, sqrtDelta, ← ofReal_inv, ← Real.sqrt_inv, inv_div]
theorem sqrtDelta_dia_uniformizer {ϖ : (kv v)ˣ} (h : Unif v ϖ) (hi : i ≤ m) (hj : j ≤ m') : sqrtDelta (blockScalarDiagonal i ϖ : GLv v m) (blockScalarDiagonal j ϖ : GLv v m') = ((√(q v) : ℝ) : ℂ) ^ ((j : ℤ) * m - i * m') := by
  have e {n k : ℕ} (hk : k ≤ n) : ‖(blockScalarDiagonal k ϖ : GLv v n).val.det‖ = (q v)⁻¹ ^ k := by
    rw [← norm_unif h, ← norm_pow]; exact congrArg (‖·.val‖) (det_partialScalar hk ϖ)
  have q0 := Real.sqrt_pos.2 (q_pos (v := v))
  rw [sqrtDelta, e hi, e hj, ← ofReal_zpow, ← Real.sqrt_sq (zpow_pos q0 _).le, ← zpow_natCast, ← zpow_natCast _ 2, ← _root_.zpow_mul, mul_comm _ ((2 : ℕ) : ℤ), _root_.zpow_mul, zpow_natCast,
    zpow_natCast, Real.sq_sqrt q_pos.le, zpow_sub₀ q_pos.ne']
  simp only [inv_pow, ← pow_mul, inv_div_inv, ← Nat.cast_mul, zpow_natCast]
theorem levi_eq : levi τ τ' a b = sqrtDelta a b • TensorProduct.map (τ.ρ a) (τ'.ρ b) := rfl
theorem levi_tmul (x y) : levi τ τ' a b (x ⊗ₜ y) = sqrtDelta a b • (τ.ρ a x ⊗ₜ τ'.ρ b y) := rfl
theorem levi_mul : levi τ τ' (a * a') (b * b') = levi τ τ' a b * levi τ τ' a' b' := by simp only [levi_eq, sqrtDelta_mul, map_mul, TensorProduct.map_mul, smul_mul_smul_comm]
theorem levi_one : levi τ τ' 1 1 = 1 := by simp [levi, TensorProduct.map_one]
def leviRep : Representation ℂ (GLv v m × GLv v m') (τ.V ⊗[ℂ] τ'.V) := ⟨⟨fun p => levi τ τ' p.1 p.2, levi_one τ τ'⟩, fun _ _ => levi_mul ..⟩
theorem leviRep_apply : leviRep τ τ' (a, b) = levi τ τ' a b := rfl
theorem levi_bijective : Function.Bijective (levi τ τ' a b) := (leviRep τ τ').apply_bijective (a, b)
variable {a b}
theorem sqrtDelta_unit (ha : ‖a.val.det‖ = 1) (hb : ‖b.val.det‖ = 1) : sqrtDelta a b = 1 := by simp [sqrtDelta, ha, hb]
theorem sqrtDelta_stage {r : ℕ} {h₁ : i + j = m} {h₂ : j + m' = r} {a₁ : GLv v i} {a₂ : GLv v j} {c : GLv v r} (A : Blocks h₁ a a₁ a₂) (C : Blocks h₂ c a₂ b) :
    sqrtDelta a b * sqrtDelta a₁ a₂ = sqrtDelta a₁ c * sqrtDelta a₂ b := by
  subst h₁ h₂
  simp only [sqrtDelta_eq, A.det', C.det', absPow_mul, Nat.cast_add, neg_add, add_div, absPow_add]; ring
theorem levi_unit (ha : ‖a.val.det‖ = 1) (hb : ‖b.val.det‖ = 1) : levi τ τ' a b = TensorProduct.map (τ.ρ a) (τ'.ρ b) := by rw [levi_eq, sqrtDelta_unit ha hb, one_smul]
end

end GeneralLinearForms.LocalBijection
