import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.OrthogonalForms
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BumpInduction.MatrixNormalForms
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

theorem r1 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (e w : ι → K) (h : 1 + w ⬝ᵥ e ≠ 0) :
    (1 + vecMulVec e w) * (1 - (1 + w ⬝ᵥ e)⁻¹ • vecMulVec e w) = 1 ∧ (1 - (1 + w ⬝ᵥ e)⁻¹ • vecMulVec e w) * (1 + vecMulVec e w) = 1 := by
  have E : vecMulVec e w * vecMulVec e w = (w ⬝ᵥ e) • vecMulVec e w := by
    rw [vecMulVec_mul_vecMulVec]
    ext a b; simp [vecMulVec_apply]; ring
  have c : (1 + w ⬝ᵥ e)⁻¹ * (1 + w ⬝ᵥ e) = 1 := inv_mul_cancel₀ h
  have k : vecMulVec e w - (1 + w ⬝ᵥ e)⁻¹ • vecMulVec e w - ((1 + w ⬝ᵥ e)⁻¹ * (w ⬝ᵥ e)) • vecMulVec e w = 0 := by
    rw [← one_smul K (vecMulVec e w), smul_smul, smul_smul, ← sub_smul, ← sub_smul]
    have : (1 : K) - (1 + w ⬝ᵥ e)⁻¹ * 1 - (1 + w ⬝ᵥ e)⁻¹ * (w ⬝ᵥ e) * 1 = 1 - (1 + w ⬝ᵥ e)⁻¹ * (1 + w ⬝ᵥ e) := by ring
    rw [this, c, sub_self, zero_smul]
  constructor
  · rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, mul_smul_comm, E, smul_smul]
    rw [← sub_eq_zero, ← k]; abel
  · rw [mul_add, sub_mul, sub_mul, one_mul, mul_one, one_mul, smul_mul_assoc, E, smul_smul]
    rw [← sub_eq_zero, ← k]; abel

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem um (B : AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := ((B.nrm v x).2.2 y).2

theorem um1 (B : AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) (h : ‖x‖ < 1) : ‖1 + x‖ = 1 := by
  apply le_antisymm
  · exact (um B v 1 x).trans (by simp [h.le])
  · have := um B v (1 + x) (-x)
    rw [add_neg_cancel_right, norm_one, norm_neg] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 h)

theorem dec (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {v : Pl k} (M : MatApi (v.adicCompletion k) n) (hn : 0 < n) {t : v.adicCompletion k} (ht : ‖t‖ < 1)
    (x : GL (Fin n) (v.adicCompletion k)) (hx : ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ ‖t‖) : ∃ p κ, IsUnipotentFromRow (n - 1) p ∧ κ ∈ PrincipalCongruenceSubgroup₉ v n t ∧ x = p * κ := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  set e : Fin (l + 1) → v.adicCompletion k := lastRow₄ 1 with he
  have e1 : e = Pi.single (.last l) 1 := GeneralLinearForms.Proofs₂.BumpFunctionInduction.e1
  set w := lastRow₄ x - e with hw
  have hwn : ∀ i, ‖w i‖ ≤ ‖t‖ := hx
  have hen : ∀ i, ‖e i‖ ≤ 1 := fun i => by rw [e1, Pi.single_apply]; split_ifs <;> simp
  have d : w ⬝ᵥ e = w (.last l) := by rw [e1]; simp
  have nd : ‖1 + w ⬝ᵥ e‖ = 1 := by rw [d]; exact um1 B v _ ((hwn _).trans_lt ht)
  have h0 : 1 + w ⬝ᵥ e ≠ 0 := fun h => by rw [h] at nd; simp at nd
  let κ : GL (Fin (l + 1)) (v.adicCompletion k) := ⟨_, _, (r1 e w h0).1, (r1 e w h0).2⟩
  have hE : ∀ a b, ‖vecMulVec e w a b‖ ≤ ‖t‖ := fun a b => by
    rw [vecMulVec_apply, norm_mul]
    calc _ ≤ 1 * ‖t‖ := mul_le_mul (hen a) (hwn b) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h1 : ∀ a b : Fin (l + 1), ‖(1 : Matrix _ _ (v.adicCompletion k)) a b‖ ≤ 1 := fun a b => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hκ : κ ∈ PrincipalCongruenceSubgroup₉ v (l + 1) t := by
    refine ⟨(C.ko v κ).2 fun a b => ⟨?_, ?_⟩, fun a b => ?_⟩
    · show ‖(1 + vecMulVec e w) a b‖ ≤ 1
      rw [Matrix.add_apply]
      exact (um B v _ _).trans (max_le (h1 a b) ((hE a b).trans ht.le))
    · show ‖(1 - (1 + w ⬝ᵥ e)⁻¹ • vecMulVec e w) a b‖ ≤ 1
      rw [sub_eq_add_neg, Matrix.add_apply]
      refine (um B v _ _).trans (max_le (h1 a b) ?_)
      rw [Matrix.neg_apply, norm_neg, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, nd, inv_one, one_mul]
      exact (hE a b).trans ht.le
    · show ‖((1 + vecMulVec e w) - 1) a b‖ ≤ _
      rw [add_sub_cancel_left]; exact hE a b
  have lk : e ᵥ* κ.val = lastRow₄ x := by
    show e ᵥ* (1 + vecMulVec e w) = _
    rw [vecMul_add, vecMul_one, vecMul_vecMulVec]
    have : e ⬝ᵥ e = 1 := by rw [e1]; simp
    rw [this, one_smul, hw]; abel
  refine ⟨x * κ⁻¹, κ, ((M.z0 _).2.2.2.2.2.1 hn).2 ?_, hκ, by simp⟩
  rw [M.lrow, ← lk, vecMul_vecMul, Units.mul_inv, vecMul_one]

end GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
