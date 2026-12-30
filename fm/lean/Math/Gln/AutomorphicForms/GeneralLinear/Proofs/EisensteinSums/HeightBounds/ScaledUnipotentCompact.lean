import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.Adelic
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Decompositions
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HeightBounds.DenominatorBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightCounting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

section
variable {R : Type} [CommRing R] {n i : ℕ}
theorem blockUnipotent_mul_diagonal (t : Fin n → Rˣ) (x : Blk n i → R) :
    uni x * dg t = dg t * uni fun p => (((t p.1.1)⁻¹ * t p.1.2 : Rˣ) : R) * x p := Units.ext (by
  simp only [uni, Units.val_mul, add_mul, mul_add, one_mul, mul_one, add_right_inj]
  refine Matrix.ext fun a b => ?_
  simp only [dg, diagonal_mul, mul_diagonal, blk, Matrix.of_apply]
  split_ifs <;> simp [← mul_assoc, mul_comm (x _)])
theorem uni_ent (x : Blk n i → R) (p : Blk n i) : (uni x : GL (Fin n) R).val p.1.1 p.1.2 = x p := by
  have hne : p.1.1 ≠ p.1.2 := fun h => by have := p.2; rw [h] at this; omega
  show (1 + blk x : Matrix _ _ R) p.1.1 p.1.2 = x p
  simp [blk, Matrix.one_apply_ne hne, p.2.1, p.2.2]
end

variable {k : Type} [Field k] [NumberField k] {n i : ℕ}

theorem cont_uni : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, Matrix.of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

variable (k n i) in
def UnitBoxUnipotentSet : Set (G k n) := (uni : (Blk n i → Ad k) → G k n) '' Set.univ.pi fun _ => box 1

theorem isCompact_unitBoxUnipotentSet (hx : St_box) : IsCompact (UnitBoxUnipotentSet k n i) :=
  (isCompact_univ_pi fun _ => hx k 1).image cont_uni

theorem rat_uni (ξ : Blk n i → k) : (rat (uni ξ) : G k n) = uni fun p => algebraMap k (Ad k) (ξ p) :=
  GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk.map_uni (algebraMap k (Ad k)) ξ

def xx (i : ℕ) (B : ℝ) (a : Fin n) : ℝ := if a.val < i then 0 else -B

theorem scalingExponent_sub_le (B : ℝ) (hB : 0 ≤ B) (a b : Fin n) : xx i B a - xx i B b ≤ B := by
  unfold xx; split_ifs <;> linarith

theorem norm_natCast_mixedSpace_le (N : ℕ) : ‖(N : EE k)‖ ≤ N := by
  have := GeneralLinearForms.GodementJacquet.AdelicHeight.norm_algebraMap_EE_le_abs (k := k) (N : ℝ)
  rwa [map_natCast, Nat.abs_cast] at this

theorem conj_mem (L : IdeleLogNormProperties k) (ξ : Blk n i → k) (m N : ℕ) (hm : 1 ≤ m) (hN : N ≤ m)
    (hI : ∀ p, IsIntegralAdele₂ ((N : Ad k) * algebraMap k (Ad k) (ξ p))) (hA : ∀ p, ‖pinf (algebraMap k (Ad k) (ξ p))‖ ≤ m) :
    (dg fun a => zr k (xx i (2 * Module.finrank ℚ k * Real.log m) a))⁻¹ * rat (uni fun p => (N : k) * ξ p) *
      dg (fun a => zr k (xx i (2 * Module.finrank ℚ k * Real.log m) a)) ∈ UnitBoxUnipotentSet k n i := by
  set B : ℝ := 2 * Module.finrank ℚ k * Real.log m with hB
  have hd : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have z0 : zr k 0 = 1 := by
    have := L.zr'.2 0 0
    rw [add_zero] at this
    simpa using this
  rw [rat_uni, mul_assoc, blockUnipotent_mul_diagonal, inv_mul_cancel_left]
  refine ⟨_, fun p _ => ?_, rfl⟩
  have e1 : xx (n := n) i B p.1.1 = 0 := if_pos p.2.1
  have e2 : xx (n := n) i B p.1.2 = -B := if_neg (not_lt.2 p.2.2)
  simp only [e1, e2, z0, inv_one, one_mul, map_mul, map_natCast]
  obtain ⟨-, h1, h2⟩ := L.zr (-B)
  refine ⟨?_, fun v => ?_⟩
  · rw [map_mul, h1, map_mul, map_natCast]
    have e3 : -B / Module.finrank ℚ k = -(2 * Real.log m) := by rw [hB]; field_simp
    have e4 : Real.exp (-B / Module.finrank ℚ k) = ((m : ℝ) ^ 2)⁻¹ := by
      rw [e3, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hm0, sq]
    have a1 := GeneralLinearForms.GodementJacquet.AdelicHeight.norm_algebraMap_EE_le_abs (k := k) (Real.exp (-B / Module.finrank ℚ k))
    rw [abs_of_pos (Real.exp_pos _), e4] at a1
    rw [e4]
    have a2 : ‖(N : EE k) * pinf (algebraMap k (Ad k) (ξ p))‖ ≤ (m : ℝ) * m :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_natCast_mixedSpace_le N).trans (by exact_mod_cast hN)) (hA p) (norm_nonneg _) hm0.le)
    calc _ ≤ ((m : ℝ) ^ 2)⁻¹ * ((m : ℝ) * m) := (norm_mul_le _ _).trans (mul_le_mul a1 a2 (norm_nonneg _) (by positivity))
      _ = 1 := by field_simp
  · rw [map_mul, h2 v, one_mul]; exact hI p v

end GeneralLinearForms.Proofs₂.HeightCounting
