import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.CyclotomicTwistNorm
open ArtinAllFieldsProofs.PotentialDiagonalisability
variable {p : ℕ} [Fact p.Prime]

theorem epsPow_inv_near (g : PadicHodge.Γ p) (k : ℕ)
    (hg : (p : ℤ_[p]) ∣ ((ArtinAllFields.EF.EveryFieldAutomorphy.epsL g : ℤ_[p]ˣ) : ℤ_[p]) - 1) :
    ‖(((epsPow k g)⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) - 1‖ < 1 := by
  set u : ℤ_[p] := ((ArtinAllFields.EF.EveryFieldAutomorphy.epsL g : ℤ_[p]ˣ) : ℤ_[p]) with hu
  have hc : ((epsPow k g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) = algebraMap ℤ_[p] (PadicHodge.Qp p) (u ^ k) := by
    simp [epsPow, u, map_pow]
  have nA : ∀ z : ℤ_[p], ‖algebraMap ℤ_[p] (PadicHodge.Qp p) z‖ = ‖z‖ := by
    intro z
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicHodge.Qp p), PadicAlgCl.norm_extends]
    rfl
  have d1 : (p : ℤ_[p]) ∣ u ^ k - 1 := by
    have := sub_dvd_pow_sub_pow u 1 k
    rw [one_pow] at this
    exact hg.trans this
  have n1 : ‖u ^ k - 1‖ < 1 := PadicInt.norm_lt_one_iff_dvd _ |>.2 d1
  have nu : ‖u ^ k‖ = 1 := by
    rw [norm_pow]
    have : ‖u‖ = 1 := PadicInt.isUnit_iff.1 (ArtinAllFields.EF.EveryFieldAutomorphy.epsL g).isUnit
    rw [this, one_pow]
  set c : (PadicHodge.Qp p)ˣ := epsPow k g
  have hcn : ‖(c : PadicHodge.Qp p)‖ = 1 := by rw [hc, nA, nu]
  have e : (((c⁻¹ : (PadicHodge.Qp p)ˣ)) : PadicHodge.Qp p) - 1 =
      - ((c : PadicHodge.Qp p) - 1) * ((c⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := by
    rw [neg_mul, sub_mul, Units.mul_inv, one_mul]; ring
  rw [e, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, hcn, inv_one, mul_one, hc,
    ← map_one (algebraMap ℤ_[p] (PadicHodge.Qp p)), ← map_sub, nA]
  exact n1

theorem scalar_mul_res {n : ℕ} (c : PadicHodge.Qp p) (hc : ‖c - 1‖ < 1) (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p))
    (hA : ∀ i j, ‖(A - 1) i j‖ < 1) : ∀ i j, ‖(Matrix.scalar (Fin n) c * A - 1) i j‖ < 1 := by
  intro i j
  have hc1 : ‖c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le hc.le le_rfl)
  have e : (Matrix.scalar (Fin n) c * A - 1) i j =
      c * (A - 1) i j + (c - 1) * (1 : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j := by
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_mul]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖c‖ * ‖(A - 1) i j‖ ≤ 1 * ‖(A - 1) i j‖ := by gcongr
      _ < 1 := by rw [one_mul]; exact hA i j
  · rw [norm_mul]
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq, norm_one, mul_one]; exact hc
    · rw [Matrix.one_apply_ne h, norm_zero, mul_zero]; exact zero_lt_one


end ArtinAllFieldsProofs.CyclotomicTwistNorm
