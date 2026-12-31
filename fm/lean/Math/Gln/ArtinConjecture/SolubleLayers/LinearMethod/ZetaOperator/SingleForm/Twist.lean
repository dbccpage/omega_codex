import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Stage
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Tame
noncomputable section
open Filter NumberField Polynomial
namespace ArtinSoluble.L.Op.SingleFormEigenvalue
open Fam
open ArtinGalois.Z (FiniteAdeles₈ Under)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {π : Z.Form} {ν χ : GQ → ℂ_[p]} {k : GQ → ℤ}

theorem sum_wt {𝒱 : Loc.Weight W.N} (h : 𝒱.IsBasic W) : ∑ i, 𝒱.wt i = 0 := by
  have := Fintype.sum_equiv Fin.revPerm 𝒱.wt (-𝒱.wt ·) fun i => by
    have : (i.rev.val : ℤ) = 2 * W.b - i.val := by have := i.2; have : W.N = 2 * W.b + 1 := rfl; rw [Fin.val_rev]; omega
    simp only [h _, Fin.revPerm_apply, Fin.rev_rev, Basic.wt, Basic.top, this]; push_cast; ring
  rw [Finset.sum_neg_distrib] at this
  exact CharZero.eq_neg_self_iff.1 this

theorem cancel (x z : ℂ_[p]ˣ) (ε : ℤˣ) {q : ℂ_[p]} (q0 : q ≠ 0) (n : ℕ) (a b : ℂ_[p]) :
    (x⁻¹ ^ n).val * (-(ε : ℤ) * z⁻¹.val * q) * ((ε : ℤ) * (-(z * x ^ n).val / q * a) * b) = a * b := by
  rw [inv_pow]
  obtain rfl | rfl := Int.units_eq_one_or ε <;> push_cast <;> field_simp

variable (hπ : IsBasic B W π) (hν : HasWt B π.G ν 0)
include hπ hν

theorem hasWt_cancel (h : HasWt B π.G (ν * χ) k) : HasWt B π.G χ k := by
  have := (hν.zpow hπ.le_E (-1)).mul hπ.le_E h
  rw [smul_zero, zero_add] at this
  refine this.congr fun g m => ?_
  have : ν g ≠ 0 := left_ne_zero_of_mul_eq_one (b := ν g⁻¹) (by rw [← hν.isChar.mul _ m _ (inv_mem m), mul_inv_cancel, hν.isChar.one])
  simp [this]

theorem twist_twist_eq (h : HasWt B π.G χ k) : twist B (twist B π ν) χ = twist B π (ν * χ) := by
  have t := Aut.isTwist hν
  have c (H : ℂ_[p][X]) φ : (H.comp (.C (ν φ) * .X)).comp (.C (χ φ) * .X) = H.comp (.C ((ν * χ) φ) * .X) := by simp [comp_assoc, mul_assoc]
  refine congrArg (@Classical.epsilon _ ⟨π⟩) (_root_.funext fun f => propext ⟨fun a => ⟨a.field.trans t.field, ?_, ?_⟩, fun a => ⟨a.field.trans t.field.symm, ?_, ?_⟩⟩)
  · exact (Aut.isTwist (hν.mul hπ.le_E h)).alg
  · filter_upwards [a.frob, t.frob] with v a b φ fr
    rw [a φ (t.field ▸ fr), b φ fr, c]
  · rw [t.field]; exact (Aut.isTwist h).alg
  · rw [t.field]
    filter_upwards [a.frob, t.frob] with v a b φ fr
    rw [a φ fr, b φ fr, c]

end ArtinSoluble.L.Op.SingleFormEigenvalue
