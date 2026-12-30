import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.FunctionFieldData
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.PlaceValuations
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.QuadraticFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

open H

theorem isAlgClosed_residueField_valuationSubring₈ {Om : Type*} [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p hm hirr => ?_
  have hl : p ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => IsLocalRing.residue_surjective _
  obtain ⟨P, hPm, hPd, hPmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  have hpos : 0 < p.natDegree := Irreducible.natDegree_pos hirr
  have hdeg : (P.map (algebraMap O Om)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hPmon.map _).ne_zero, hPmon.natDegree_map, hPd]
    exact_mod_cast hpos.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral O α := ⟨P, hPmon, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hα⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have h0 : P.eval y = 0 := by
    have h1 := hα
    rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at h1
    exact Subtype.val_injective h1
  rw [← hPm, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]


def NineteenAdicValuationSubring (j : TOm →+* TCp) : ValuationSubring TOm :=
  ((PadicAlgCl.valued 19).v.valuationSubring).comap j

variable {j : TOm →+* TCp}

theorem mem_nineteenAdicValuationSubring_iff {z : TOm} : z ∈ NineteenAdicValuationSubring j ↔ ‖j z‖ ≤ 1 := by
  rw [NineteenAdicValuationSubring, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
    PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem nineteenAdic_norm_le_one (x : NineteenAdicValuationSubring j) : ‖j (x : TOm)‖ ≤ 1 := mem_nineteenAdicValuationSubring_iff.1 x.2

theorem nineteenAdic_isUnit_of_norm_eq_one {x : NineteenAdicValuationSubring j} (h : ‖j (x : TOm)‖ = 1) : IsUnit x := by
  have hx0 : (x : TOm) ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at h; exact zero_ne_one h
  have hinv : (x : TOm)⁻¹ ∈ NineteenAdicValuationSubring j := by
    rw [mem_nineteenAdicValuationSubring_iff, map_inv₀, norm_inv, h, inv_one]
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

theorem nineteenAdic_norm_eq_one_of_isUnit {x : NineteenAdicValuationSubring j} (h : IsUnit x) : ‖j (x : TOm)‖ = 1 := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  have h1 : ‖j (x : TOm)‖ * ‖j (v : TOm)‖ = 1 := by
    rw [← norm_mul, ← map_mul]
    have h5 : (x : TOm) * v = 1 := congrArg Subtype.val hv
    rw [h5, map_one, norm_one]
  have h2 := nineteenAdic_norm_le_one x
  have h3 := nineteenAdic_norm_le_one v
  have h4 : 0 ≤ ‖j (v : TOm)‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg (j (x : TOm)))]

theorem nineteenAdic_residue_eq_of_norm_sub_lt_one {a b : NineteenAdicValuationSubring j} (h : ‖j (a : TOm) - j (b : TOm)‖ < 1) :
    IsLocalRing.residue (NineteenAdicValuationSubring j) a = IsLocalRing.residue (NineteenAdicValuationSubring j) b := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  intro hu
  have := nineteenAdic_norm_eq_one_of_isUnit hu
  rw [show ((a - b : NineteenAdicValuationSubring j) : TOm) = (a : TOm) - b from rfl, map_sub] at this
  linarith

theorem norm_natCast_eq_one_of_not_nineteen_dvd {n : ℕ} (hn : ¬ 19 ∣ n) : ‖(n : TCp)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[19] TCp) n,
    show algebraMap ℚ_[19] TCp (n : ℚ_[19]) = ((n : ℚ_[19]) : PadicAlgCl 19) from rfl,
    PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hn

theorem isUnit_natCast_of_not_nineteen_dvd {n : ℕ} (hn : ¬ 19 ∣ n) : IsUnit (n : NineteenAdicValuationSubring j) := by
  apply nineteenAdic_isUnit_of_norm_eq_one
  rw [show (((n : NineteenAdicValuationSubring j)) : TOm) = (n : TOm) by simp, map_natCast]
  exact norm_natCast_eq_one_of_not_nineteen_dvd hn

end K
end PadicSections

end
