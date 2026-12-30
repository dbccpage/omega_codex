import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeMaps.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {l : ℕ} [Fact l.Prime]

theorem residueReduction_eq_residue {v : Valuation (PadicAlgCl l) NNReal} {y : PadicAlgCl l} (h : v y ≤ 1) :
    residueReduction v y = IsLocalRing.residue v.valuationSubring ⟨y, h⟩ := by
  unfold residueReduction; rw [dif_pos h]

theorem mem_maximalIdeal_valuationSubring_iff_lt_one {v : Valuation (PadicAlgCl l) NNReal} (y : v.valuationSubring) :
    y ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ v (y : PadicAlgCl l) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hu
    have hle : v (y : PadicAlgCl l) ≤ 1 := y.2
    refine lt_of_le_of_ne hle fun h1 => hu ?_
    have hy0 : (y : PadicAlgCl l) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : v ((y : PadicAlgCl l)⁻¹) ≤ 1 := by rw [map_inv₀, h1, inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, ?_⟩
    apply Subtype.ext
    show (y : PadicAlgCl l) * (y : PadicAlgCl l)⁻¹ = 1
    exact mul_inv_cancel₀ hy0
  · intro hlt hu
    obtain ⟨z, hz⟩ := hu.exists_right_inv
    have h1 : v ((y : PadicAlgCl l) * (z : PadicAlgCl l)) = 1 := by
      have : (y : PadicAlgCl l) * (z : PadicAlgCl l) = 1 := by
        have := congrArg Subtype.val hz; simpa using this
      rw [this, map_one]
    rw [map_mul] at h1
    have hz1 : v (z : PadicAlgCl l) ≤ 1 := z.2
    have : v (y : PadicAlgCl l) * v (z : PadicAlgCl l) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hz1) hlt
    rw [h1] at this; exact lt_irrefl _ this

theorem residueReduction_eq_iff {v : Valuation (PadicAlgCl l) NNReal} {y y' : PadicAlgCl l} (h : v y ≤ 1)
    (h' : v y' ≤ 1) : residueReduction v y = residueReduction v y' ↔ v (y - y') < 1 := by
  rw [residueReduction_eq_residue h, residueReduction_eq_residue h', ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact mem_maximalIdeal_valuationSubring_iff_lt_one (v := v) (⟨y, h⟩ - ⟨y', h'⟩)

theorem residueReduction_eq_zero_iff {v : Valuation (PadicAlgCl l) NNReal} {y : PadicAlgCl l} (h : v y ≤ 1) :
    residueReduction v y = 0 ↔ v y < 1 := by
  have h0 : residueReduction v (0 : PadicAlgCl l) = 0 := by
    rw [residueReduction_eq_residue (by simp)]; exact (IsLocalRing.residue_eq_zero_iff _).2 (Ideal.zero_mem _)
  rw [← h0, residueReduction_eq_iff h (by simp), sub_zero]

theorem residueReduction_one (v : Valuation (PadicAlgCl l) NNReal) : residueReduction v 1 = 1 := by
  rw [residueReduction_eq_residue (by simp)]; exact map_one _

theorem residueReduction_zero (v : Valuation (PadicAlgCl l) NNReal) : residueReduction v 0 = 0 := by
  rw [residueReduction_eq_residue (by simp)]; exact map_zero _

theorem residueReduction_mul {v : Valuation (PadicAlgCl l) NNReal} {y y' : PadicAlgCl l} (h : v y ≤ 1)
    (h' : v y' ≤ 1) : residueReduction v (y * y') = residueReduction v y * residueReduction v y' := by
  have hm : v (y * y') ≤ 1 := by rw [map_mul]; exact mul_le_one' h h'
  rw [residueReduction_eq_residue h, residueReduction_eq_residue h', residueReduction_eq_residue hm, ← map_mul]; rfl

theorem residueReduction_add {v : Valuation (PadicAlgCl l) NNReal} {y y' : PadicAlgCl l} (h : v y ≤ 1)
    (h' : v y' ≤ 1) : residueReduction v (y + y') = residueReduction v y + residueReduction v y' := by
  have hm : v (y + y') ≤ 1 := le_trans (v.map_add _ _) (max_le h h')
  rw [residueReduction_eq_residue h, residueReduction_eq_residue h', residueReduction_eq_residue hm, ← map_add]; rfl

theorem residueReduction_sub {v : Valuation (PadicAlgCl l) NNReal} {y y' : PadicAlgCl l} (h : v y ≤ 1)
    (h' : v y' ≤ 1) : residueReduction v (y - y') = residueReduction v y - residueReduction v y' := by
  have hm : v (y - y') ≤ 1 := le_trans (v.map_sub _ _) (max_le h h')
  rw [residueReduction_eq_residue h, residueReduction_eq_residue h', residueReduction_eq_residue hm, ← map_sub]; rfl

theorem residueReduction_pow {v : Valuation (PadicAlgCl l) NNReal} {y : PadicAlgCl l} (h : v y ≤ 1)
    (n : ℕ) : residueReduction v (y ^ n) = residueReduction v y ^ n := by
  induction n with
  | zero => simp [residueReduction_one]
  | succ n ih =>
    rw [pow_succ, residueReduction_mul (by rw [map_pow]; exact pow_le_one₀ zero_le h) h, ih, pow_succ]

theorem residueReduction_ne_zero {v : Valuation (PadicAlgCl l) NNReal} {y : PadicAlgCl l} (h : v y = 1) :
    residueReduction v y ≠ 0 := by
  rw [Ne, residueReduction_eq_zero_iff h.le, h]; exact lt_irrefl _

theorem residueReduction_inv {v : Valuation (PadicAlgCl l) NNReal} {y : PadicAlgCl l} (h : v y = 1) :
    residueReduction v y⁻¹ = (residueReduction v y)⁻¹ := by
  have hi : v y⁻¹ = 1 := by rw [map_inv₀, h, inv_one]
  have hy0 : y ≠ 0 := by intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  have e := residueReduction_mul h.le hi.le
  rw [mul_inv_cancel₀ hy0, residueReduction_one] at e
  exact (eq_inv_of_mul_eq_one_right e.symm)

theorem residueReduction_zpow {v : Valuation (PadicAlgCl l) NNReal} {y : PadicAlgCl l} (h : v y = 1)
    (n : ℤ) : residueReduction v (y ^ n) = residueReduction v y ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, residueReduction_pow h.le]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      residueReduction_inv (by rw [map_pow, h, one_pow]), residueReduction_pow h.le]

theorem charP_padicResidueField {v : Valuation (PadicAlgCl l) NNReal} {p : ℕ} (hp : p.Prime)
    (hv : v (p : PadicAlgCl l) < 1) : CharP (PadicAlgClValuationResidueField v) p := by
  have hp' : residueReduction v (p : PadicAlgCl l) = 0 := (residueReduction_eq_zero_iff hv.le).2 hv
  have hc : ((p : ℕ) : PadicAlgClValuationResidueField v) = 0 := by
    have : residueReduction v (p : PadicAlgCl l) = ((p : ℕ) : PadicAlgClValuationResidueField v) := by
      rw [residueReduction_eq_residue hv.le]
      have : (⟨(p : PadicAlgCl l), hv.le⟩ : v.valuationSubring) = (p : v.valuationSubring) := by
        apply Subtype.ext; simp
      rw [this, map_natCast]
    rw [← this, hp']
  have := (CharP.charP_iff_prime_eq_zero hp).2 hc
  exact this

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
