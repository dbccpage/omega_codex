import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.Statement
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃
open Polynomial

variable (l : ℕ) [Fact l.Prime]

def ClosedUnitBallSubring₁₄ : Subring ℂ_[l] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def OpenUnitBallIdeal₅ : Ideal (ClosedUnitBallSubring₁₄ l) where
  carrier := {x | ‖(x : ℂ_[l])‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    calc ‖(c : ℂ_[l])‖ * ‖(x : ℂ_[l])‖ ≤ 1 * ‖(x : ℂ_[l])‖ := by gcongr; exact c.2
      _ < 1 := by simpa using hx

theorem mem_openUnitBallIdeal_iff_norm_lt_one {x : ClosedUnitBallSubring₁₄ l} : x ∈ OpenUnitBallIdeal₅ l ↔ ‖(x : ℂ_[l])‖ < 1 := Iff.rfl

instance OpenUnitBallIdealIsMaximal : (OpenUnitBallIdeal₅ l).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_openUnitBallIdeal_iff_norm_lt_one], fun J x hJ hx hxJ => ?_⟩
  have h1 : ‖(x : ℂ_[l])‖ = 1 := le_antisymm x.2 (not_lt.mp hx)
  have hx0 : (x : ℂ_[l]) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hy : ‖(x : ℂ_[l])⁻¹‖ ≤ 1 := by rw [norm_inv, h1, inv_one]
  have : (⟨(x : ℂ_[l])⁻¹, hy⟩ : ClosedUnitBallSubring₁₄ l) * x = 1 := Subtype.ext (by simp [hx0])
  rw [← this]; exact J.mul_mem_left _ hxJ

abbrev UnitBallResidueField := ClosedUnitBallSubring₁₄ l ⧸ OpenUnitBallIdeal₅ l

instance : Field (UnitBallResidueField l) := Ideal.Quotient.field (OpenUnitBallIdeal₅ l)

theorem res_eq_zero {x : ClosedUnitBallSubring₁₄ l} : Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) x = 0 ↔ ‖(x : ℂ_[l])‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem norm_l : ‖(l : ℂ_[l])‖ < 1 := by
  have e : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rw [← e, PadicComplex.norm_extends']
  exact Padic.norm_p_lt_one

instance charP : CharP (UnitBallResidueField l) l := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)]
  have : ((l : ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rw [← map_natCast (Ideal.Quotient.mk (OpenUnitBallIdeal₅ l)), res_eq_zero, this]
  exact norm_l l

end PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃
