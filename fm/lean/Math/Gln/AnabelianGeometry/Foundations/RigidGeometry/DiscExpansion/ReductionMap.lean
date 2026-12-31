import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.LaurentShift
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace UnitCoefficientShift
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)

theorem unit_norm {c : b.O} (hc : IsUnit c) : ‖b.j c‖ = 1 := by
  obtain ⟨u, rfl⟩ := hc
  have h1 : ‖b.j (u : b.O)‖ ≤ 1 := (b.ok.2.2.1 _).1 (u : b.O).2
  have h2 : ‖b.j ((u⁻¹ : b.Oˣ) : b.O)‖ ≤ 1 := (b.ok.2.2.1 _).1 ((u⁻¹ : b.Oˣ) : b.O).2
  have h3 : ((u : b.O) : Ω) * (((u⁻¹ : b.Oˣ) : b.O) : Ω) = 1 := by
    have h := congrArg Subtype.val u.mul_inv
    exact_mod_cast h
  have h4 : ‖b.j (u : b.O)‖ * ‖b.j ((u⁻¹ : b.Oˣ) : b.O)‖ = 1 := by
    rw [← norm_mul, ← map_mul, h3, map_one, norm_one]
  refine le_antisymm h1 ?_
  calc (1 : ℝ) = ‖b.j (u : b.O)‖ * ‖b.j ((u⁻¹ : b.Oˣ) : b.O)‖ := h4.symm
    _ ≤ ‖b.j (u : b.O)‖ := mul_le_of_le_one_right (norm_nonneg _) h2

theorem r_eq_zero_iff (c : b.O) : b.r c = 0 ↔ ‖b.j c‖ < 1 := by
  constructor
  · intro h
    by_contra hn'
    have hn := not_lt.1 hn'
    have h1 : ‖b.j c‖ = 1 := le_antisymm ((b.ok.2.2.1 _).1 c.2) hn
    have hc0 : (c : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    have hinv : (c : Ω)⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
    have hu : IsUnit c := IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : b.O)) (Subtype.ext (by simp [hc0]))
    have := hu.map b.r
    rw [h] at this
    exact not_isUnit_zero this
  · intro h
    by_contra hn
    have hu : IsUnit (b.r c) := isUnit_iff_ne_zero.2 hn
    have := b.ok.1.2.2
    have hcu : IsUnit c := isUnit_of_map_unit b.r c hu
    rw [unit_norm b hcu] at h
    exact lt_irrefl _ h

variable {B : Type} [Field B] [Algebra κ B] {rd : ℂ_[l] → B} (h1 : ∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c))
include h1

theorem reduction_eq_of_norm_sub_lt_one {c c' : b.O} (h : ‖b.j c - b.j c'‖ < 1) : rd (b.j c) = rd (b.j c') := by
  suffices hr : b.r c = b.r c' by rw [h1, h1, hr]
  rw [← sub_eq_zero, ← map_sub]
  exact (r_eq_zero_iff b _).2 (by simpa [map_sub] using h)

theorem reduction_add₄ (c c' : b.O) : rd (b.j c + b.j c') = rd (b.j c) + rd (b.j c') := by
  have : b.j c + b.j c' = b.j ((c + c' : b.O) : Ω) := by simp [map_add]
  rw [this, h1, h1, h1, map_add, map_add]

theorem reduction_mul₆ (c c' : b.O) : rd (b.j c * b.j c') = rd (b.j c) * rd (b.j c') := by
  have : b.j c * b.j c' = b.j ((c * c' : b.O) : Ω) := by simp [map_mul]
  rw [this, h1, h1, h1, map_mul, map_mul]

theorem reduction_zero₆ : rd 0 = 0 := by
  have := h1 0
  simpa using this

theorem reduction_one₅ : rd 1 = 1 := by
  have := h1 1
  simpa using this

theorem reduction_eq_zero_of_norm_lt_one {c : b.O} (h : ‖b.j c‖ < 1) : rd (b.j c) = 0 := by
  rw [h1, (r_eq_zero_iff b c).2 h, map_zero]
end UnitCoefficientShift
end PadicSections.G.LocalCurveModels
