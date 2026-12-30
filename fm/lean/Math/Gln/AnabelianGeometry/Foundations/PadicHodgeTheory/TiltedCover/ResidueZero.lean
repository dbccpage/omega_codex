import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Statement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem residue_eq_zero_of_norm_lt_one₄ {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (c : b.O)
    (hc : ‖b.j c‖ < 1) : b.r c = 0 := by
  obtain ⟨⟨-, -, hloc⟩, -, hO, -⟩ := b.ok
  by_contra h
  obtain ⟨u, rfl⟩ := isUnit_of_map_unit b.r c (Ne.isUnit h)
  have h1 : ‖b.j ((u⁻¹ : b.Oˣ) : b.O)‖ ≤ 1 := (hO _).1 (SetLike.coe_mem _)
  have h2 := congrArg (fun z : b.O => ‖b.j (z : Ω)‖) (Units.mul_inv u)
  push_cast at h2
  simp only [map_mul, map_one, norm_mul, norm_one] at h2
  nlinarith [norm_nonneg (b.j ((u : b.O) : Ω)), norm_nonneg (b.j ((u⁻¹ : b.Oˣ) : b.O))]
