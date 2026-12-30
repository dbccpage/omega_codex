import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.IntegralCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section ME
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem exists_integer_eq_of_mem_integerSubring (b : ConstantFieldWithResidueMap l Ω κ) {c : ℂ_[l]} (hc : c ∈ IntegerSubring₃ k) : ∃ d : b.O, b.j (d : Ω) = c := by
  have hck := mem_field_of_mem_integerSubring hc
  have hn := norm_le_one_of_mem_integerSubring hc
  haveI : FiniteDimensional ℚ_[l] k.1 := k.2
  have halg : IsAlgebraic ℚ_[l] c := by
    have h1 : IsAlgebraic ℚ_[l] (⟨c, hck⟩ : k.1) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).1 h1
  obtain ⟨d₀, hd₀⟩ := (b.ok.2.2.2 c).2 halg
  exact ⟨⟨d₀, (b.ok.2.2.1 d₀).2 (by rw [hd₀]; exact hn)⟩, hd₀⟩

theorem norm_eq_one_of_residue_ne_zero₃ (b : ConstantFieldWithResidueMap l Ω κ) (d : b.O) (hd : b.r d ≠ 0) : ‖b.j (d : Ω)‖ = 1 := by
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  have hmem := b.ok.2.2.1
  obtain ⟨u, hu⟩ := isUnit_of_map_unit b.r d (Ne.isUnit hd)
  have e1 : ‖b.j ((u : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u : b.O).2
  have e2 : ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u⁻¹ : b.Oˣ).1.2
  have e3 : ‖b.j ((u : b.O) : Ω)‖ * ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one, norm_one]
  rw [← hu]
  nlinarith [norm_nonneg (b.j ((u : b.O) : Ω)), norm_nonneg (b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)),
    mul_nonneg (norm_nonneg (b.j ((u : b.O) : Ω))) (sub_nonneg.2 e2)]

theorem tilt_coeffMap_eq_algebraMap_residue (U : TiltedModelCover X Y) {c : ℂ_[l]} (hc : c ∈ IntegerSubring₃ k) (d : b.O) (hd : b.j (d : Ω) = c) :
    U.C.ι ⟨c, hc⟩ = algebraMap κ B (b.r d) := by
  rw [U.xt.2.2.1, ← U.xt.2.1 d]
  simp [hd]

theorem tilt_coeffMap_eq_zero_of_norm_lt_one (U : TiltedModelCover X Y) {c : ℂ_[l]} (hc : c ∈ IntegerSubring₃ k) (h : ‖c‖ < 1) : U.C.ι ⟨c, hc⟩ = 0 := by
  obtain ⟨d, hd⟩ := exists_integer_eq_of_mem_integerSubring b hc
  rw [tilt_coeffMap_eq_algebraMap_residue U hc d hd]
  by_contra hne
  have h1 : b.r d ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  have h2 := norm_eq_one_of_residue_ne_zero₃ b d h1
  rw [hd] at h2
  linarith

theorem norm_algebraMap_residue_eq_one (Y : TiltedEllipticCover E B) (d : b.O) (h : ‖b.j (d : Ω)‖ = 1) : ‖algebraMap κ B (b.r d)‖ = 1 := by
  have h1 := (Y.tt.1.ul.2.2.2.2 d).1
  have h2 := (Y.tt.1.iv.1 (algebraMap κ B (b.r d))).1
  rw [← h2]
  exact norm_eq_one_of_norm_sub_lt_one₄ h h1

theorem norm_tilt_coeffMap_eq_one (U : TiltedModelCover X Y) {c : ℂ_[l]} (hc : c ∈ IntegerSubring₃ k) (h : ‖c‖ = 1) : ‖U.C.ι ⟨c, hc⟩‖ = 1 := by
  obtain ⟨d, hd⟩ := exists_integer_eq_of_mem_integerSubring b hc
  rw [tilt_coeffMap_eq_algebraMap_residue U hc d hd]
  exact norm_algebraMap_residue_eq_one Y d (by rw [hd]; exact h)
end ME

end PadicSections.G.LocalCurveModels
