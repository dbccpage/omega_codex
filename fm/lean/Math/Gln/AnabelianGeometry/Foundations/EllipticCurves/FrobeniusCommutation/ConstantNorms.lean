import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.FrobeniusPoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

theorem constant_norms_and_sub_mem_nearOrigin_iff (hG1 : G1) {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) :
    ‖(E.la : ℂ_[l])‖ = 1 ∧ ‖(E.la : ℂ_[l]) - 1‖ = 1 ∧ ‖(2 : ℂ_[l])‖ = 1 ∧
    ∀ δ < (1 : ℝ), ∀ (p p' : Pt E.la.1) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup E.la.1 δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ) := by
  obtain ⟨hl2, hSs, -, -, ⟨c, hcj, hcr⟩, hW, -⟩ := E.ok
  have hOk := hSs.1
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  have hmem := b.ok.2.2.1
  have hunit : ∀ d : b.O, b.r d ≠ 0 → ‖b.j (d : Ω)‖ = 1 := by
    intro d hd
    obtain ⟨u, hu⟩ := isUnit_of_map_unit b.r d (Ne.isUnit hd)
    have e1 : ‖b.j ((u : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u : b.O).2
    have e2 : ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u⁻¹ : b.Oˣ).1.2
    have e3 : ‖b.j ((u : b.O) : Ω)‖ * ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one, norm_one]
    rw [← hu]
    nlinarith [norm_nonneg (b.j ((u : b.O) : Ω)), norm_nonneg (b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)),
      mul_nonneg (norm_nonneg (b.j ((u : b.O) : Ω))) (sub_nonneg.2 e2)]
  have hla1 : ‖(E.la : ℂ_[l])‖ = 1 := by
    rw [← hcj]; exact hunit c (by rw [hcr]; exact hOk.2.1)
  have hla2 : ‖(E.la : ℂ_[l]) - 1‖ = 1 := by
    have h3 := hunit (c - 1) (by rw [map_sub, map_one, hcr]; exact sub_ne_zero.2 hOk.2.2)
    have e : b.j ((c - 1 : b.O) : Ω) = b.j c - 1 := by simp
    rwa [e, hcj] at h3
  have h2n := norm_two_padicComplex_eq_one₂ l hl2
  have hιla : E.C.ι E.la = E.la.1 := by rw [E.V.md.1]; rfl
  obtain ⟨-, hD⟩ := hG1 (IntegerSubring₃ k) ℂ_[l] E.K E.D E.C E.la hW inferInstance h2n (by rw [hιla]; exact hla1) (by rw [hιla]; exact hla2)
  rw [hιla] at hD
  exact ⟨hla1, hla2, h2n, hD⟩

end PadicSections.G.LocalCurveModels
