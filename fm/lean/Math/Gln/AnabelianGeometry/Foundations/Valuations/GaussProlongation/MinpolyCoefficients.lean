import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.Statement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)

theorem residue_eq_zero_of_norm_lt_one₂ (e : b.O) (h : ‖b.j e‖ < 1) : b.r e = 0 := by
  by_contra hne
  have hu : IsUnit (b.r e) := isUnit_iff_ne_zero.mpr hne
  have : IsLocalHom b.r := b.ok.1.2.2
  obtain ⟨u, hu'⟩ := (IsLocalHom.map_nonunit e hu)
  have h1 : b.j (e : Ω) * b.j ((u⁻¹ : b.Oˣ) : Ω) = 1 := by
    rw [← map_mul, ← hu']; norm_cast; simp
  have h2 : ‖b.j ((u⁻¹ : b.Oˣ) : Ω)‖ ≤ 1 := (b.ok.2.2.1 _).1 (u⁻¹ : b.Oˣ).1.2
  have h3 := congrArg norm h1
  rw [norm_mul, norm_one] at h3
  have h0 : 0 ≤ ‖b.j (e : Ω)‖ := norm_nonneg _
  nlinarith [norm_nonneg (b.j ((u⁻¹ : b.Oˣ) : Ω))]

theorem residueDatum_charP (b : ConstantFieldWithResidueMap l Ω κ) : CharP κ l := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)]
  have hl : ‖b.j ((l : b.O) : Ω)‖ < 1 := by
    have : b.j ((l : b.O) : Ω) = ((l : ℚ_[l]) : ℂ_[l]) := by simp
    rw [this, PadicComplex.norm_extends', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  have := residue_eq_zero_of_norm_lt_one₂ b _ hl
  simpa using this

theorem norm_minpoly_coeff_le_one₂ (z : ℂ_[l]) (hz : IsAlgebraic ℚ_[l] z) (h1 : ‖z‖ ≤ 1) (n : ℕ) :
    ‖(minpoly ℚ_[l] z).coeff n‖ ≤ 1 := by
  have hzi : IsIntegral ℚ_[l] z := hz.isIntegral
  have hzA : IsIntegral (PadicAlgCl l) z := hzi.tower_top
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible (PadicAlgCl l) (minpoly.irreducible hzA)
  have hnat : (minpoly (PadicAlgCl l) z).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  obtain ⟨y, rfl⟩ := (minpoly.natDegree_eq_one_iff).1 hnat
  have hy : ‖y‖ ≤ 1 := by
    have := PadicComplex.norm_extends l y
    rw [PadicComplex.coe_eq] at this; linarith
  have hm : minpoly ℚ_[l] (algebraMap (PadicAlgCl l) ℂ_[l] y) = minpoly ℚ_[l] y :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ_[l] (PadicAlgCl l) ℂ_[l]) (algebraMap (PadicAlgCl l) ℂ_[l]).injective y
  rw [hm]
  have hyi : IsIntegral ℚ_[l] y := Algebra.IsIntegral.isIntegral y
  have hsv : spectralValue (minpoly ℚ_[l] y) ≤ 1 := by
    have := PadicAlgCl.spectralNorm_eq l y
    rw [spectralNorm] at this; rw [this]; exact hy
  exact (spectralValue_le_one_iff (minpoly.monic hyi)).1 hsv n
end
end PadicSections.G.LocalCurveModels
