import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.Part01
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ApproximationNormBounds
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

theorem rootMultiplicity_sub_eq_sum (b : ConstantFieldWithResidueMap l Ω κ) (u β : F) (E : HDiv Ω F) (hF : IsFunField Ω F) (hu : Transcendental Ω u)
    (hD : ArtinSchreierPicard.IsPrincipalDivisorOf β E) (c0 : Ω) (hc0 : c0 ≠ 0) (P Q : Polynomial Ω) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hrep : algebraMap Ω⟮u⟯ F (Algebra.norm Ω⟮u⟯ β) * aeval u Q = algebraMap Ω F c0 * aeval u P) (z : Ω) :
    (P.rootMultiplicity z : ℤ) - Q.rootMultiplicity z = E.sum fun R n => if ArtinSchreierPicard.Val R u z then n else 0 := by
  obtain ⟨P1, hP1, hP1d⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z
  obtain ⟨Q1, hQ1, hQ1d⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ z
  have hP1z : P1.eval z ≠ 0 := fun h => hP1d (Polynomial.dvd_iff_isRoot.2 h)
  have hQ1z : Q1.eval z ≠ 0 := fun h => hQ1d (Polynomial.dvd_iff_isRoot.2 h)
  have hu0 : u - algebraMap Ω F z ≠ 0 := by
    intro h
    apply hu
    refine ⟨X - C z, X_sub_C_ne_zero z, ?_⟩
    rw [map_sub, aeval_X, aeval_C]; exact h
  refine orderOfNormAtPoint_holds l Ω κ F b u β E z _ (C c0 * P1) Q1 hF hu hD ?_ hQ1z ?_
  · rw [eval_mul, eval_C]; exact mul_ne_zero hc0 hP1z
  · rw [hP1, hQ1] at hrep
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at hrep
    rw [zpow_sub₀ hu0, zpow_natCast, zpow_natCast, map_mul, aeval_C]
    have hb : (u - algebraMap Ω F z) ^ Q.rootMultiplicity z ≠ 0 := pow_ne_zero _ hu0
    field_simp
    linear_combination hrep

end ApproximationNormBounds
end PadicSections.G.LocalCurveModels
