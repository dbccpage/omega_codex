import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.SatakeCardinality
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.ScalarMatrices
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

open Pointwise in
theorem degreeClassIntegral_add_of_invariant (hM : DoubleCosetMass.M0) (g0 : G0) {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
    (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {N : B.HDiv ka K} {f : Fam ka K k → Om} (au : IsLeftRightInvariantOfLevel ⊤ N f)
    (hf : ∀ n, DoubleCosetMass.HasFiniteDoubleCosetSupport (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cut n f)) {z : Fam ka K k} (hz : z ∈ Subgroup.center (Fam ka K k)) (az : IsAdelicFamily z)
    {e : ℤ} (dz : IsDeg z e) (hfz : ∀ g, IsAdelicFamily g → f (g * z) = f g) (n : ℤ) : DegreeClassIntegral N (n + e) f = DegreeClassIntegral N n f := by
  obtain ⟨ga, -, gc⟩ := g0 ka K Om gen K0 om ψ k fr
  have := fr.2.2.1
  have cz : MulAut.conj z = 1 := by
    ext x
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← Subgroup.mem_center_iff.1 hz x, mul_inv_cancel_right]
  have e2 := ((hM _ Om (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cut (n + e) f) 0 (hf (n + e))).2.2.2 1 z).2
  rw [map_one, one_smul, cz, one_smul] at e2
  rw [((gc _ au.1).2.2.2 _ _ au).2, ((gc _ au.1).2.2.2 _ _ au).2, ← e2]
  congr 1
  funext g
  simp only [cut, inv_one, one_mul]
  by_cases H : IsAdelicFamily g ∧ IsDeg g n
  · rw [if_pos H, if_pos ⟨adelic_mul H.1 az, isDeg_mul_add₂ H.2 dz⟩, hfz g H.1]
  · rw [if_neg H, if_neg]
    rintro ⟨a, b⟩
    have := ga _ _ a az
    rw [mul_inv_cancel_right] at this
    exact H ⟨this.1, by simpa using this.2.2 _ _ b dz⟩
end PadicSections.G.FunctionFieldLanglands.B2
