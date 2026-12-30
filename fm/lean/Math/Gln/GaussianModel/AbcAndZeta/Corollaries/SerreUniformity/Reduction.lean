import Gln.ForMathlib.Modular.Galois.TorsionRepresentation
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Conjugates
import Gln.AbcConjecture.SerreUniformity.Statement.SerreUniformityQuestion
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Modular NumberField IsDedekindDomain Module
open WeierstrassCurve SerreUniformityQuestion.GaloisImages
open scoped Classical MatrixGroups Nat

namespace SerreUniformityTheory

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]

def HasLargeImage (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), g.1.det = 1 ∨ ¬(p : ℤ) ∣ discr F →
      ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

theorem exists_smallImagePoint {W : WeierstrassCurve F} [W.IsElliptic] (five_le : 5 ≤ p)
    (hF : finrank ℚ F < p) (hW : WithoutComplexMultiplication W) (small : ¬HasLargeImage W p) :
    ∃ S : SmallImagePoint p, finrank ℚ S.lambdaField ≤ 16 * finrank ℚ F := by
  let _ : Algebra F ℂ := (Classical.arbitrary (F →+* ℂ)).toAlgebra
  obtain ⟨τ, ρ, e, hτ, hρ, he, acts⟩ := exists_torsionRep (K := AlgebraicClosure F) (hW _) p
  have misses : ¬GeneralLinearGroup.det.ker ≤ ρ.range := fun contains ↦ small
    ⟨e, ⟨he.injective, he.mem_range⟩, fun g hg ↦ acts g (mem_range_of_ker_det_le hρ contains hg)⟩
  have fixed (σ : Gal(ℂ/F)) : σ.toRingEquiv (jInvariant τ) = jInvariant τ := (hρ σ).map_jInvariant
  obtain ⟨P, A, hA, isCentral⟩ := hτ.exists_isCentral <| by
    obtain ⟨j, hj⟩ := Complex.mem_range_algebraMap_of_forall_algEquiv fixed
    exact hj ▸ (Algebra.IsAlgebraic.isAlgebraic j).algebraMap
  obtain ⟨j, hj⟩ : ∃ j, algebraMap F ℂ j = jInvariant P :=
    Complex.mem_range_algebraMap_of_forall_algEquiv fun σ ↦
      isCentral.map_eq hA.isIsogenousInDegree (fixed σ)
  let S : SmallImagePoint p :=
    { five_le, P, isCentral
      nonCM := hτ.of_isIsogeny hA
      isIntegral := hj ▸ (IsIntegral.of_finite ℚ j).algebraMap
      not_ker_det_le := mt (ker_det_le_range_of_isIsogeny hρ hτ (by omega) hF hA) misses }
  exact ⟨S, S.finrank_le hj⟩

end SerreUniformityTheory
