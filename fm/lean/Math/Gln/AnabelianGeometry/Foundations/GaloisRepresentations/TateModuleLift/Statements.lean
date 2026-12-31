import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def MinpolyKernelDimensionBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ_[l]) (θ : ℂ_[l]), IsIntegral ℚ_[l] θ →
  Module.finrank ℂ_[l] (Module.End.eigenspace (Matrix.toLin' (A.map (algebraMap ℚ_[l] ℂ_[l]))) θ) ≤ 2 →
  Module.finrank ℚ_[l] (LinearMap.ker (Polynomial.aeval (Matrix.toLin' A) (minpoly ℚ_[l] θ))) ≤ 2 * (minpoly ℚ_[l] θ).natDegree

def SemilinearAutPreservesPicSubgroup : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F)
  (s : ConstantPreservingAut₃ Ω F), (∀ c, ∃ c', s.σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O)) → s.σ M.t = M.t →
  ∀ x ∈ M.SameDiscClasses, Pic.push s x ∈ M.SameDiscClasses

end PadicSections.G.LocalCurveModels
