import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.UnitBall
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.LiftUniqueness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem systemUniqueCoverPoint_holds : SystemUniqueCoverPoint := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X _ y hy hP
  have hy' : ∀ n, l • y (n + 1) - y n = 0 := fun n => by
    have h0 := congrFun (AddMonoidHom.mem_ker.mp hy) n
    simpa using h0
  have key : ∀ n, l • X.io ⟨y (n + 1), hP (n + 1)⟩ - X.io ⟨y n, hP n⟩ = 0 := fun n => by
    rw [← map_nsmul, ← map_sub]
    have h1 : (l • (⟨y (n + 1), hP (n + 1)⟩ : M.SameDiscClasses) - ⟨y n, hP n⟩) = 0 := Subtype.ext (by simpa using hy' n)
    rw [h1, map_zero]
  let w : ℕ → S.C.toCe.G 1 := fun n => ⟨X.io ⟨y n, hP n⟩, cover_inclusion_mem_filtration_one X _⟩
  have hw : w ∈ CompatibleDivisionSequences l (S.C.toCe.G 1) := by
    refine AddMonoidHom.mem_ker.mpr (funext fun n => Subtype.ext ?_)
    simpa [w] using key n
  refine ⟨⟨w, hw⟩, fun n => ⟨hP n, rfl⟩, fun z hz => eq_of_sequence_lift X hz fun n => ⟨hP n, rfl⟩⟩
end PadicSections.G.LocalCurveModels
