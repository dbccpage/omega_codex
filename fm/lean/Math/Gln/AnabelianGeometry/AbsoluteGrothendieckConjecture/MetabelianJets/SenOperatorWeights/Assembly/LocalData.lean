import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.LocalDataAssembly₂
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem reductionToTorsionEigenbases_holds : ReductionToTorsionEigenbases p := by
  intro hL hT
  have h0 : AuxiliaryGroupStatement p := fun X hX => hT { toSurfaceGroupLiftData := X, jet := hX }
  refine ⟨?_, ?_, h0⟩
  all_goals
    intro H0 F _ _ _ _ _ _ ρ g a b hG hS hH s hU hJ
    obtain ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, ρt, e, hl⟩ :=
      InertiaProjectiveLifting.special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 hH
    let X : SurfaceGroupLiftData p := ⟨H0, F, ρ, hG, Ph, g, gen, pr, ρt, e, hl, s, hU⟩
    exact h0 X (hL X (by first | exact Or.inl hJ | exact Or.inr hJ))

variable {p}
theorem as_lat (M : Dat p) : Lat p M.act M.N := ⟨M.p3, M.lat, M.cont, M.ht, M.sen⟩

theorem as_sen {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) : Sen p M.act M.N M.U M.T :=
  ⟨as_lat M.toDat, M.mod, M.T_hol, M.T_bd, M.T_eq, M.pin⟩

theorem as_fib (hR : Rel_Cut p) {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) : Fib p M.toDat := by
  obtain ⟨h1, h2, -, -, -, -, h7, -⟩ := (hR X M.V M.V_open).2 M.h M.R M.f M.act M.ab M.b M.D M.U M.q M.pair M.full
    M.free M.foxDerivationMatrix M.cos
  have h0 := M.rk
  refine ⟨by omega, fun ψ => ?_⟩
  simp only [M.ρ_eq, M.δ_eq]
  exact h7 ψ

variable (p)
theorem as_locof : LocOf_Cut p := by
  intro h1 h2 hA hR X hJ M
  refine ⟨h1 _ (hJ M) (as_fib hR M), fun b hb => ?_⟩
  have h3 := h2 _ (hJ M) (as_fib hR M) b hb
  rwa [((hA X M.V M.V_open).2 M.h M.act M.ab M.pair M.full).2.2 M.N (as_lat M.toDat) b hb] at h3

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.LocalDataAssembly₂
