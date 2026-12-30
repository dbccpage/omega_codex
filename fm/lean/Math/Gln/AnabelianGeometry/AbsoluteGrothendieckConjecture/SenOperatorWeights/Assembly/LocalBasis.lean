import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenWeightsAssembly
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem localBasisOfNoNegativeWeight_holds : LocalBasisOfNoNegativeWeight p := by
  intro hT H0 F _ _ _ _ _ _ ρ g a b hG hS hH s hU hJ
  obtain ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, ρt, e, hL⟩ :=
    InertiaProjectiveLifting.special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 hH
  exact hT { H0 := H0, F := F, ρ := ρ, hyp := hG, Ph := Ph, g := g, gen := gen, pr := pr, ρt := ρt, e := e,
             lift := hL, s := s, unif := hU, jet := hJ }

variable {p}
theorem as_lat (M : Dat p) : Lat p M.act M.N := ⟨M.p3, M.lat, M.cont, M.ht, M.sen⟩

theorem as_sen {X : Ctx p} (M : Mod X) : Sen p M.act M.N M.U M.T :=
  ⟨as_lat M.toDat, M.mod, M.T_hol, M.T_bd, M.T_eq, M.pin⟩

theorem as_fib (hR : Rel_Cut p) {X : Ctx p} (M : Mod X) : Fib p M.toDat := by
  obtain ⟨h1, h2, -, -, -, -, h7, -⟩ := (hR X M.V M.V_open).2 M.h M.R M.f M.act M.ab M.b M.D M.U M.q M.pair M.full
    M.free M.fox M.cos
  have h0 := M.rk
  refine ⟨by omega, fun ψ => ?_⟩
  simp only [M.ρ_eq, M.δ_eq]
  exact h7 ψ

variable (p)
theorem as_locof : LocOf_Cut p := by
  intro hJ h1 h2 hA hR X M
  refine ⟨h1 _ (hJ X M) (as_fib hR M), fun b hb => ?_⟩
  have h3 := h2 _ (hJ X M) (as_fib hR M) b hb
  rwa [((hA X M.V M.V_open).2 M.h M.act M.ab M.pair M.full).2.2 M.N (as_lat M.toDat) b hb] at h3

end
end AbsoluteGrothendieck.OpenSubgroupModule.SenWeightsAssembly
