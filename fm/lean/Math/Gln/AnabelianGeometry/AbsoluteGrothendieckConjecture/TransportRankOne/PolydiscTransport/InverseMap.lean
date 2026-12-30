import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportMatrix

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (y : Sym M M1)

def symmetryInverse₃ : X1.F → X.F := Function.invFunOn y.φ M.V

theorem symmetryInverse_mem₃ {w : X1.F} (hw : w ∈ M1.V) : symmetryInverse₃ y w ∈ M.V :=
  Function.invFunOn_mem (y.bij.surjOn hw)

theorem symmetry_apply_symmetryInverse₂ {w : X1.F} (hw : w ∈ M1.V) : y.φ (symmetryInverse₃ y w) = w := y.bij.invOn_invFunOn.2 hw

theorem symmetryInverse_apply_symmetry₂ {v : X.F} (hv : v ∈ M.V) : symmetryInverse₃ y (y.φ v) = v := y.bij.invOn_invFunOn.1 hv

theorem symmetryInverse_mul₃ {w w' : X1.F} (hw : w ∈ M1.V) (hw' : w' ∈ M1.V) :
    symmetryInverse₃ y (w * w') = symmetryInverse₃ y w * symmetryInverse₃ y w' := by
  refine y.bij.injOn (symmetryInverse_mem₃ y (M1.V.mul_mem hw hw')) (M.V.mul_mem (symmetryInverse_mem₃ y hw) (symmetryInverse_mem₃ y hw')) ?_
  rw [symmetry_apply_symmetryInverse₂ y (M1.V.mul_mem hw hw'), y.mul _ (symmetryInverse_mem₃ y hw) _ (symmetryInverse_mem₃ y hw'), symmetry_apply_symmetryInverse₂ y hw,
    symmetry_apply_symmetryInverse₂ y hw']

theorem continuous_symmetryInverse₃ : Continuous fun w : M1.V => (⟨symmetryInverse₃ y w, symmetryInverse_mem₃ y w.2⟩ : M.V) := by
  have : CompactSpace M.V :=
    isCompact_iff_compactSpace.mp (M.V.isClosed_of_isOpen M.ex.1).isCompact
  have hbij : Function.Bijective fun v : M.V => (⟨y.φ v, y.bij.mapsTo v.2⟩ : M1.V) :=
    ⟨fun a b hab => Subtype.ext (y.bij.injOn a.2 b.2 (congrArg Subtype.val hab)),
      fun w => ⟨⟨symmetryInverse₃ y w, symmetryInverse_mem₃ y w.2⟩, Subtype.ext (symmetry_apply_symmetryInverse₂ y w.2)⟩⟩
  let H := (continuous_symmetry_restrict₃ y).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have e : (fun w : M1.V => (⟨symmetryInverse₃ y w, symmetryInverse_mem₃ y w.2⟩ : M.V)) = H.symm := by
    funext w
    refine (H.symm_apply_eq.mpr ?_).symm
    exact Subtype.ext (symmetry_apply_symmetryInverse₂ y w.2).symm
  rw [e]; exact H.symm.continuous
end
