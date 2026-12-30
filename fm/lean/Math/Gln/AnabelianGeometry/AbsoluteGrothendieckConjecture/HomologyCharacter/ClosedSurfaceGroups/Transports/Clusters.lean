import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.TransportClusters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.Classes.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.Transports.SplittingComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.Transports.GaloisTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.Transports.ArithmeticSymmetries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.Transports.LatticeError

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (ClassesOfPoint Ctx Mod Pt Step StepProperties TransportPreservesMultiplicity Tr)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F n)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Cap
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Cap (F n)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Cap
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod (B C h δ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Pt (C Cl E Sep scale)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Step (Clu Compat k pt scale)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Sym
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Sym (Conj σ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Tr
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Tr (N a ha map y)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 (ClassesOfPoint Ctx MarkedGroupDataExist Mod Pt Step StepProperties TransportPreservesMultiplicity Tr)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Ctx
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Ctx (F n)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Mod (B b h)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Pt (RepresentsMarkedClass E Sep scale)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Step (Clu Compat k pt scale)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Sym
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Sym (Conj σ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Tr
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Tr (N a ha map y)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (ClassesOfPoint Ctx Mod Pt Step StepProperties TransportPreservesMultiplicity Tr)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.LatticeConjugationA
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (κ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.LatticeConjugationA
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod (B C h δ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt (C Cl E Sep scale)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Step (Clu Compat k pt scale)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Sym
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Sym (Conj σ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Tr
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Tr (N a ha map y)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 (ClassesOfPoint Ctx MarkedGroupDataExist₂ Mod Pt Step StepProperties TransportPreservesMultiplicity Tr)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Ctx
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Ctx (F n)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Mod (B b h)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Pt (RepresentsMarkedClass₂ E Sep scale)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Step (Clu Compat k pt scale)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Sym
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Sym (Conj σ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Tr
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Tr (N a ha map y)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Pr.He
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Pr.He (a b)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Pr.He
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.W71.Fn.fn_Set
export _root_.AbsoluteGrothendieck.W71.Fn.fn_Set (hL)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.W71.Fn.fn_Set
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Cof.LatticeConjugationD
export _root_.AbsoluteGrothendieck.TransportRankOne.Cof.cf_H (y z)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Cof.LatticeConjugationD
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair (point_beta_add₄ exists_sym_conj_of_normalises norm_transport_map_sub_le lat_scaled_point_of_block transport_map_add_beta₃ exists_near_add_beta_pow_smul₂ exists_sym_q_pow_smul_eq exists_transport_conj_of_mem)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Sg.LatticeConjugationE
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.holomorphicClosureProperties₂ (C X)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Sg.LatticeConjugationE
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Sg.LatticeConjugationF
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.torsionValueProperties (C X)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Sg.LatticeConjugationF


section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem transport_map_cluster₃ (hEx : BasicObjectsExist₂ p) (hCL : ClassesOfPoint p) (hSt : StepProperties p) (hTR : TransportPreservesMultiplicity p) {X : Ctx p}
    {M M' M1 M1' : Mod X} {z : Pt M} {z' : Pt M'} {z1 : Pt M1} {z1' : Pt M1'} (s : Step z z')
    (s1 : Step z1 z1') : ∀ᶠ n in atTop, ∀ (t : Tr z z1) (t' : Tr (s.pt n) (s1.pt n)) (v : X.F),
      t'.y.Conj v → (s.scale n).Compat (s1.scale n) t t' → ∀ x' κ, (s.pt n).Cl x' →
      (s.scale n).Clu x' κ → (s1.scale n).Clu (t'.map x') (t.map κ) := by
  obtain ⟨⟨μ0, hμ0, hS0⟩, ⟨C, hF⟩, -⟩ := hSt X M M' z z' s
  obtain ⟨⟨μ1, hμ1, hS1⟩, -⟩ := hSt X M1 M1' z1 z1' s1
  have hμ : 0 < min μ0 μ1 := lt_min hμ0 hμ1
  have hS0' : z.Sep s.k (min μ0 μ1) := fun a b ha hb h => hS0 a b ha hb (h.trans (min_le_left _ _))
  have hS1' : z1.Sep s1.k (min μ0 μ1) := fun a b ha hb h => hS1 a b ha hb (h.trans (min_le_right _ _))
  filter_upwards [hF _ hμ hS0', eventually_norm_transport_coeff_le (M1' := M1') hEx s _ hμ] with n hn hsm t t' v hv hC x' κ hx' hκ
  obtain ⟨κ0, a, hN, rfl⟩ := hκ
  obtain ⟨κ2, hN2, hd⟩ := hn.2.2.2.1 x' hx'
  have herr := norm_transport_map_sub_le (s.scale n) (s1.scale n) t t' hC hv.1 _ hμ.le x' κ0 ((hN.2 κ2 hN2.1).trans hd)
    (hsm _ t' v hv)
  have hcl : z1.Cl (t.map κ0) := by
    have h := hN.1
    unfold Pt.Cl at h ⊢
    rwa [(hTR X X M M1 z z1 t κ0).1]
  obtain ⟨a1, ha1⟩ := exists_near_add_beta_pow_smul₂ hCL (s1.scale n) _ hS1' _ _ hcl herr
  obtain ⟨b, hb⟩ := exists_sym_q_pow_smul_eq (s.scale n) (s1.scale n) t.y t'.y hC.2.1 a
  refine ⟨_, b - a1, ha1, ?_⟩
  rw [transport_map_add_beta₃, hb, add_assoc, ← point_beta_add₄, ← smul_add, add_sub_cancel]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transport_pair_property : Pair_Of p := fun hEx hEm hCL hSt hH1 hTR =>
  ⟨fun X X1 M M1 z z1 y N hL => exists_transport_of_lattice hEx hEm hH1 X X1 M M1 z z1 y N hL,
    fun X M => ⟨fun v hF hN => exists_sym_conj_of_normalises p X M v hF hN, fun A v σ hF hN => exists_symmetry_of_galois_twist X M A v σ hF hN,
      fun z => ⟨fun v hv δ => exists_transport_conj_of_mem p X M z v hv δ, fun _ _ _ _ _ _ s s1 =>
        ⟨fun t y' N' hσ hφ hL hB => exists_compatible_transport_lift₂ hEx hEm hH1 s s1 t y' N' hσ hφ hL hB,
          fun y' N' n hL hB => lat_scaled_point_of_block p s s1 y' N' n hL hB, transport_map_cluster₃ hEx hCL hSt hTR s s1⟩⟩⟩⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
end
