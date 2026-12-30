import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.ZonalFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.SquareZeroUnipotents
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeFiniteness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem main : AdelicBasicFactsHold → DoubleCosetFiniteUnion := by
  intro kit k _ _ v n t
  haveI := GeneralLinearForms.Proofs₂.SupportCuttingStep.proper (kit.bas k) v
  have ho := GeneralLinearForms.Proofs₂.ZonalSphericalFunction.isOpen_integralGL₆ (kit.cmp k n) v
  have hc := GeneralLinearForms.Proofs₂.ZonalSphericalFunction.isCompact_integralGL₈ (kit.cmp k n) v
  haveI : DiscreteTopology (GL (Fin n) (v.adicCompletion k) ⧸ KO v n) := QuotientGroup.discreteTopology ho
  have e : MulAction.orbit (KO v n) (t : GL (Fin n) (v.adicCompletion k) ⧸ KO v n) =
      (fun x : GL (Fin n) (v.adicCompletion k) => ((x * t : GL (Fin n) (v.adicCompletion k)) : GL (Fin n) (v.adicCompletion k) ⧸ KO v n)) '' (KO v n : Set (GL (Fin n) (v.adicCompletion k))) := by
    ext y
    constructor
    · rintro ⟨κ, rfl⟩; exact ⟨κ, κ.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  rw [e]
  exact (hc.image (continuous_quotient_mk'.comp (continuous_id.mul continuous_const))).finite_of_discrete

end GeneralLinearForms.Proofs₂.HeckeFiniteness
