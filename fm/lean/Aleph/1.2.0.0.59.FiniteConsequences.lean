/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 43a7b1cbdbc4d346dd4bf7cbdcf06379db12ea65ae9ffe4e04cd126d48493670 (bytes as found)
   Imported on    : 2026-10-23
   Module         : Imported.LegacyTopLevel.FiniteConsequences
   Reason         : S(n)
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    LggrFiniteConsequences declaration and proof unchanged.
                    Port notes (missing upstream paper_er006 wrapper): replaced `import paper_er006` with
                    `Imported.LegacyTopLevel.{LGGR,SLevel,Sweeper}` and supplied the 6-conjunct
                    `PaperER006.symbol_game_lggr_authority_firewall` conjunction above `LggrFiniteConsequences`.
   Renamed        : 2026-10-27, directory and namespace names only (lean4/RENAMES.json).
   AuthorityEffect: None. -/
import Aleph.«1.2.0.0.0.LGGR»
import SLevel
import Aleph.«1.2.0.0.69.Sweeper»

namespace PaperER006

open SnPacketGame SnSymbolGameAndPackets

theorem symbol_game_lggr_authority_firewall :
    (∃ e1 e2 eg : Bool,
      PaperAE004.localProduct e1 e2 = 1 ∧
        PaperAE004.b2i eg = 0 ∧
        PaperAE004.deltaEval e1 e2 eg = -1) ∧
    (¬ (∃ decode :
          ObstructionCore.PrimitiveDifference.ResidualQuotient
              PaperAE004.localDashboardPrimitiveDifference → Bool,
        ∀ x : PaperAE004.EvalTriple,
          decode (ObstructionCore.PrimitiveDifference.classOf
                PaperAE004.localDashboardPrimitiveDifference x) =
            PaperAE004.isGlobalGreenTriple x)) ∧
    (¬ (∃ decode :
          ObstructionCore.PrimitiveDifference.ResidualQuotient
              PaperAE004.localDashboardPrimitiveDifference → Int,
        ∀ x : PaperAE004.EvalTriple,
          decode (ObstructionCore.PrimitiveDifference.classOf
                PaperAE004.localDashboardPrimitiveDifference x) =
            PaperAE004.tripleEvaluatorDefect x)) ∧
    (∀ (C : PacketizationContract) (seed : RawSeed) (packet : TypedPacket),
      C.compile seed = some packet →
        packet.authorityEffect = AuthorityEffect.none) ∧
    (∀ tree : OperationTree, treeOutput tree ≠ ExtendedColor.authority) ∧
    (PaperAE006.sheafEpkComparisonStatus
      { sheafCarrierMapped := false
        localStateMapDeclared := false
        evaluatorTraceMapDeclared := false
        cleanGateMapDeclared := false
        authorityFirewallMapDeclared := false
        localConsistencyObserved := true } ≠
      PaperAE006.SheafEpkComparisonStatus.epkComparisonReady) :=
  ⟨SnPacketGame.local_green_does_not_force_global_green,
   SnPacketGame.local_dashboard_quotient_cannot_carry_global_green,
   SnPacketGame.local_dashboard_quotient_cannot_carry_evaluator_defect,
   SnSymbolGameAndPackets.packetization_contract_no_authority,
   SnPacketGame.operation_tree_output_not_authority,
   SnPacketGame.local_sheaf_consistency_does_not_prove_epk_equivalence⟩

end PaperER006

/-!
# Paper 043, T11: finite-consequences conjunction facade

This module gives ENC-0933 a Paper 043-owned Lean reference. The theorem is an
exact wrapper around PaperER006.symbol_game_lggr_authority_firewall; it adds no
proof content.

The inherited scope remains MECHANIZED-PARTIAL: the LGGR non-factorization and
all-maps-undeclared comparison conjuncts are proved finite facts, while the
packetization conjunct projects PacketizationContract.sound and the operation
tree conjunct exhausts a declared output signature whose current treeOutput
ignores children. This wrapper is not a derivation of the series-wide declared
authority firewall and does not mint authority.
-/

namespace LggrFiniteConsequences

open SnPacketGame SnSymbolGameAndPackets

/--
LggrFiniteConsequences/ENC-0933 wrapper of the existing finite-consequences conjunction.
This is a wrapper, not a new substantive proof.
-/
theorem lggr_authority_firewall_finite_consequences :
    (∃ e1 e2 eg : Bool,
      PaperAE004.localProduct e1 e2 = 1 ∧
        PaperAE004.b2i eg = 0 ∧
        PaperAE004.deltaEval e1 e2 eg = -1) ∧
    (¬ (∃ decode :
          ObstructionCore.PrimitiveDifference.ResidualQuotient
              PaperAE004.localDashboardPrimitiveDifference → Bool,
        ∀ x : PaperAE004.EvalTriple,
          decode (ObstructionCore.PrimitiveDifference.classOf
                PaperAE004.localDashboardPrimitiveDifference x) =
            PaperAE004.isGlobalGreenTriple x)) ∧
    (¬ (∃ decode :
          ObstructionCore.PrimitiveDifference.ResidualQuotient
              PaperAE004.localDashboardPrimitiveDifference → Int,
        ∀ x : PaperAE004.EvalTriple,
          decode (ObstructionCore.PrimitiveDifference.classOf
                PaperAE004.localDashboardPrimitiveDifference x) =
            PaperAE004.tripleEvaluatorDefect x)) ∧
    (∀ (C : PacketizationContract) (seed : RawSeed) (packet : TypedPacket),
      C.compile seed = some packet →
        packet.authorityEffect = AuthorityEffect.none) ∧
    (∀ tree : OperationTree, treeOutput tree ≠ ExtendedColor.authority) ∧
    (PaperAE006.sheafEpkComparisonStatus
      { sheafCarrierMapped := false
        localStateMapDeclared := false
        evaluatorTraceMapDeclared := false
        cleanGateMapDeclared := false
        authorityFirewallMapDeclared := false
        localConsistencyObserved := true } ≠
      PaperAE006.SheafEpkComparisonStatus.epkComparisonReady) :=
  PaperER006.symbol_game_lggr_authority_firewall

#print axioms LggrFiniteConsequences.lggr_authority_firewall_finite_consequences

end LggrFiniteConsequences
