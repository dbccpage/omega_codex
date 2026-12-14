import Imported.CoordinateWiseAdditivity.PrimitiveDifference

/-!
# Aleph.«1.2.0.0.0.LGGR»

Absorbed from `fm/lean/AnomalonCosmos/Imported/LegacyTopLevel/LGGR.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.0.LGGR` is a filing address.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 75209e051175aeddab58ae007c79ec08504328821931fec3178608242865c6df (bytes as found)
   Imported on    : 2026-10-23
   Module         : Imported.LegacyTopLevel.LGGR
   Reason         : S(n)
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    SnPacketGame declarations and proofs unchanged.
                    Port notes (missing upstream PaperAE004/PaperAE006 kernel modules): replaced the four
                    absent `core_l020_*`/`core_l025_*` imports with `Imported.LegacyTopLevel.PrimitiveDifference`
                    and supplied the finite `PaperAE004` and `PaperAE006` kernel definitions above `SnPacketGame`.
   Renamed        : 2026-10-27, directory and namespace names only (lean4/RENAMES.json).
   AuthorityEffect: None. -/

/-!
LGGR bridge for the S(n) packetization paper.

The main point is negative and finite: local green observations and sheaf-style
local consistency reports are not enough to carry the global evaluator through
the local-dashboard quotient.
-/

namespace PaperAE004

def b2i : Bool → Int
  | true => 1
  | false => 0

def localProduct (e1 e2 : Bool) : Int :=
  b2i e1 * b2i e2

def deltaEval (e1 e2 eg : Bool) : Int :=
  b2i eg - localProduct e1 e2

theorem local_green_global_red_counterexample :
    deltaEval true true false = -1 :=
  rfl

structure EvalTriple where
  e1 : Bool
  e2 : Bool
  eg : Bool
  deriving DecidableEq, Repr

def allGreenTriple : EvalTriple :=
  { e1 := true, e2 := true, eg := true }

def lggrTriple : EvalTriple :=
  { e1 := true, e2 := true, eg := false }

def isGlobalGreenTriple (x : EvalTriple) : Bool :=
  x.eg

def tripleEvaluatorDefect (x : EvalTriple) : Int :=
  deltaEval x.e1 x.e2 x.eg

def localDashboardPrimitiveDifference :
    ObstructionCore.PrimitiveDifference EvalTriple (Bool × Bool) where
  δ x y := (x.e1 == y.e1, x.e2 == y.e2)
  Zero p := p = (true, true)
  zero_refl x := by cases x.e1 <;> cases x.e2 <;> rfl
  zero_symm x y := by
    cases x.e1 <;> cases x.e2 <;> cases y.e1 <;> cases y.e2 <;> decide
  zero_trans x y z := by
    cases x.e1 <;> cases x.e2 <;> cases y.e1 <;> cases y.e2 <;> cases z.e1 <;> cases z.e2 <;> decide

theorem local_dashboard_zero_identifies_all_green_and_lggr :
    localDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple :=
  rfl

theorem global_classifier_no_factor_through_local_dashboard_quotient :
    ¬ (∃ F :
          ObstructionCore.PrimitiveDifference.ResidualQuotient
              localDashboardPrimitiveDifference → Bool,
        ∀ x : EvalTriple,
          F (ObstructionCore.PrimitiveDifference.classOf
                localDashboardPrimitiveDifference x) =
            isGlobalGreenTriple x) := by
  rintro ⟨F, hF⟩
  have hclass :
      ObstructionCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference allGreenTriple =
        ObstructionCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference lggrTriple :=
    ObstructionCore.PrimitiveDifference.classOf_eq_of_zero
      localDashboardPrimitiveDifference
      local_dashboard_zero_identifies_all_green_and_lggr
  have h1 := hF allGreenTriple
  have h2 := hF lggrTriple
  rw [hclass] at h1
  have hsame : isGlobalGreenTriple allGreenTriple = isGlobalGreenTriple lggrTriple :=
    h1.symm.trans h2
  revert hsame
  decide

theorem evaluator_defect_no_factor_through_local_dashboard_quotient :
    ¬ (∃ F :
          ObstructionCore.PrimitiveDifference.ResidualQuotient
              localDashboardPrimitiveDifference → Int,
        ∀ x : EvalTriple,
          F (ObstructionCore.PrimitiveDifference.classOf
                localDashboardPrimitiveDifference x) =
            tripleEvaluatorDefect x) := by
  rintro ⟨F, hF⟩
  have hclass :
      ObstructionCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference allGreenTriple =
        ObstructionCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference lggrTriple :=
    ObstructionCore.PrimitiveDifference.classOf_eq_of_zero
      localDashboardPrimitiveDifference
      local_dashboard_zero_identifies_all_green_and_lggr
  have h1 := hF allGreenTriple
  have h2 := hF lggrTriple
  rw [hclass] at h1
  have hsame : tripleEvaluatorDefect allGreenTriple = tripleEvaluatorDefect lggrTriple :=
    h1.symm.trans h2
  revert hsame
  decide

end PaperAE004

namespace PaperAE006

theorem local_green_does_not_force_global_green :
    ∃ e1 e2 eg : Bool,
      PaperAE004.localProduct e1 e2 = 1 ∧
        PaperAE004.b2i eg = 0 ∧
        PaperAE004.deltaEval e1 e2 eg = -1 :=
  ⟨true, true, false, rfl, rfl, rfl⟩

structure SheafEpkComparisonInput where
  sheafCarrierMapped : Bool
  localStateMapDeclared : Bool
  evaluatorTraceMapDeclared : Bool
  cleanGateMapDeclared : Bool
  authorityFirewallMapDeclared : Bool
  localConsistencyObserved : Bool
  deriving DecidableEq, Repr

inductive SheafEpkComparisonStatus where
  | epkComparisonReady
  | incompleteMapping
  deriving DecidableEq, Repr

def sheafEpkComparisonStatus (inp : SheafEpkComparisonInput) : SheafEpkComparisonStatus :=
  if inp.sheafCarrierMapped &&
      inp.localStateMapDeclared &&
      inp.evaluatorTraceMapDeclared &&
      inp.cleanGateMapDeclared &&
      inp.authorityFirewallMapDeclared &&
      inp.localConsistencyObserved then
    SheafEpkComparisonStatus.epkComparisonReady
  else
    SheafEpkComparisonStatus.incompleteMapping

theorem local_sheaf_consistency_alone_blocks_epk_equivalence :
    sheafEpkComparisonStatus
      { sheafCarrierMapped := false,
        localStateMapDeclared := false,
        evaluatorTraceMapDeclared := false,
        cleanGateMapDeclared := false,
        authorityFirewallMapDeclared := false,
        localConsistencyObserved := true } ≠
      SheafEpkComparisonStatus.epkComparisonReady := by
  decide

end PaperAE006

namespace SnPacketGame

theorem minimal_lggr_delta :
    PaperAE004.deltaEval true true false = -1 :=
  PaperAE004.local_green_global_red_counterexample

theorem local_green_does_not_force_global_green :
    ∃ e1 e2 eg : Bool,
      PaperAE004.localProduct e1 e2 = 1 ∧
        PaperAE004.b2i eg = 0 ∧
        PaperAE004.deltaEval e1 e2 eg = -1 :=
  PaperAE006.local_green_does_not_force_global_green

theorem local_dashboard_zero_identifies_good_and_lggr :
    PaperAE004.localDashboardPrimitiveDifference.ZeroRel
      PaperAE004.allGreenTriple PaperAE004.lggrTriple :=
  PaperAE004.local_dashboard_zero_identifies_all_green_and_lggr

theorem local_dashboard_quotient_cannot_carry_global_green :
    ¬ (∃ F :
          ObstructionCore.PrimitiveDifference.ResidualQuotient
              PaperAE004.localDashboardPrimitiveDifference → Bool,
        ∀ x : PaperAE004.EvalTriple,
          F (ObstructionCore.PrimitiveDifference.classOf
                PaperAE004.localDashboardPrimitiveDifference x) =
            PaperAE004.isGlobalGreenTriple x) :=
  PaperAE004.global_classifier_no_factor_through_local_dashboard_quotient

theorem local_dashboard_quotient_cannot_carry_evaluator_defect :
    ¬ (∃ F :
          ObstructionCore.PrimitiveDifference.ResidualQuotient
              PaperAE004.localDashboardPrimitiveDifference → Int,
        ∀ x : PaperAE004.EvalTriple,
          F (ObstructionCore.PrimitiveDifference.classOf
                PaperAE004.localDashboardPrimitiveDifference x) =
            PaperAE004.tripleEvaluatorDefect x) :=
  PaperAE004.evaluator_defect_no_factor_through_local_dashboard_quotient

theorem local_sheaf_consistency_does_not_prove_epk_equivalence :
    PaperAE006.sheafEpkComparisonStatus
      { sheafCarrierMapped := false,
        localStateMapDeclared := false,
        evaluatorTraceMapDeclared := false,
        cleanGateMapDeclared := false,
        authorityFirewallMapDeclared := false,
        localConsistencyObserved := true } ≠
      PaperAE006.SheafEpkComparisonStatus.epkComparisonReady :=
  PaperAE006.local_sheaf_consistency_alone_blocks_epk_equivalence

#print axioms SnPacketGame.minimal_lggr_delta
#print axioms SnPacketGame.local_green_does_not_force_global_green
#print axioms SnPacketGame.local_dashboard_zero_identifies_good_and_lggr
#print axioms SnPacketGame.local_dashboard_quotient_cannot_carry_global_green
#print axioms SnPacketGame.local_dashboard_quotient_cannot_carry_evaluator_defect
#print axioms SnPacketGame.local_sheaf_consistency_does_not_prove_epk_equivalence

end SnPacketGame

