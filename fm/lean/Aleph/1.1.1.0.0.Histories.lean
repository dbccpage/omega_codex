import WitnessedDifference.PrefixEndpointAdmissibility

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/Batch01/Histories.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
Batch 01 history adapters.

Archive rows whose statements are the canonical prefix, endpoint, telescope,
and unsigned-report theorems are proved by citing
`WitnessedDifference.PrefixEndpointAdmissibility` (DER-208). The six
`LggrVIII` history fixtures keep the source statements, including the
associativity conjuncts the canonical module does not restate.
-/

namespace WitnessedDifference.LggrRecovery.Batch01.Histories

open WitnessedDifference.PrefixEndpointAdmissibility

def absInt (a : Int) : Int :=
  if a ≥ 0 then a else -a

theorem absInt_eq_qabs (a : Int) : absInt a = WitnessedDifference.ComponentReports.qabs a := by
  unfold absInt WitnessedDifference.ComponentReports.qabs
  split <;> split <;> omega

/-! ## Volume VII and VIII history rows, cited from DER-208 -/

/-- `LGGR-PVII-C-05`, two-step conjunct. -/
theorem two_step_telescope (x0 x1 x2 : Int) : (x1 - x0) + (x2 - x1) = x2 - x0 := by
  have h := sum_signedSteps x0 [x1, x2]
  simpa [sumInt, signedSteps, endpoint] using h

/-- `LGGR-PVII-C-05`, three-step conjunct. -/
theorem three_step_telescope (x0 x1 x2 x3 : Int) :
    (x1 - x0) + (x2 - x1) + (x3 - x2) = x3 - x0 := by
  have h := sum_signedSteps x0 [x1, x2, x3]
  simpa [sumInt, signedSteps, endpoint, Int.add_assoc] using h

/-- `LGGR-PVII-C-06`: step bounds on `(0, 1, 2)` do not give the endpoint bound. -/
theorem local_steps_do_not_imply_endpoint_bound :
    StepsBounded 1 [0, 1, 2] ∧ ¬ EndpointBounded 1 [0, 1, 2] :=
  ⟨steps_not_endpoint.1, steps_not_endpoint.2.1⟩

/-- Tuple form of `LGGR-PVII-C-07`. -/
def TupleEndpoint (B x0 x2 : Int) : Prop := absInt (x2 - x0) ≤ B

def EveryPrefixBounded3 (B x0 x1 x2 x3 : Int) : Prop :=
  TupleEndpoint B x0 x1 ∧ TupleEndpoint B x0 x2 ∧ TupleEndpoint B x0 x3

theorem every_prefix_strictly_stronger_than_endpoint :
    (∀ B x0 x1 x2 x3 : Int, EveryPrefixBounded3 B x0 x1 x2 x3 → TupleEndpoint B x0 x3) ∧
    (TupleEndpoint 1 0 1 ∧ ¬ EveryPrefixBounded3 1 0 1 2 1) := by
  refine ⟨fun _ _ _ _ _ h => h.2.2, ⟨?_, ?_⟩⟩
  · unfold TupleEndpoint absInt
    decide
  · intro h
    have h2 : absInt ((2 : Int) - 0) ≤ 1 := h.2.1
    unfold absInt at h2
    omega

/-- `LGGR-PVIII-C-06`, the list form of the same separation. -/
theorem prefix_strictly_stronger_than_endpoint :
    (∀ B H, PrefixBounded B H → EndpointBounded B H) ∧
    (EndpointBounded 1 [0, 1, 2, 1] ∧ ¬ PrefixBounded 1 [0, 1, 2, 1]) :=
  ⟨prefix_implies_endpoint, endpoint_not_implies_prefix⟩

/-- `LGGR-PVII-C-08` and `LGGR-PVIII-C-08`. -/
theorem unsigned_report_collision_archive :
    unsignedReport [0, 1, 0] = [1, 1] ∧ unsignedReport [0, 1, 2] = [1, 1] ∧
      endpointQuery 1 [0, 1, 0] = true ∧ endpointQuery 1 [0, 1, 2] = false :=
  unsigned_report_collision

/-- `LGGR-PVIII-C-05`: signed steps telescope for every finite history. -/
theorem streaming_chain_telescoping (x0 : Int) (xs : List Int) :
    sumInt (signedSteps x0 xs) = endpoint (x0 :: xs) - x0 :=
  sum_signedSteps x0 xs

/-- `LGGR-PVIII-C-07`: a prefix breach survives every extension. -/
theorem prefix_violation_monotonicity (B : Int) (H H' : List Int)
    (h : ¬ PrefixBounded B H) : ¬ PrefixBounded B (H ++ H') :=
  prefix_breach_persists B H H' h

/-! ## Six LggrVIII history fixtures, at the source strength -/

/-- Source `cross_branch_audit_splice_budget_breach`. The canonical `splice_breach`
is the history instance of the same witness. -/
theorem cross_branch_audit_splice_budget_breach :
    ∃ d1 d2 B : Int, B > 0 ∧ absInt d1 ≤ B ∧ absInt d2 ≤ B ∧ absInt (d1 + d2) > B := by
  refine ⟨2, 2, 3, ?_⟩
  unfold absInt
  decide

/-- Source `multi_stage_gluing_associativity_and_defect_bound`.
`Int.add_assoc` and `Bool.and_assoc` are restated here because DER-208 does not. -/
theorem multi_stage_gluing_associativity_and_defect_bound :
    (∀ d1 d2 d3 : Int, (d1 + d2) + d3 = d1 + (d2 + d3)) ∧
    (∀ e1 e2 e3 : Bool, ((e1 && e2) && e3) = (e1 && (e2 && e3))) ∧
    (absInt ((2 : Int) + (-2)) ≤ 2 ∧
      absInt ((2 : Int) + ((2 : Int) + (-2))) ≤ 2 ∧
      absInt ((2 : Int) + 2) > 2) := by
  refine ⟨fun _ _ _ => Int.add_assoc _ _ _, fun e1 e2 e3 => ?_, by decide⟩
  cases e1 <;> cases e2 <;> cases e3 <;> rfl

/-- Source `coarsened_macro_stage_masks_internal_prefix_breach`. -/
theorem coarsened_macro_stage_masks_internal_prefix_breach :
    (∀ B x0 x1 x2 x3 : Int,
      (absInt (x1 - x0) ≤ B ∧ absInt (x2 - x0) ≤ B ∧ absInt (x3 - x0) ≤ B) →
      (absInt (x1 - x0) ≤ B ∧ absInt (x3 - x0) ≤ B)) ∧
    ((absInt ((1 : Int) - 0) ≤ 2 ∧ absInt ((1 : Int) - 0) ≤ 2) ∧
      absInt ((3 : Int) - 0) > 2) := by
  refine ⟨?_, by decide⟩
  intro _ _ _ _ _ ⟨h1, _, h3⟩
  exact ⟨h1, h3⟩

def conventionalAccepts (local_ok endpoint_ok : Bool) : Bool :=
  local_ok && endpoint_ok

def lggrFullAccepts (local_ok endpoint_ok prefix_ok scope_ok obligations_clear : Bool) : Bool :=
  local_ok && endpoint_ok && prefix_ok && scope_ok && obligations_clear

/-- Source `deferred_obligation_and_scope_migration_separation`. -/
theorem deferred_obligation_and_scope_migration_separation :
    (∀ o1 o2 : Int, o1 ≥ 1 → o2 ≥ 0 → o1 + o2 ≥ 1) ∧
    (∀ loc ep pref sc ob : Bool,
      lggrFullAccepts loc ep pref sc ob = true → conventionalAccepts loc ep = true) ∧
    (conventionalAccepts true true = true ∧ lggrFullAccepts true true false true true = false) ∧
    (conventionalAccepts true true = true ∧ lggrFullAccepts true true true false true = false) ∧
    (conventionalAccepts true true = true ∧ lggrFullAccepts true true true true false = false) := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro _ _ ho1 _
    omega
  · intro loc ep pref sc ob
    cases loc <;> cases ep <;> cases pref <;> cases sc <;> cases ob <;> decide

/-- Source `sliding_window_green_vs_horizon_drift_breach`. -/
theorem sliding_window_green_vs_horizon_drift_breach
    (d1 d2 d3 d4 bW : Int) (hw1 : d1 + d2 ≤ bW) (hw2 : d3 + d4 ≤ bW) :
    ((d1 + d2 + d3 + d4) = (d1 + d2) + (d3 + d4) ∧ d1 + d2 + d3 + d4 ≤ 2 * bW) ∧
    (((1 : Int) + 1) ≤ 2 ∧ ((1 : Int) + 1 + 1 + 1) = 4 ∧ ((1 : Int) + 1 + 1 + 1) > 3) := by
  refine ⟨⟨by omega, by omega⟩, by decide⟩

/-- Source `arrival_order_endpoint_invariance_vs_prefix_divergence`. -/
theorem arrival_order_endpoint_invariance_vs_prefix_divergence (d1 d2 d3 : Int) :
    (d1 + d2 + d3 = d2 + d1 + d3 ∧ d1 + d2 + d3 = d3 + d2 + d1) ∧
    (((3 : Int) > 2) ∧ ((3 : Int) + (-2) ≤ 2) ∧
      ((-2 : Int) ≤ 2) ∧ ((-2 : Int) + 3 ≤ 2) ∧
      ((3 : Int) + (-2) = (-2 : Int) + 3)) := by
  refine ⟨⟨by omega, by omega⟩, by decide⟩

end WitnessedDifference.LggrRecovery.Batch01.Histories
