//! Statement mutations for `fm/lean/WitnessedDifference/EngineObstructionGate.lean`
//! (`DER-15050`, Wave 2 Test 4) that must fail to compile.
//!
//! Every mutation turns a theorem into a genuinely false mathematical statement:
//! - `M01`: `minResidue_unique_pair` flipped to `r1.i != r2.i` (false whenever `r1 = r2`)
//! - `M02`: unseen lookup `(1, 0)` on `r12JointProj` flipped from `none` to `some 0`
//! - `M03`: singleton `r12 0` on `a3` claimed `Recoverable` (false: `(0, 1)` collides)
//! - `M04`: Stage A refusal claimed to emit Stage B `MinResidue` (false: constructors disjoint)
//! - `M05`: `parity_dual_mask_sound` drops `dotF2 w b = true` (false at `w = 0, b = 0, x = 0`)
//! - `M06`: 3-cycle inconsistent `F_2` system claimed to have a `ParitySolution` (false: `0 = 1`)
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const ENGINE_GATE_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/EngineObstructionGate.lean",
    "EngineObstructionGateMutant.lean",
);

const ENGINE_GATE_MUTATIONS: &[Mutation] = &[
    (
        "M01_eog_minResidue_unique_flipped",
        "theorem minResidue_unique_pair {n : Nat} {Q A : Type}\n    {q : Fin n → Q} {a : Fin n → A} (r1 r2 : MinResidue q a) :\n    r1.i = r2.i ∧ r1.j = r2.j := by",
        "theorem minResidue_unique_pair {n : Nat} {Q A : Type}\n    {q : Fin n → Q} {a : Fin n → A} (r1 r2 : MinResidue q a) :\n    r1.i ≠ r2.i ∧ r1.j = r2.j := by",
    ),
    (
        "M02_eog_unseen_lookup_claims_some",
        "      lookupRow W.rows (⟨1, by decide⟩, ⟨1, by decide⟩) = some 0 ∧\n      lookupRow W.rows (⟨1, by decide⟩, ⟨0, by decide⟩) = none) := by",
        "      lookupRow W.rows (⟨1, by decide⟩, ⟨1, by decide⟩) = some 0 ∧\n      lookupRow W.rows (⟨1, by decide⟩, ⟨0, by decide⟩) = some 0) := by",
    ),
    (
        "M03_eog_r12_singleton_claims_recoverable",
        "    ¬ Recoverable (fun _ : Fin 1 => r12 0) a3 ∧\n    (∃ W : Factor r12JointProj a3,",
        "    Recoverable (fun _ : Fin 1 => r12 0) a3 ∧\n    (∃ W : Factor r12JointProj a3,",
    ),
    (
        "M04_eog_stageA_allows_stageB_residue",
        "    (∀ w : Factor q a, evaluateGate (some err) q a ≠ GateOutcome.stageBFactor w) ∧\n    (∀ r : MinResidue q a, evaluateGate (some err) q a ≠ GateOutcome.stageBResidue r) := by",
        "    (∀ w : Factor q a, evaluateGate (some err) q a ≠ GateOutcome.stageBFactor w) ∧\n    (∃ r : MinResidue q a, evaluateGate (some err) q a = GateOutcome.stageBResidue r) := by",
    ),
    (
        "M05_eog_parity_dual_mask_drops_b_witness",
        "theorem parity_dual_mask_sound {m k : Nat}\n    {A : Fin m → Fin k → Bool} {b : Fin m → Bool}\n    (w : Fin m → Bool)\n    (hann : ∀ c : Fin k, dotF2 w (fun r => A r c) = false)\n    (hb : dotF2 w b = true) :\n    ∀ x : Fin k → Bool, ¬ (∀ r : Fin m, dotF2 (A r) x = b r) := by",
        "theorem parity_dual_mask_sound {m k : Nat}\n    {A : Fin m → Fin k → Bool} {b : Fin m → Bool}\n    (w : Fin m → Bool)\n    (hann : ∀ c : Fin k, dotF2 w (fun r => A r c) = false) :\n    ∀ x : Fin k → Bool, ¬ (∀ r : Fin m, dotF2 (A r) x = b r) := by",
    ),
    (
        "M06_eog_cycle3_claims_parity_solution",
        "theorem cycle3_parity_dual_mask_witness :\n    Nonempty (ParityDualMask cycle3A cycle3b) ∧\n    ¬ Nonempty (ParitySolution cycle3A cycle3b) :=",
        "theorem cycle3_parity_dual_mask_witness :\n    Nonempty (ParityDualMask cycle3A cycle3b) ∧\n    Nonempty (ParitySolution cycle3A cycle3b) :=",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    ENGINE_GATE_HARNESS.assert_table_well_formed(ENGINE_GATE_MUTATIONS);
}

#[test]
fn original_compiles_and_mutations_fail_to_compile() {
    if !gate_on("original_compiles_and_mutations_fail_to_compile") {
        return;
    }
    let original = ENGINE_GATE_HARNESS.original();
    let control = ENGINE_GATE_HARNESS.compile(&original);
    assert!(
        control.ok(),
        "{} does not compile (code {:?})\n{}",
        ENGINE_GATE_HARNESS.source,
        control.code,
        control.out
    );

    let mut faults = Vec::new();
    for (label, old, new) in ENGINE_GATE_MUTATIONS {
        let count = original.matches(old).count();
        if count != 1 {
            faults.push(format!(
                "{label}: anchor occurs {count} times in {}",
                ENGINE_GATE_HARNESS.source
            ));
            continue;
        }
        if ENGINE_GATE_HARNESS.compile(&original.replacen(old, new, 1)).ok() {
            faults.push(format!("{label} still compiles in {}", ENGINE_GATE_HARNESS.source));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
