let meta = #{
    name: "woland-swarm",
    description: "Consolidate the Moscow/Woland corpus into experiments/woland_swarm/. Writes only that tree. Does not commit or push. Retires source trees only if you set args.request_source_retirement and resume the seal gate.",
    when_to_use: "Run from an omega_codex checkout that contains experiments/anomalon/MASTER_FILE_LIST.tsv. /woland-swarm with args.confirm_repo = omega_codex. Optional args.spec_path and args.request_source_retirement.",
    phases: [
        #{ title: "Survey", detail: "Baseline the read-only estates, inventory all 2622 manifest rows, prosecute the four source pillars" },
        #{ title: "Adjudicate", detail: "Freeze the decision register and the losing-ideas register" },
        #{ title: "Build", detail: "Lean modules, Python reference, primary tests, and the winning paper" },
        #{ title: "Red-team", detail: "Bypass tests, lean and pytest, one repair pass, then claim concordance" },
        #{ title: "Seal", detail: "Read-only seal. Source retirement only behind the resume gate" },
    ],
};

fn trimmed(s) {
    if type_of(s) != "string" {
        return "";
    }
    s.trim();
    s
}

fn output_map(r) {
    if r == () {
        return ();
    }
    if r.output == () {
        return ();
    }
    if type_of(r.output) != "map" {
        return ();
    }
    r.output
}

fn at(results, idx) {
    if type_of(results) != "array" {
        return ();
    }
    if idx < 0 || idx >= results.len() {
        return ();
    }
    results[idx]
}

fn eq_int(v, n) {
    if type_of(v) != "i64" && type_of(v) != "i32" {
        return false;
    }
    v == n
}

fn num_word(v) {
    if type_of(v) == "i64" || type_of(v) == "i32" {
        return v.to_string();
    }
    "unknown"
}

fn word_bool(v) {
    if v == true {
        return "yes";
    }
    if v == false {
        return "no";
    }
    "unknown"
}

fn clip(s, n) {
    let t = trimmed(s);
    if t.len() <= n {
        return t;
    }
    t.sub_string(0, n)
}

fn explicit_no(out) {
    out != () && out.ok == false
}

fn inventory_yes(out) {
    if out == () {
        return false;
    }
    if out.ok != true {
        return false;
    }
    if eq_int(out.row_count, 2622) == false {
        return false;
    }
    if eq_int(out.duplicate_paths, 0) == false {
        return false;
    }
    if eq_int(out.unmapped, 0) == false {
        return false;
    }
    if eq_int(out.build_artifact_count, 86) == false {
        return false;
    }
    if out.swarm3_readonly_ok != true {
        return false;
    }
    if out.genesis_readonly_ok != true {
        return false;
    }
    if out.prompt_ref_readonly_ok != true {
        return false;
    }
    if out.build_artifacts_excluded_ok != true {
        return false;
    }
    true
}

fn verify_yes(out) {
    if out == () {
        return false;
    }
    if out.ok != true {
        return false;
    }
    if out.lean_ok != true {
        return false;
    }
    if out.pytest_ok != true {
        return false;
    }
    true
}

fn seal_yes(out) {
    if out == () {
        return false;
    }
    if out.ok != true {
        return false;
    }
    if out.inventory_2622 != true {
        return false;
    }
    if out.claim_hygiene_ok != true {
        return false;
    }
    if out.readonly_estates_untouched != true {
        return false;
    }
    if out.lean_green != true {
        return false;
    }
    if out.pytest_green != true {
        return false;
    }
    true
}

fn fence(spec_path) {
    let s = "";
    s += "AuthorityEffect: None. You are one seat in the woland-swarm workflow on the omega_codex checkout. ";
    s += "Read the spec file before you write, using read_file: ";
    s += spec_path;
    s += ". If that file is missing, say so in note and follow this prompt. ";
    s += "Read experiments/anomalon/MASTER_FILE_LIST.tsv before you cite a repo path. ";
    s += "Use read_file and grep on the real files. Do not cite a path or line you did not open. ";
    s += "Do not invent Rust, Python, or Lean symbols. Mark a proposal you cannot find on disk as PROPOSED_NEW_ARTIFACT. ";
    s += "Do not commit, push, merge, or change git refs. Do not delete source trees. ";
    s += "Never write under code/rust/, experiments/pfp/, experiments/0_u0_u1_genesis_results/, experiments/ana_000_to_cog_war_asi/, .agents/, or the root AGENTS.md. ";
    s += "Never write under C:/Users/a343o/source/repos/anomalon. ";
    s += "Use Terms, holds_on, supplies_terms, and Receipt. Do not write the prose word admission. ";
    s += "In files you write, do not use these words: proves, guarantees, mathematically verifies, fundamentally, true intelligence, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely, weaponized. ";
    s += "Canonical and grading code uses exact int or fractions.Fraction only. No float, NaN, or Inf in hashes, prices, ranks, or grades. ";
    s += "Keep authorized_by and AuthorityEffect at None. Do not read secrets from .env into the repo. ";
    s += "Set ok true only after you re-read the first lines of each file you wrote. ";
    s
}

fn own(paths_sentence) {
    let s = "You may create or overwrite only these paths: ";
    s += paths_sentence;
    s += ". If you need any other path, set ok false and write nothing else. ";
    s
}

fn job(prompt, label, mode, schema, phase_name) {
    #{
        prompt: prompt,
        label: label,
        capability_mode: mode,
        output_schema: schema,
        phase: phase_name,
    }
}

let status_schema = #{
    "type": "object",
    "required": ["ok", "note"],
    "properties": #{
        "ok": #{ "type": "boolean" },
        "note": #{ "type": "string" },
        "wrote": #{
            "type": "array",
            "maxItems": 8,
            "items": #{ "type": "string" },
        },
        "finding_count": #{ "type": "integer" },
    },
};

let inventory_schema = #{
    "type": "object",
    "required": ["ok", "note", "row_count", "duplicate_paths", "unmapped", "build_artifact_count", "swarm3_readonly_ok", "genesis_readonly_ok", "prompt_ref_readonly_ok", "build_artifacts_excluded_ok"],
    "properties": #{
        "ok": #{ "type": "boolean" },
        "note": #{ "type": "string" },
        "row_count": #{ "type": "integer" },
        "duplicate_paths": #{ "type": "integer" },
        "unmapped": #{ "type": "integer" },
        "build_artifact_count": #{ "type": "integer" },
        "swarm3_readonly_ok": #{ "type": "boolean" },
        "genesis_readonly_ok": #{ "type": "boolean" },
        "prompt_ref_readonly_ok": #{ "type": "boolean" },
        "build_artifacts_excluded_ok": #{ "type": "boolean" },
    },
};

let verify_schema = #{
    "type": "object",
    "required": ["ok", "note", "lean_ok", "pytest_ok"],
    "properties": #{
        "ok": #{ "type": "boolean" },
        "note": #{ "type": "string" },
        "lean_ok": #{ "type": "boolean" },
        "pytest_ok": #{ "type": "boolean" },
        "wrote": #{
            "type": "array",
            "maxItems": 4,
            "items": #{ "type": "string" },
        },
    },
};

let seal_schema = #{
    "type": "object",
    "required": ["ok", "note", "inventory_2622", "claim_hygiene_ok", "readonly_estates_untouched", "lean_green", "pytest_green"],
    "properties": #{
        "ok": #{ "type": "boolean" },
        "note": #{ "type": "string" },
        "inventory_2622": #{ "type": "boolean" },
        "claim_hygiene_ok": #{ "type": "boolean" },
        "readonly_estates_untouched": #{ "type": "boolean" },
        "lean_green": #{ "type": "boolean" },
        "pytest_green": #{ "type": "boolean" },
        "blocker_count": #{ "type": "integer" },
    },
};

if args == () || type_of(args) != "map" {
    pause("verification", "Pass an object with confirm_repo set to omega_codex. Optional fields: spec_path, request_source_retirement. request_source_retirement true later pauses for a resume that deletes experiments/anomalon, experiments/qm_reasoner, and experiments/myasi.");
}
if args.confirm_repo != "omega_codex" {
    pause("verification", "Refusing to run until confirm_repo is omega_codex. Run this from the omega_codex checkout that contains experiments/anomalon/MASTER_FILE_LIST.tsv.");
}

let spec_path = "C:/Users/a343o/Downloads/woland.md";
if type_of(args.spec_path) == "string" {
    let given = trimmed(args.spec_path);
    if given != "" {
        spec_path = given;
    }
}
let retire_requested = args.request_source_retirement == true;
log("woland-swarm spec " + spec_path);
if retire_requested {
    log("source retirement was requested; it still waits for every gate and a resume");
}

phase("Survey");
let base_prompt = fence(spec_path);
base_prompt += own("experiments/woland_swarm/_survey/readonly_baseline.txt");
base_prompt += "Run git status --short and git diff --name-only limited to code/rust, experiments/pfp, experiments/0_u0_u1_genesis_results, experiments/ana_000_to_cog_war_asi, .agents, and AGENTS.md. ";
base_prompt += "Write both outputs into experiments/woland_swarm/_survey/readonly_baseline.txt. ";
base_prompt += "If the commands cannot run, write BASELINE_UNAVAILABLE and set ok false. Do not modify those estates. ";
let baseline = agent(base_prompt, #{
    label: "readonly-baseline",
    capability_mode: "read-only",
    output_schema: status_schema,
    phase: "Survey",
});
let baseline_out = output_map(baseline);
log("readonly baseline " + word_bool(baseline_out != () && baseline_out.ok == true));

let a1_prompt = fence(spec_path);
a1_prompt += own("experiments/woland_swarm/FILE_INVENTORY.tsv and experiments/woland_swarm/FILE_INVENTORY.md");
a1_prompt += "Count data rows in experiments/anomalon/MASTER_FILE_LIST.tsv. The header is scope_group, top_subfolder, repo_rel_path, extension, bytes, file_kind, sha256. ";
a1_prompt += "The 2026-12-08 checkout has 2622 data rows. If the count differs, still copy every data row, set ok false, and put the true count in row_count. ";
a1_prompt += "Write FILE_INVENTORY.tsv with columns scope_group, repo_rel_path, sha256, bytes, file_kind, subsystem_pillar, disposition, target_path_in_woland_swarm, losing_id. ";
a1_prompt += "subsystem_pillar is one of woland, moscow, pfp, pciv, operads, eis, cog_ops, oeos, lggr_coda, gov_ops, v0, arch_review, swarm, qm_reasoner, myasi, genesis_ctrl, readonly_ref. ";
a1_prompt += "disposition is one of WINNING_ABSORB, SUPERSEDED_MERGE, LOSING_RETIRE, READONLY_EXTERNAL_REF, EXCLUDED_BUILD_OR_CACHE. ";
a1_prompt += "Tag every file_kind build_artifact as EXCLUDED_BUILD_OR_CACHE. Expect 86. Set build_artifact_count and build_artifacts_excluded_ok. ";
a1_prompt += "Tag every path under code/rust/anomalon/swarm3_pilots/ as READONLY_EXTERNAL_REF. Expect 37. Set swarm3_readonly_ok only if all of them are tagged that way. ";
a1_prompt += "Tag every path under experiments/0_u0_u1_genesis_results/ as READONLY_EXTERNAL_REF. Expect 35. Set genesis_readonly_ok only if all of them are tagged that way. ";
a1_prompt += "Tag every scope_group prompt_referenced_readonly row as READONLY_EXTERNAL_REF. Expect 178. Set prompt_ref_readonly_ok only if all of them are tagged that way. ";
a1_prompt += "Every remaining row gets exactly one of WINNING_ABSORB, SUPERSEDED_MERGE, or LOSING_RETIRE. unmapped must be 0. duplicate_paths must be 0. ";
a1_prompt += "Leave target_path_in_woland_swarm blank for READONLY_EXTERNAL_REF and EXCLUDED_BUILD_OR_CACHE. Use losing_id LOSS-PENDING only on LOSING_RETIRE rows. ";
a1_prompt += "FILE_INVENTORY.md states the counts and the four-part claim boundary: what the table supports, what it does not support, the narrowest claim, and the next check. ";
a1_prompt += "You may run py -3.12 only to read that TSV and write the two output files. ";

let b1_prompt = fence(spec_path);
b1_prompt += own("experiments/woland_swarm/_survey/b1_alpha_v0.md");
b1_prompt += "Prosecute experiments/anomalon/architecture_review/099_project_anomalon and experiments/anomalon/omega_engine_v0. ";
b1_prompt += "Open the indexes and the files that state Layer B f64 SBE purity or entropy, QUIP, unproved perception functors, auto-CRYSTALLIZED promotion, dangling ENC-1252 through ENC-1254, and unproved self-derivation. ";
b1_prompt += "Write one section per item you opened: repo path, line if you saw it, the claim, the witness or counterexample, and whether it loses. ";
b1_prompt += "End with a list of directories you did not open. finding_count is the number of losing items, not the number of files. ";
b1_prompt += "This seat does not read all 2622 files. Do not claim that it did. ";

let b2_prompt = fence(spec_path);
b2_prompt += own("experiments/woland_swarm/_survey/b2_woland_moscow.md");
b2_prompt += "Prosecute experiments/anomalon/woland, experiments/anomalon/000_oepfp through experiments/anomalon/009_oeops, experiments/anomalon/architecture_review/swarm3, and experiments/anomalon/architecture_review/non_woland_swarm_design.md. ";
b2_prompt += "Open the files that bear on three-scheduler conflation, BoundaryRecord scaffolds, HIDDEN_KEYS denylist, json dumps with a string default, the p=5 versus p=7 non-affine counterexample, W3 through W5 skill labels, stale 000_oepfp catalog or renderer notes, and OBS-01 through OBS-11. ";
b2_prompt += "Cite only lines you opened. End with directories you did not open. finding_count is the number of losing items. ";

let b3_prompt = fence(spec_path);
b3_prompt += own("experiments/woland_swarm/_survey/b3_pfp_eis_pciv.md");
b3_prompt += "Prosecute the named PFP, operad, EIS, PCIV, and qm_reasoner defects. ";
b3_prompt += "Read these paths when they exist: code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs, experiments/pfp/pfp/domain/immune/danger_gate.py, code/rust/protocol/pfp_immune/main.rs, experiments/pfp/eis/antiskills/admitted/registry.json, experiments/pfp/operads/skill_operad/yaml/op_inventory.yaml, and the experiments/qm_reasoner tree. ";
b3_prompt += "Cover Signal-2-alone lockdown, the disconnected anti-skill registries, Treg tau drift against FDP at most 1/10, the 14.30x empty-output pass, UNMEASURED_CURVATURE, an uncompiled Mathlib sketch, a v_Q=2 gate, a tautological none theorem, and f64 leaks. ";
b3_prompt += "code/rust and experiments/pfp are read-only. Write only your survey note. Cite only lines you opened. finding_count is the number of losing items. ";

let b4_prompt = fence(spec_path);
b4_prompt += own("experiments/woland_swarm/_survey/b4_myasi_genesis.md");
b4_prompt += "Prosecute experiments/myasi and, as read-only, experiments/0_u0_u1_genesis_results. ";
b4_prompt += "Cover identity lift, loop repair on disconnected components, zero-boundary-sum versus an empty fiber, s_n equal to dim H, the S(2) to S(3) gap, boolean caller-judge spoofing, and countermodels named O017, O018, O030, and O047 when those labels exist on disk. ";
b4_prompt += "Cite only lines you opened. Do not edit the genesis tree. finding_count is the number of losing items. End with files you did not open. ";

let survey_jobs = [];
survey_jobs.push(job(a1_prompt, "a1-inventory", "execute", inventory_schema, "Survey"));
survey_jobs.push(job(b1_prompt, "b1-alpha-v0", "read-write", status_schema, "Survey"));
survey_jobs.push(job(b2_prompt, "b2-woland-moscow", "read-write", status_schema, "Survey"));
survey_jobs.push(job(b3_prompt, "b3-pfp-eis-pciv", "read-write", status_schema, "Survey"));
survey_jobs.push(job(b4_prompt, "b4-myasi-genesis", "read-write", status_schema, "Survey"));
let survey = parallel(survey_jobs);
let a1 = output_map(at(survey, 0));
let b1 = output_map(at(survey, 1));
let b2 = output_map(at(survey, 2));
let b3 = output_map(at(survey, 3));
let b4 = output_map(at(survey, 4));
let row_shown = ();
if a1 != () {
    row_shown = a1.row_count;
}
log("inventory gate " + word_bool(inventory_yes(a1)) + " rows " + num_word(row_shown));
log("survey notes b1=" + word_bool(b1 != () && b1.ok == true) + " b2=" + word_bool(b2 != () && b2.ok == true) + " b3=" + word_bool(b3 != () && b3.ok == true) + " b4=" + word_bool(b4 != () && b4.ok == true));

phase("Adjudicate");
let a2_prompt = fence(spec_path);
a2_prompt += own("experiments/woland_swarm/DECISION_CLOSURE_REGISTER.md and experiments/woland_swarm/README.md");
a2_prompt += "Read experiments/anomalon/MOSCOW_SYSTEM_MAP.md, experiments/anomalon/WOLAND_RETINUE_V01_OUTLINE.md, experiments/anomalon/WOLAND_CRATE_BOUNDARY_REVIEW.md, experiments/anomalon/PHASE2_RESEARCH_DESIGN.md, experiments/anomalon/wave0_spine_lock.json, and experiments/anomalon/README.md before you close a decision. ";
a2_prompt += "Write DECISION_CLOSURE_REGISTER.md with one row each for D-wo_005-1, W-02, W-03, W-04, W-05, OP-DEC-01 through OP-DEC-06, EIS-DEC-01 through EIS-DEC-06, PCIV-DEC-01 through PCIV-DEC-05, WOL-DEC-01, WOL-DEC-02, COG-DEC-01, COG-DEC-02, OS-DEC-01, OS-DEC-02, DX1, RQ-WOL-04, OBS-03, OBS-04, OBS-06, OBS-07, OBS-10, OBS-11, CHAL-12, and Wave 1 manifest drift. ";
a2_prompt += "Each row has disposition CLOSED or OPEN, the file you opened, the narrow claim, what the row does not support, and the next test if OPEN. Do not close an item you did not find on disk. ";
a2_prompt += "The winning stack in the register is a thin zero-math woland executable boundary, a five-seat blind protocol named Construct Discriminate Check Critique Integrate, a seven-stage perimeter, an eight-letter DDC tape, a four-move witness tower, three-stratum operads, a two-signal danger gate, and a three-state budget ledger. ";
a2_prompt += "README.md is an architecture map plus these reproduction commands and no others: lake build from experiments/woland_swarm/lean4 with leanprover/lean4:v4.33.0 and warningAsError, then py -3.12 -m pytest -q experiments/woland_swarm/code/tests with an explicit basetemp under experiments/woland_swarm/.pytest_tmp that the verifier deletes. ";
a2_prompt += "State AuthorityEffect None and the four-part claim boundary in both files. ";

let b5_prompt = fence(spec_path);
b5_prompt += own("experiments/woland_swarm/LOSING_IDEAS.md and experiments/woland_swarm/losing_ideas.yaml");
b5_prompt += "Read the four survey notes if they exist: experiments/woland_swarm/_survey/b1_alpha_v0.md, experiments/woland_swarm/_survey/b2_woland_moscow.md, experiments/woland_swarm/_survey/b3_pfp_eis_pciv.md, experiments/woland_swarm/_survey/b4_myasi_genesis.md. ";
b5_prompt += "Deduplicate them into LOSS-001 upward. Fields: losing_id, category, source_file_and_line, claim_or_mechanism, why_it_lost_witness, winning_replacement_in_woland_swarm, test_or_theorem_ref. ";
b5_prompt += "category is one of MathematicalRefutation, TautologicalOrVacuousGate, ArchitecturalConflict, ScopeOverclaim, UncompiledOrFloatDefect. ";
b5_prompt += "Drop any item whose path you cannot open. Re-open the cited line before you keep the item. ";
let b1_note = "";
let b2_note = "";
let b3_note = "";
let b4_note = "";
if b1 != () {
    b1_note = b1.note;
}
if b2 != () {
    b2_note = b2.note;
}
if b3 != () {
    b3_note = b3.note;
}
if b4 != () {
    b4_note = b4.note;
}
b5_prompt += "Survey seat notes, not verdicts: b1 ";
b5_prompt += clip(b1_note, 180);
b5_prompt += " | b2 ";
b5_prompt += clip(b2_note, 180);
b5_prompt += " | b3 ";
b5_prompt += clip(b3_note, 180);
b5_prompt += " | b4 ";
b5_prompt += clip(b4_note, 180);
b5_prompt += ". finding_count is the number of LOSS rows you kept. ";

let adj_jobs = [];
adj_jobs.push(job(a2_prompt, "a2-architecture", "read-write", status_schema, "Adjudicate"));
adj_jobs.push(job(b5_prompt, "b5-losing-ideas", "read-write", status_schema, "Adjudicate"));
let adj = parallel(adj_jobs);
let a2 = output_map(at(adj, 0));
let b5 = output_map(at(adj, 1));
let loss_count = ();
if b5 != () {
    loss_count = b5.finding_count;
}
log("architecture " + word_bool(a2 != () && a2.ok == true) + " losing-ideas " + word_bool(b5 != () && b5.ok == true) + " count " + num_word(loss_count));

phase("Build");
let a3_prompt = fence(spec_path);
a3_prompt += own("experiments/woland_swarm/lean4/lean-toolchain, experiments/woland_swarm/lean4/lakefile.toml, and experiments/woland_swarm/lean4/WolandSwarmCore.lean");
a3_prompt += "Write lean-toolchain as the single line leanprover/lean4:v4.33.0. ";
a3_prompt += "Write lakefile.toml with two lean_lib entries named WolandSwarmCore and WolandSwarmMachine and those defaultTargets. Do not add Mathlib. ";
a3_prompt += "WolandSwarmCore.lean imports Init only. Zero sorry. Zero custom axioms. ";
a3_prompt += "Include a quotient-factorization statement tied to fiber constancy, a carrier collision of the pair (0,0) against (1,-1) under coordinate sum, a three-bit join where AB and BC are the pairs 00 and 11 while AC is 01 and 10, a positive control where AC is 00 and 11, a chromatic tag-width lower bound, an edge-versus-loop component bound, a strict improvement horizon of at most N-1 steps on N reports, and one LGGR defect example where the global factor minus the product of local factors equals -1. ";
a3_prompt += "Do not prove a theorem whose hypothesis is identical to its conclusion. Add a comment naming the source label SW-01, SW-02, SW-04, or SW-12 next to the matching theorem. ";

let a4_prompt = fence(spec_path);
a4_prompt += own("experiments/woland_swarm/lean4/WolandSwarmMachine.lean");
a4_prompt += "Do not edit lakefile.toml or lean-toolchain. Import Init only. Zero sorry. Zero custom axioms. Zero Mathlib. ";
a4_prompt += "Define a four-move witness tower whose moves are discharge, build, enlarge, and refuse. ";
a4_prompt += "Define the demand step s_next = s - d + b on integers, and an xrx refusal that does not change the demand the way a successful build does. ";
a4_prompt += "Define a four-bit receipt with fields passedLocally, holdsJointly, authorized, and actuallyRan. Include a concrete receipt where passedLocally is true and both holdsJointly and authorized are false. ";
a4_prompt += "Show AuthorityEffect.none is preserved by every host-step constructor you define. Do not use a hypothesis that assumes the effect is already none in order to conclude that it is not a certified kernel. ";

let a5_prompt = fence(spec_path);
a5_prompt += own("experiments/woland_swarm/code/woland_swarm/__init__.py, experiments/woland_swarm/code/woland_swarm/machine.py, and experiments/woland_swarm/code/woland_swarm/fold.py");
a5_prompt += "Write an empty package init. Implement an event fold and a demand register. s_next = s - d + b on int or fractions.Fraction. ";
a5_prompt += "Implement xrx refusal, a closed eight-letter tape E R C I Lambda D M T, nine up-lift bits, NoLiftLaundering, predecessor-digest chaining, and a split between an idempotent action id and a conflicting action id. ";
a5_prompt += "Reject float, bool used as a number, and any digest that calls str on an unknown object. ";

let a6_prompt = fence(spec_path);
a6_prompt += own("experiments/woland_swarm/code/woland_swarm/seats.py and experiments/woland_swarm/code/woland_swarm/ledger.py");
a6_prompt += "Implement the five seats Construct, Discriminate, Check, Critique, and Integrate. Integrate must not receive the other seats raw text before the seal step. ";
a6_prompt += "Implement a StimulusProjectionV1 allowlist. Keys outside the allowlist are dropped. A hidden-key synonym is a refusal, not a silent pass. ";
a6_prompt += "Implement a three-state budget ledger: PreflightRefused spends 0 and does not increment model calls; OutcomeUnknown keeps the reservation and does not refund; Settled records the final integer spend. ";
a6_prompt += "Record a 2R+4 slot reservation as integers. Reject 0 and 1 where a bool is required, using type is bool. ";

let a7_prompt = fence(spec_path);
a7_prompt += own("experiments/woland_swarm/code/woland_swarm/checkers.py and experiments/woland_swarm/code/woland_swarm/operad_eis_pciv.py");
a7_prompt += "Implement exact rational checks for rank of QD equals rank of D, consecutive coboundary composition equal to zero, the three-bit join obstruction and its positive control, and an operational quotient where A composed with A is A while a concrete A composed with B differs from B composed with A. ";
a7_prompt += "Implement a two-signal danger gate. Signal 2 alone raises TWO_SIGNAL_COLLAPSE and must not take the both-signals path. ";
a7_prompt += "Hill coefficients are integers from 1 through 16. Treg FDP uses integer counts, refuses fewer than 10 samples, and refuses a ratio above 1/10. ";
a7_prompt += "Implement an eight-field prompt genome, a protected-span mutation refusal, and a split between a causal inheritance edge and a retrieved precedent. ";
a7_prompt += "QR06 through QR10 diagnostics return a result whose authority effect is None and do not use float. ";

let a8_prompt = fence(spec_path);
a8_prompt += own("experiments/woland_swarm/code/woland_swarm/woland_port.py");
a8_prompt += "Implement SwarmSpecializationV1 as a narrowing check: child ports and routing terminals are subsets of the parent, max rounds is an int from 1 through 10, and max cost 0 disables paid dispatch. ";
a8_prompt += "Implement RuntimeRefusalV1 for the offline seam. A canonical term rejects float and rejects a bool passed where an int is required. ";
a8_prompt += "The sandbox result on this host is IsolationUnavailable. Do not return a successful isolation value. ";

let build_jobs = [];
build_jobs.push(job(a3_prompt, "a3-lean-core", "read-write", status_schema, "Build"));
build_jobs.push(job(a4_prompt, "a4-lean-machine", "read-write", status_schema, "Build"));
build_jobs.push(job(a5_prompt, "a5-python-fold", "read-write", status_schema, "Build"));
build_jobs.push(job(a6_prompt, "a6-python-seats", "read-write", status_schema, "Build"));
build_jobs.push(job(a7_prompt, "a7-python-checkers", "read-write", status_schema, "Build"));
build_jobs.push(job(a8_prompt, "a8-python-port", "read-write", status_schema, "Build"));
let built = parallel(build_jobs);
let a3 = output_map(at(built, 0));
let a4 = output_map(at(built, 1));
let a5 = output_map(at(built, 2));
let a6 = output_map(at(built, 3));
let a7 = output_map(at(built, 4));
let a8 = output_map(at(built, 5));
log("lean/python seats a3=" + word_bool(a3 != () && a3.ok == true) + " a4=" + word_bool(a4 != () && a4.ok == true) + " a5=" + word_bool(a5 != () && a5.ok == true) + " a6=" + word_bool(a6 != () && a6.ok == true) + " a7=" + word_bool(a7 != () && a7.ok == true) + " a8=" + word_bool(a8 != () && a8.ok == true));

let a9_prompt = fence(spec_path);
a9_prompt += own("experiments/woland_swarm/code/tests/test_woland_swarm.py");
a9_prompt += "Read the Python modules under experiments/woland_swarm/code/woland_swarm before you write assertions. ";
a9_prompt += "Put code/ on sys.path from the test file location. Use no unittest.mock, no MagicMock, and no network. ";
a9_prompt += "Cover the demand step, xrx refusal, eight-letter tape, nine up-lift bits, five-seat blind seal, allowlist drop, three-state ledger including a refused OutcomeUnknown refund, rank and coboundary checks, TWO_SIGNAL_COLLAPSE, Hill bounds, Treg sample floor, genome and protected span, specialization narrowing, float refusal, bool coercion refusal, and IsolationUnavailable. ";
a9_prompt += "Include the six negative controls as assertions on this reference engine, not as claims about an outside benchmark: WF52 records a custody drift rather than an error-free sweep; WF53 records no offline delivery delta; GUEST_SHOWCASE_V1RC records no holdout delta; R2 through R4 keep host enforcement apart from in-prompt guidance; a 14.30x lexical ratio with empty output is not a pass; the sandbox returns IsolationUnavailable. ";
a9_prompt += "Add at least one mutation-kill assertion per invariant: a one-line behavior change would fail that assertion. ";

let b6_prompt = fence(spec_path);
b6_prompt += own("experiments/woland_swarm/paper.md");
b6_prompt += "Read DECISION_CLOSURE_REGISTER.md and LOSING_IDEAS.md when they exist. Read the Lean and Python files only to name what they contain. ";
b6_prompt += "paper.md describes the winning woland_swarm design: Terms, the five-seat blind topology, the seven-stage perimeter, the eight-letter tape, the thin executable seam, three-stratum operads, the two-signal gate, the two-graph genome split, the four-move tower, and the three-state ledger. ";
b6_prompt += "Every numbered claim WS-01 upward says what was checked, what was not checked, the narrowest claim, and the next test. ";
b6_prompt += "Do not describe a losing idea as if it were part of the winning design. Point those to LOSING_IDEAS.md. ";
b6_prompt += "Do not say that lake or pytest has already passed. ";

let paper_jobs = [];
paper_jobs.push(job(a9_prompt, "a9-tests", "read-write", status_schema, "Build"));
paper_jobs.push(job(b6_prompt, "b6-paper", "read-write", status_schema, "Build"));
let paper = parallel(paper_jobs);
let a9 = output_map(at(paper, 0));
let b6 = output_map(at(paper, 1));
log("primary tests " + word_bool(a9 != () && a9.ok == true) + " paper " + word_bool(b6 != () && b6.ok == true));

phase("Red-team");
let b8_prompt = fence(spec_path);
b8_prompt += "Read experiments/woland_swarm/lean4/WolandSwarmCore.lean and experiments/woland_swarm/lean4/WolandSwarmMachine.lean. Write no files. ";
b8_prompt += "Set ok true only if both files import Init only, contain zero sorry, contain zero custom axiom declarations, do not import Mathlib, and do not prove a theorem by assuming the conclusion. ";
b8_prompt += "Put each defect you found in note, with the file and the theorem name. If a file is missing, set ok false. ";
b8_prompt += "You are a skeptic. A missing file is a defect. A theorem you did not read is not clean. ";

let b9_prompt = fence(spec_path);
b9_prompt += own("experiments/woland_swarm/code/tests/test_adversarial_bypasses.py");
b9_prompt += "Read the package and test_woland_swarm.py. Add hostile tests that attempt receipt forgery, a float inside a canonical term, 0 and 1 where a bool is required, an OutcomeUnknown auto-refund, signal-2-alone lockdown, a hidden-key synonym, and setting authorized true because passedLocally is true. ";
b9_prompt += "Each test must call the real functions. No mocks. If a function is missing, write the test so it fails on the import or the missing attribute, and set ok false. ";
b9_prompt += "Do not edit the implementation to make a hostile test pass. ";

let red_jobs = [];
red_jobs.push(job(b8_prompt, "b8-lean-redteam", "read-only", status_schema, "Red-team"));
red_jobs.push(job(b9_prompt, "b9-bypass-tests", "read-write", status_schema, "Red-team"));
let red = parallel(red_jobs);
let b8 = output_map(at(red, 0));
let b9 = output_map(at(red, 1));
log("lean red-team " + word_bool(b8 != () && b8.ok == true) + " bypass tests " + word_bool(b9 != () && b9.ok == true));

let a10_prompt = fence(spec_path);
a10_prompt += own("experiments/woland_swarm/verification_receipt.json");
a10_prompt += "Run lake build in experiments/woland_swarm/lean4 with warnings as errors on leanprover/lean4 v4.33.0. Record standard output and the exit code. ";
a10_prompt += "Run print-axioms style output for the public theorems in WolandSwarmCore and WolandSwarmMachine. If you cannot, set lean_ok false. ";
a10_prompt += "Run py -3.12 -m pytest -q experiments/woland_swarm/code/tests --basetemp=experiments/woland_swarm/.pytest_tmp and then delete that basetemp directory. ";
a10_prompt += "Write verification_receipt.json with authority_effect None, the two exit codes, and the axiom text. ";
a10_prompt += "Set lean_ok true only for exit code 0 with no sorry and no extra axioms. Set pytest_ok true only for exit code 0. Set ok true only when both are true. ";
a10_prompt += "Do not edit Lean or Python sources in this seat. ";
let verify = agent(a10_prompt, #{
    label: "a10-verify",
    capability_mode: "execute",
    output_schema: verify_schema,
    phase: "Red-team",
});
let verify_out = output_map(verify);
let repaired = false;
if explicit_no(verify_out) || (verify_out != () && verify_out.lean_ok == false) || (verify_out != () && verify_out.pytest_ok == false) {
    repaired = true;
    log("verification failed; one repair pass");
    let repair_prompt = fence(spec_path);
    repair_prompt += "You may edit files only under experiments/woland_swarm/. Do not delete FILE_INVENTORY.tsv. Do not touch the read-only estates. Do not commit. ";
    repair_prompt += "Read experiments/woland_swarm/verification_receipt.json and the Lean and Python files. Fix the smallest cause of the recorded lean or pytest failure. ";
    let repair_note = "";
    if verify_out != () {
        repair_note = verify_out.note;
    }
    repair_prompt += "Verifier note: ";
    repair_prompt += clip(repair_note, 500);
    repair_prompt += ". Set ok true only if you changed something and re-read it. If the failure is a missing tool, set ok false and write nothing. ";
    let repair = agent(repair_prompt, #{
        label: "repair-woland-swarm",
        capability_mode: "execute",
        output_schema: status_schema,
        phase: "Red-team",
    });
    log("repair " + word_bool(output_map(repair) != () && output_map(repair).ok == true));
    verify = agent(a10_prompt, #{
        label: "a10-verify-again",
        capability_mode: "execute",
        output_schema: verify_schema,
        phase: "Red-team",
    });
    verify_out = output_map(verify);
    b8 = output_map(agent(b8_prompt, #{
        label: "b8-lean-redteam-again",
        capability_mode: "read-only",
        output_schema: status_schema,
        phase: "Red-team",
    }));
    log("reverify lean " + word_bool(verify_out != () && verify_out.lean_ok == true) + " pytest " + word_bool(verify_out != () && verify_out.pytest_ok == true));
}

let b7_prompt = fence(spec_path);
b7_prompt += own("experiments/woland_swarm/paper_claim_ledger.md, experiments/woland_swarm/paper_claim_ledger.yaml, and experiments/woland_swarm/paper_change_log.md");
b7_prompt += "Read paper.md, both Lean files, both test files, and verification_receipt.json when it exists. ";
b7_prompt += "Write one WS row per claim that names the theorem and the test function you opened. If a sentence in the paper is wider than that pair, narrow the paper sentence is not your job: record the downgrade in paper_change_log.md and mark the ledger row OPEN. ";
b7_prompt += "You may edit paper.md only to delete or narrow a sentence that exceeds its witness. You may not edit Lean or Python. ";
b7_prompt += "Do not mark a row checked when lean_ok or pytest_ok was not true in the receipt. ";
let lean_word = "unknown";
let pytest_word = "unknown";
if verify_out != () {
    lean_word = word_bool(verify_out.lean_ok);
    pytest_word = word_bool(verify_out.pytest_ok);
}
b7_prompt += "Current verifier lean_ok ";
b7_prompt += lean_word;
b7_prompt += " pytest_ok ";
b7_prompt += pytest_word;
b7_prompt += ". ";
let b7 = output_map(agent(b7_prompt, #{
    label: "b7-concordance",
    capability_mode: "read-write",
    output_schema: status_schema,
    phase: "Red-team",
}));
log("concordance " + word_bool(b7 != () && b7.ok == true));

phase("Seal");
let b10_prompt = fence(spec_path);
b10_prompt += "Write no files. Read experiments/woland_swarm/FILE_INVENTORY.tsv, FILE_INVENTORY.md, verification_receipt.json, paper.md, paper_claim_ledger.md, LOSING_IDEAS.md, and experiments/woland_swarm/_survey/readonly_baseline.txt. ";
b10_prompt += "Set inventory_2622 true only if you count 2622 data rows, zero duplicate repo_rel_path values, 86 EXCLUDED_BUILD_OR_CACHE rows, and the required READONLY_EXTERNAL_REF tags for swarm3 pilots, genesis results, and prompt_referenced_readonly. ";
b10_prompt += "Set claim_hygiene_ok true only if the paper, the register, the losing-ideas file, and the inventory markdown avoid the banned hype words and avoid the prose word admission. ";
b10_prompt += "Re-run git status --short and git diff --name-only on code/rust, experiments/pfp, experiments/0_u0_u1_genesis_results, experiments/ana_000_to_cog_war_asi, .agents, and AGENTS.md. ";
b10_prompt += "Set readonly_estates_untouched true only if those outputs match the baseline file, or both are empty. A new or modified path under those estates sets the flag false. ";
b10_prompt += "Set lean_green and pytest_green only from exit codes recorded in verification_receipt.json, not from prose. ";
b10_prompt += "Set ok true only when all five flags are true. blocker_count is the number of failed flags plus any missing file. ";
b10_prompt += "Do not delete experiments/anomalon, experiments/qm_reasoner, or experiments/myasi. ";
let b10 = output_map(agent(b10_prompt, #{
    label: "b10-seal",
    capability_mode: "read-only",
    output_schema: seal_schema,
    phase: "Seal",
}));
log("seal " + word_bool(seal_yes(b10)));

let gates_yes = inventory_yes(a1) && verify_yes(verify_out) && seal_yes(b10) && b8 != () && b8.ok == true && b5 != () && b5.ok == true && b7 != () && b7.ok == true;
let retirement = "not_requested";
if retire_requested {
    retirement = "blocked";
}
if retire_requested && gates_yes {
    await_user("verification", "Every recorded gate is yes. Resume only if you want this run to delete experiments/anomalon, experiments/qm_reasoner, and experiments/myasi. Stopping here keeps those trees. The run will not commit or push.");
    let cleanup_prompt = fence(spec_path);
    cleanup_prompt += "Delete only these three directories if they still exist: experiments/anomalon, experiments/qm_reasoner, and experiments/myasi. ";
    cleanup_prompt += "Do not delete experiments/woland_swarm. Do not delete or edit code/rust, experiments/pfp, experiments/0_u0_u1_genesis_results, experiments/ana_000_to_cog_war_asi, .agents, or AGENTS.md. ";
    cleanup_prompt += "Do not commit, push, or merge. Set ok true only if those three directories are gone and the read-only estates are still present. ";
    let cleanup = output_map(agent(cleanup_prompt, #{
        label: "retire-sources",
        capability_mode: "execute",
        output_schema: status_schema,
        phase: "Seal",
    }));
    if cleanup != () && cleanup.ok == true {
        retirement = "retired";
    } else {
        retirement = "retire_failed";
    }
}

let status = "blocked";
if gates_yes {
    status = "sealed";
}
let report = "";
report += "# woland-swarm run\n\n";
report += "AuthorityEffect: None.\n\n";
report += "Status: " + status + ".\n\n";
report += "## Gates\n\n";
report += "- Inventory 2622 rows, zero duplicates, zero unmapped, 86 build artifacts excluded, readonly tags held: " + word_bool(inventory_yes(a1)) + ".\n";
report += "- Survey notes b1, b2, b3, b4: " + word_bool(b1 != () && b1.ok == true) + ", " + word_bool(b2 != () && b2.ok == true) + ", " + word_bool(b3 != () && b3.ok == true) + ", " + word_bool(b4 != () && b4.ok == true) + ".\n";
report += "- Architecture register: " + word_bool(a2 != () && a2.ok == true) + ".\n";
report += "- Losing ideas kept: " + num_word(loss_count) + ".\n";
report += "- Lean and Python seats a3 through a8, primary tests, paper: " + word_bool(a3 != () && a3.ok == true) + " " + word_bool(a4 != () && a4.ok == true) + " " + word_bool(a5 != () && a5.ok == true) + " " + word_bool(a6 != () && a6.ok == true) + " " + word_bool(a7 != () && a7.ok == true) + " " + word_bool(a8 != () && a8.ok == true) + " " + word_bool(a9 != () && a9.ok == true) + " " + word_bool(b6 != () && b6.ok == true) + ".\n";
report += "- Lean red-team clean: " + word_bool(b8 != () && b8.ok == true) + ".\n";
report += "- Bypass tests written: " + word_bool(b9 != () && b9.ok == true) + ".\n";
report += "- Repair pass ran: " + word_bool(repaired) + ".\n";
report += "- Lean exit ok: " + lean_word + ". Pytest exit ok: " + pytest_word + ".\n";
report += "- Concordance: " + word_bool(b7 != () && b7.ok == true) + ".\n";
report += "- Seal: " + word_bool(seal_yes(b10)) + ". Source retirement: " + retirement + ".\n\n";
report += "## What this supports\n\n";
report += "The seats above reported the flags in this note. A yes means that seat returned the required structured fields. The inventory yes means the inventory seat reported 2622 rows and the readonly and build-artifact tags. The lean and pytest yes means the verifier seat reported exit success.\n\n";
report += "## What this does not support\n\n";
report += "It does not support that every manifest file was opened by a prosecutor. B1 through B4 cover the named defect lists and must list what they skipped. It does not support that a theorem holds unless the Lean red-team flag is yes and the verifier lean flag is yes. It does not support that source trees were removed unless retirement is retired. It does not commit or push.\n\n";
report += "## Narrowest claim\n\n";
report += "On this run, the workflow executed the woland-swarm seats against the current checkout and recorded their structured results in this note";
if status == "sealed" {
    report += ", and every retirement gate the script checks was yes";
}
report += ".\n\n";
report += "## Next test\n\n";
report += "Re-read experiments/woland_swarm/verification_receipt.json and re-run lake build in experiments/woland_swarm/lean4 and py -3.12 -m pytest -q experiments/woland_swarm/code/tests with a fresh basetemp.\n";
let report_path = write_scratch_file("woland-swarm-report.md", report);
log(status + " retirement " + retirement);
complete(#{
    path: report_path,
    report: report,
    status: status,
    retirement: retirement,
    inventory_yes: inventory_yes(a1),
    verify_yes: verify_yes(verify_out),
    seal_yes: seal_yes(b10),
});
