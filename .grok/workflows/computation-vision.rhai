let meta = #{
    name: "computation-vision",
    description: "Propose a U0-to-quantum computation vision, fail early in Lean, then one adversary round",
    when_to_use: "Draft one computation monograph and research program from atlas/archive/007_computation_and_information/000_from_u0_to_computation and lean4/Computation. Read-only. Does not edit the repo. /computation-vision",
    phases: [
        #{ title: "Propose", detail: "Eight readers, up to four proposals each" },
        #{ title: "Lean", detail: "One Lean declaration source review per proposal, fail closed" },
        #{ title: "Adversary", detail: "One round, four seats" },
        #{ title: "Draft", detail: "One monograph and research program" },
    ],
};

let proposal_schema = #{
    "type": "object",
    "required": ["notes", "proposals"],
    "properties": #{
        "notes": #{ "type": "string" },
        "proposals": #{
            "type": "array",
            "maxItems": 4,
            "items": #{
                "type": "object",
                "required": ["claim", "terms", "evidence", "kind"],
                "properties": #{
                    "claim": #{ "type": "string" },
                    "terms": #{ "type": "array", "maxItems": 6, "items": #{ "type": "string" } },
                    "evidence": #{ "type": "array", "maxItems": 8, "items": #{ "type": "string" } },
                    "kind": #{ "type": "string" },
                    "lean_hint": #{ "type": "string" },
                },
            },
        },
    },
};

let lean_schema = #{
    "type": "object",
    "required": ["survives", "reason", "citation", "quoted"],
    "properties": #{
        "survives": #{ "type": "boolean" },
        "reason": #{ "type": "string" },
        "citation": #{ "type": "string" },
        "quoted": #{ "type": "string" },
    },
};

let attack_schema = #{
    "type": "object",
    "required": ["attacks"],
    "properties": #{
        "attacks": #{
            "type": "array",
            "maxItems": 16,
            "items": #{
                "type": "object",
                "required": ["id", "fatal", "reason"],
                "properties": #{
                    "id": #{ "type": "string" },
                    "fatal": #{ "type": "boolean" },
                    "reason": #{ "type": "string" },
                },
            },
        },
    },
};

let draft_schema = #{
    "type": "object",
    "required": ["monograph", "program", "does_not_claim"],
    "properties": #{
        "monograph": #{ "type": "string" },
        "program": #{
            "type": "array",
            "maxItems": 24,
            "items": #{
                "type": "object",
                "required": ["order", "obligation", "depends_on"],
                "properties": #{
                    "order": #{ "type": "integer" },
                    "obligation": #{ "type": "string" },
                    "depends_on": #{ "type": "string" },
                },
            },
        },
        "does_not_claim": #{ "type": "array", "maxItems": 12, "items": #{ "type": "string" } },
    },
};

fn trimmed(v) {
    if type_of(v) != "string" {
        return "";
    }
    v.trim();
    v
}

fn output_map(r) {
    if r == () {
        return ();
    }
    if r.success != true {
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

fn starts_with(s, prefix) {
    if type_of(s) != "string" || type_of(prefix) != "string" {
        return false;
    }
    let n = prefix.len();
    if s.len() < n {
        return false;
    }
    s.sub_string(0, n) == prefix
}

fn allowed_path(p) {
    let path = trimmed(p);
    if path == "" || path.contains("\\") {
        return false;
    }
    for segment in path.split("/") {
        if segment == "" || segment == "." || segment == ".." {
            return false;
        }
    }
    starts_with(path, "atlas/archive/007_computation_and_information/000_from_u0_to_computation/")
        || starts_with(path, "fm/lean/Math/Computation/")
        || starts_with(path, "lean4/WitnessedDifference/")
        || starts_with(path, "lean4/Research/UnnamedStructure/")
        || starts_with(path, "lean4/ProjectionObstruction/")
        || starts_with(path, "lean4/AuthIncompleteness/")
        || starts_with(path, "lean4/PhaseKernels/")
        || starts_with(path, "lean4/TfqmFiniteHilbert/")
        || starts_with(path, "lean4/TfqmTensor/")
        || starts_with(path, "lean4/TfqmBornReadout/")
}

fn legal_kind(k) {
    k == "proved" || k == "obstructed" || k == "open" || k == "prose"
}

fn clean_strings(raw, cap) {
    let out = [];
    if type_of(raw) != "array" {
        return out;
    }
    for item in raw {
        if out.len() >= cap {
            log("dropped extra string field");
        } else {
            let s = trimmed(item);
            if s != "" {
                out.push(s);
            }
        }
    }
    out
}

fn clean_paths(raw) {
    let out = [];
    if type_of(raw) != "array" {
        return out;
    }
    for item in raw {
        if out.len() >= 8 {
            log("dropped extra evidence path");
        } else {
            let s = trimmed(item);
            if s != "" && allowed_path(s) {
                out.push(s);
            } else if s != "" {
                log("dropped out-of-scope path " + s);
            }
        }
    }
    out
}

fn house_rules() {
    let s = "";
    s += "Use read_file and grep. Do not answer from memory. ";
    s += "Do not edit the repository. Do not run lake, cargo, git, or python. ";
    s += "Say terms, not admission. A result has force only on terms between the parties. ";
    s += "Do not promote a claim. AuthorityEffect stays None. Do not add a deductive edge. ";
    s += "Keep a Lean theorem, a structural obstruction, an operational check, and a prose reading separate. ";
    s += "Quote repo-relative paths with forward slashes. ";
    s += "An empty answer is valid only after you have opened the named files. ";
    s
}

fn focus_line(focus) {
    if focus == "" {
        return "Cover the full arc from primitive U0 through quantum computation and the stated beyond. ";
    }
    "The caller asked to emphasize this focus, while the arc from U0 through quantum computation stays in view: " + focus + ". "
}

let focus = "";
if args != () && type_of(args) == "map" && args.focus != () {
    focus = trimmed(args.focus);
}

let stations = [
    #{
        id: "u0-mark",
        title: "U0 and the first mark",
        roots: "lean4/WitnessedDifference; lean4/Research/UnnamedStructure; atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/u0_to_a_bit.md; atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation.lean",
        ask: "Propose how a supplied U0 occurrence becomes a mark the parties can hand over. Stay inside the witnessed-difference and unnamed-structure sources.",
    },
    #{
        id: "bit-to-machine",
        title: "From a bit to a classical machine",
        roots: "atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/from_u0_to_computation_paper.md; atlas/archive/007_computation_and_information/000_from_u0_to_computation/docs/what_is_a_classical_computation.md; fm/lean/Math/Computation/KleeneArithmetic.lean; fm/lean/Math/Computation/KleeneDeciders.lean; fm/lean/Math/Computation/BooleFromDifference.lean; fm/lean/Math/Computation/BinaryCoding.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/claims/foundation.py; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/claims/kleene_interpreter.py",
        ask: "Propose the steps from a bit and a witnessed difference to a classical machine. Kleene, Boolean difference, and binary coding are the Lean anchors.",
    },
    #{
        id: "machines-cost",
        title: "Machines, rewriting, and cost",
        roots: "fm/lean/Math/Computation/StandardTapeClasses.lean; fm/lean/Math/Computation/StackMachineSimulation.lean; fm/lean/Math/Computation/Rewriting.lean; fm/lean/Math/Computation/WordRewriting.lean; fm/lean/Math/Computation/CheckSearchCost.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/claims/complexity.py; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/claims/reversal_costs.py",
        ask: "Propose how tapes, stacks, rewriting, and a named cost measure sit on the same terms. A lower bound must name its task, comparison class, and cost measure.",
    },
    #{
        id: "circuits-barriers",
        title: "Circuits, counting, and barriers",
        roots: "fm/lean/Math/Computation/CircuitCounting.lean; fm/lean/Math/Computation/ErasureCountingAndBarriers.lean; fm/lean/Math/Computation/SortingNetworkObstructions.lean; fm/lean/Math/Computation/CountDerivLowerBounds.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean/ComputationReview/CircuitLengths.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/claims/circuit_lengths.py; atlas/archive/007_computation_and_information/000_from_u0_to_computation/dag/derivations/circuit_lengths.md",
        ask: "Propose circuit, counting, erasure, and sorting claims that the existing Lean can carry. Record an obstruction when the sources already show one.",
    },
    #{
        id: "complexity-scope",
        title: "Complexity scope",
        roots: "atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/p_vs_np_and_eth_from_genesis.md; fm/lean/Math/Computation/PolyTimeClasses.lean; fm/lean/Math/Computation/SATGraphGadgets.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/IrreducibilityAndHierarchy.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/AlgebrizationQueryEvasion.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/claims/query_and_sat.py; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/claims/eth_statements.py",
        ask: "Propose only scoped complexity statements. P versus NP and ETH stay open unless a Lean theorem you open already settles that exact statement. Do not upgrade a prose hope into a theorem.",
    },
    #{
        id: "information-erasure",
        title: "Information and erasure",
        roots: "fm/lean/Math/Computation/SourceCoding.lean; fm/lean/Math/Computation/WitnessedDifferenceErasure.lean; fm/lean/Math/Computation/UnaryWitnessBudget.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/erasure_census.py",
        ask: "Propose how source coding, witness budget, and witnessed erasure keep a record the next step can still use.",
    },
    #{
        id: "quantum-bridge",
        title: "Quantum bridge",
        roots: "atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/from_first_mark_to_quantum_computing.md; atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/CyclotomicQFT.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/QuantumCircuitBridge.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/SignedTensorReframing.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/CombinatorAndReversibleBasis.lean; fm/lean/Math/Computation/FanoRetractionAndMatchgates.lean; fm/lean/Math/Computation/SignedTensorCrossing.lean; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/claims/quantum_package.py; atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/exact_qi_circuit_replay.py",
        ask: "Propose the bridge from classical computation to a finite quantum circuit, including the cyclotomic Fourier transform, reversible basis, matchgates, and signed tensors. Cite axiom lists you read. Do not call a choice-free file a physics derivation.",
    },
    #{
        id: "beyond-quantum",
        title: "Beyond the quantum bridge",
        roots: "atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/paper.md; atlas/archive/007_computation_and_information/000_from_u0_to_computation/README.md; atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/comp_merge_epic_plan.md; atlas/archive/007_computation_and_information/000_from_u0_to_computation/COMPUTATION_EVIDENCE_INDEX.md; atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/computation_proofs.md; fm/lean/Math/Computation/AuthorizationBoundary.lean; fm/lean/Math/Computation/AuthorizationMachines.lean; fm/lean/Math/Computation/FaultToleranceRecurrences.lean; fm/lean/Math/Computation/CertificateVerifier.lean; lean4/ProjectionObstruction; lean4/TfqmFiniteHilbert",
        ask: "Propose the next obligations after the quantum bridge: authorization, certificates, fault-tolerance recurrences, projection, and program meaning. State what this program does not claim about physics.",
    },
];

phase("Propose");
let propose_jobs = [];
for station in stations {
    let prompt = house_rules();
    prompt += focus_line(focus);
    prompt += "Read atlas/archive/007_computation_and_information/000_from_u0_to_computation/README.md, then the files for station ";
    prompt += station.id;
    prompt += " (";
    prompt += station.title;
    prompt += "). Roots: ";
    prompt += station.roots;
    prompt += ". ";
    prompt += station.ask;
    prompt += " Return at most four proposals. Each proposal needs a claim, the terms it holds on, evidence paths you opened, and kind one of proved, obstructed, open, prose. ";
    prompt += "kind=proved only when you can name a Lean declaration. kind=prose is a reading, not a theorem. ";
    prompt += "Python and Rust files are operational checks. They do not by themselves prove a Lean claim. ";
    prompt += "Put a one-paragraph reading note in notes, including files you opened and files you could not open.";
    propose_jobs.push(#{
        prompt: prompt,
        label: "propose:" + station.id,
        capability_mode: "read-only",
        output_schema: proposal_schema,
    });
}
let propose_results = parallel(propose_jobs);

let proposals = [];
let station_i = 0;
for r in propose_results {
    let station = stations[station_i];
    station_i += 1;
    let out = output_map(r);
    if out == () {
        log("propose failed: " + station.id);
    } else {
        let rows = out.proposals;
        if type_of(rows) != "array" {
            log("propose returned no array: " + station.id);
        } else {
            let kept = 0;
            for row in rows {
                if kept >= 4 {
                    log("dropped extra proposal from " + station.id);
                } else if type_of(row) != "map" {
                    log("dropped non-map proposal from " + station.id);
                } else {
                    let claim = trimmed(row.claim);
                    let kind = trimmed(row.kind);
                    let terms = clean_strings(row.terms, 6);
                    let evidence = clean_paths(row.evidence);
                    let hint = trimmed(row.lean_hint);
                    if hint != "" && allowed_path(hint) == false {
                        log("dropped out-of-scope lean hint " + hint);
                        hint = "";
                    }
                    if claim == "" || legal_kind(kind) == false || terms.len() == 0 || evidence.len() == 0 {
                        log("dropped incomplete proposal from " + station.id);
                    } else {
                        let item = #{
                            id: "p" + proposals.len().to_string(),
                            station: station.id,
                            claim: claim,
                            terms: terms,
                            evidence: evidence,
                            kind: kind,
                            lean_hint: hint,
                        };
                        proposals.push(item);
                        kept += 1;
                    }
                }
            }
        }
    }
}
log(proposals.len().to_string() + " in-scope proposals from " + stations.len().to_string() + " stations");
if proposals.len() == 0 {
    let empty_note = "No in-scope proposals survived the station filter. The monograph was not written.";
    let empty_path = write_scratch_file("computation-vision.md", empty_note);
    complete(#{
        path: empty_path,
        report: empty_note,
        accepted: 0,
        dropped: 0,
        status: "NO_PROPOSALS",
    });
}

phase("Lean");
let lean_jobs = [];
for p in proposals {
    let prompt = house_rules();
    prompt += "Fail early. Open the evidence paths and lean_hint with read_file before you judge. ";
    prompt += "This proposal is ";
    prompt += json_encode(p);
    prompt += ". Set survives=false when kind is proved and you cannot quote the declaration, when the claim contradicts a theorem you quote, when the file is missing, or when the claim needs a new axiom or a sorry. ";
    prompt += "Set survives=true for kind open, obstructed, or prose only when citation and quoted show the Lean boundary that keeps the claim in that kind. ";
    prompt += "citation is a repo-relative path plus a declaration name. quoted is a short excerpt you actually read. ";
    prompt += "Do not repair the proposal. Do not start a proof build.";
    lean_jobs.push(#{
        prompt: prompt,
        label: "lean:" + p.id,
        capability_mode: "read-only",
        output_schema: lean_schema,
    });
}
let lean_results = parallel(lean_jobs);

let survivors = [];
let dropped = [];
let li = 0;
for p in proposals {
    let verdict = output_map(lean_results[li]);
    li += 1;
    if verdict == () {
        log("lean gate failed closed: " + p.id);
        dropped.push(#{ id: p.id, station: p.station, stage: "lean", reason: "no usable Lean verdict" });
    } else {
        let reason = trimmed(verdict.reason);
        let citation = trimmed(verdict.citation);
        let quoted = trimmed(verdict.quoted);
        let cite_ok = citation != "" && allowed_path(citation) && quoted != "" && reason != "";
        if verdict.survives == true && cite_ok {
            let kept_p = #{
                id: p.id,
                station: p.station,
                claim: p.claim,
                terms: p.terms,
                evidence: p.evidence,
                kind: p.kind,
                lean_hint: p.lean_hint,
                citation: citation,
                quoted: quoted,
                lean_reason: reason,
            };
            survivors.push(kept_p);
        } else {
            if reason == "" {
                reason = "Lean gate failed closed";
            }
            log("lean dropped " + p.id);
            dropped.push(#{ id: p.id, station: p.station, stage: "lean", reason: reason });
        }
    }
}
log(survivors.len().to_string() + " proposals passed Lean source review; " + dropped.len().to_string() + " dropped");

phase("Adversary");
let seat0 = [];
let seat1 = [];
let seat2 = [];
let seat3 = [];
for s in survivors {
    if s.station == "u0-mark" || s.station == "bit-to-machine" {
        seat0.push(s);
    } else if s.station == "machines-cost" || s.station == "circuits-barriers" {
        seat1.push(s);
    } else if s.station == "complexity-scope" || s.station == "information-erasure" {
        seat2.push(s);
    } else {
        seat3.push(s);
    }
}
let seat_names = ["foundations", "machines", "complexity", "quantum"];
let seat_rows = [seat0, seat1, seat2, seat3];

let attack_jobs = [];
let attack_seats = [];
let seat_i = 0;
for rows in seat_rows {
    if rows.len() > 0 {
        let prompt = house_rules();
        prompt += "One adversary round only. Do not ask for another round. ";
        prompt += "Try to kill the proposals in this seat. Set fatal=true only when you opened a file and can contradict the claim, its kind, or its Lean citation. ";
        prompt += "An honestly open proposal stays fatal=false. A proposal that smuggles a settled P-versus-NP result, a physical law, or a promoted theorem is fatal. ";
        prompt += "Seat ";
        prompt += seat_names[seat_i];
        prompt += ". Proposals: ";
        prompt += json_encode(rows);
        attack_jobs.push(#{
            prompt: prompt,
            label: "adversary:" + seat_names[seat_i],
            capability_mode: "read-only",
            output_schema: attack_schema,
        });
        attack_seats.push(seat_i);
    }
    seat_i += 1;
}

let accepted = [];
if attack_jobs.len() == 0 {
    log("no Lean survivors; adversary round skipped");
} else {
    let attack_results = parallel(attack_jobs);
    let fatal_ids = [];
    let unchecked = [];
    let ai = 0;
    for seat in attack_seats {
        let verdict = output_map(attack_results[ai]);
        ai += 1;
        if verdict == () || type_of(verdict.attacks) != "array" {
            log("adversary seat failed closed: " + seat_names[seat]);
            unchecked.push(seat);
        } else {
            for hit in verdict.attacks {
                if type_of(hit) == "map" && hit.fatal == true {
                    let why = trimmed(hit.reason);
                    let hid = trimmed(hit.id);
                    if hid != "" && why != "" {
                        fatal_ids.push(#{ id: hid, reason: why });
                    }
                }
            }
        }
    }
    for s in survivors {
        let seat = 3;
        if s.station == "u0-mark" || s.station == "bit-to-machine" {
            seat = 0;
        } else if s.station == "machines-cost" || s.station == "circuits-barriers" {
            seat = 1;
        } else if s.station == "complexity-scope" || s.station == "information-erasure" {
            seat = 2;
        }
        let unchecked_seat = false;
        for u in unchecked {
            if u == seat {
                unchecked_seat = true;
            }
        }
        if unchecked_seat {
            log("adversary unchecked: " + s.id);
            dropped.push(#{ id: s.id, station: s.station, stage: "adversary", reason: "adversary seat returned nothing" });
        } else {
            let fatal_reason = "";
            for hit in fatal_ids {
                if hit.id == s.id {
                    fatal_reason = hit.reason;
                }
            }
            if fatal_reason != "" {
                log("adversary dropped " + s.id);
                dropped.push(#{ id: s.id, station: s.station, stage: "adversary", reason: fatal_reason });
            } else {
                accepted.push(s);
            }
        }
    }
}
log(accepted.len().to_string() + " proposals remain after one adversary round");

phase("Draft");
let ledger = #{
    accepted: accepted,
    dropped: dropped,
    proposal_count: proposals.len(),
    accepted_count: accepted.len(),
};
let ledger_json = json_encode(ledger);
let ledger_path = write_scratch_file("computation-ledger.json", ledger_json);

let draft_prompt = house_rules();
draft_prompt += focus_line(focus);
draft_prompt += "Write one monograph draft and one research program. ";
draft_prompt += "The vision runs from primitive U0 through classical computation and quantum computation to the obligations beyond that bridge. ";
draft_prompt += "Integrate atlas/archive/007_computation_and_information/000_from_u0_to_computation, lean4/Computation, and atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers. Do not invent a second program. ";
draft_prompt += "Every positive sentence must come from an accepted proposal. Put dropped proposals only in a rejected appendix. ";
draft_prompt += "Separate proved, obstructed, open, and prose. Python checks stay operational. ";
draft_prompt += "The research program is an ordered list of obligations a later harsh review can test. ";
draft_prompt += "does_not_claim lists limits, including any complexity or physics statement this draft does not settle. ";
draft_prompt += "Ledger, written before you were called: ";
draft_prompt += ledger_json;

let draft = agent(draft_prompt, #{
    label: "draft:monograph",
    capability_mode: "read-only",
    output_schema: draft_schema,
});

let monograph = "";
let draft_out = output_map(draft);
if draft_out == () || trimmed(draft_out.monograph) == "" {
    log("draft agent failed; writing the ledger as the monograph");
    monograph = "# Computation vision draft\n\nThe draft agent returned nothing usable. Accepted and dropped proposals are in the ledger.\n\n";
    monograph += ledger_json;
} else {
    monograph = trimmed(draft_out.monograph);
    monograph += "\n\n## Research program\n\n";
    if type_of(draft_out.program) == "array" {
        for step in draft_out.program {
            if type_of(step) == "map" {
                monograph += "- ";
                if step.order != () {
                    monograph += step.order.to_string();
                    monograph += ". ";
                }
                monograph += trimmed(step.obligation);
                monograph += " Depends on: ";
                monograph += trimmed(step.depends_on);
                monograph += "\n";
            }
        }
    }
    monograph += "\n## Does not claim\n\n";
    if type_of(draft_out.does_not_claim) == "array" {
        for line in draft_out.does_not_claim {
            let bit = trimmed(line);
            if bit != "" {
                monograph += "- ";
                monograph += bit;
                monograph += "\n";
            }
        }
    }
}
monograph += "\n## Ledger\n\n";
monograph += ledger_path;
monograph += "\n";

let vision_path = write_scratch_file("computation-vision.md", monograph);
complete(#{
    path: vision_path,
    ledger: ledger_path,
    report: monograph,
    accepted: accepted.len(),
    dropped: dropped.len(),
    proposals: proposals.len(),
    status: "DRAFT_FOR_REVIEW",
});
