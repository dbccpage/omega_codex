let meta = #{
    name: "wdp-genesis-rust-swarm",
    description: "Read-only nine-agent review of WDP and early Genesis Rust against atlas/papers/000*",
    when_to_use: "Reuse when auditing code/rust/wdp, wire_primitives, ooutwire_primitives, or omega_codex_kernels for tests, duplication, efficiency, and fidelity to atlas/papers/000*. Team lead briefs and closes; team manager ranks; two developers, two testers, and two critics work in parallel. Does not edit the repo. /wdp-genesis-rust-swarm",
    phases: [
        #{ title: "Brief", detail: "Team lead writes the concept checklist for both teams" },
        #{ title: "Teams", detail: "Two developers, two testers, two critics" },
        #{ title: "Manage", detail: "Team manager merges, ranks, and marks coverage" },
        #{ title: "Close", detail: "Team lead writes the ranked report" },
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

fn ends_with(s, suffix) {
    if type_of(s) != "string" || type_of(suffix) != "string" {
        return false;
    }
    let n = suffix.len();
    if s.len() < n {
        return false;
    }
    s.sub_string(s.len() - n, n) == suffix
}

fn slashes(raw) {
    let s = trimmed(raw);
    if s == "" || s.contains("\\") == false {
        return s;
    }
    let parts = s.split("\\");
    let out = "";
    let first = true;
    for part in parts {
        if first {
            first = false;
        } else {
            out += "/";
        }
        out += part;
    }
    out
}

fn repo_path(raw) {
    let path = slashes(raw);
    if starts_with(path, "./") {
        path = path.sub_string(2, path.len() - 2);
    }
    if path == "" || path.contains(":") || path.contains(" ") {
        return "";
    }
    if starts_with(path, "/") {
        return "";
    }
    for segment in path.split("/") {
        if segment == "" || segment == "." || segment == ".." {
            return "";
        }
    }
    path
}

fn clean_root(raw) {
    let path = repo_path(raw);
    if path == "" {
        return "";
    }
    if ends_with(path, "/") && path.len() > 1 {
        path = path.sub_string(0, path.len() - 1);
    }
    if starts_with(path, "code/rust/") == false {
        return "";
    }
    path
}

fn clean_paper_root(raw) {
    let path = repo_path(raw);
    if path == "atlas/papers" || starts_with(path, "atlas/papers/") {
        return path;
    }
    ""
}

fn clean_prefix(raw) {
    let s = trimmed(raw);
    if s == "" || s.len() > 16 {
        return "";
    }
    if s.contains("/") || s.contains("\\") || s.contains(".") || s.contains(" ") {
        return "";
    }
    s
}

fn in_roots(raw, roots) {
    let path = repo_path(raw);
    if path == "" {
        return false;
    }
    for root in roots {
        if path == root {
            return true;
        }
        let pref = root + "/";
        if starts_with(path, pref) {
            return true;
        }
    }
    false
}

fn legal_kind(k) {
    k == "test" || k == "dedup" || k == "efficiency" || k == "fidelity" || k == "correctness"
}

fn kind_rank(k) {
    if k == "correctness" || k == "fidelity" {
        return 1;
    }
    if k == "test" {
        return 2;
    }
    if k == "dedup" {
        return 3;
    }
    if k == "efficiency" {
        return 4;
    }
    5
}

fn priority_of(v, kind) {
    if type_of(v) == "i64" || type_of(v) == "i32" {
        if v < 1 {
            return 1;
        }
        if v > 5 {
            return 5;
        }
        return v;
    }
    kind_rank(kind)
}

fn paper_ref_of(raw, paper_root, paper_prefix) {
    let path = repo_path(raw);
    if path == "" {
        return "";
    }
    let base = paper_root + "/" + paper_prefix;
    if path == paper_root || starts_with(path, base) {
        return path;
    }
    ""
}

fn blank_map() {
    #{}
}

fn rules_block() {
    let s = "";
    s += "Use read_file, grep, and list_dir. Read a file before you cite it. ";
    s += "Do not edit the repo, do not write patches, and do not run a command that writes under target/. ";
    s += "Paths in the result use forward slashes and are relative to the repo root. ";
    s += "A finding path must sit under one listed root. Put paper citations in paper_ref only. ";
    s += "Do not propose edits under atlas/, dag/, or lean4/. ";
    s += "Do not propose new crate dependencies for engine_wire_primitives or omega_ooutwire_primitives. ";
    s += "Do not propose floats, unordered parallelism, or a change that reorders a witness. ";
    s += "Say terms when you discuss the Genesis paper's holds_on / supplies_terms boundary. Cite Rust identifiers as they are spelled in the file. ";
    s += "An empty findings list is valid only after inspected names files you opened. ";
    s += "Cap yourself at 6 findings. Prefer a missed file over a guessed one.";
    s
}

fn row_from(seat_label, f, roots, paper_root, paper_prefix) {
    if type_of(f) != "map" {
        return ();
    }
    let kind = trimmed(f.kind);
    let issue = trimmed(f.issue);
    let evidence = trimmed(f.evidence);
    let proposal = trimmed(f.proposal);
    if legal_kind(kind) == false || issue == "" || evidence == "" || proposal == "" {
        return ();
    }
    if in_roots(f.path, roots) == false {
        return ();
    }
    #{
        seat: seat_label,
        kind: kind,
        path: repo_path(f.path),
        symbol: trimmed(f.symbol),
        issue: issue,
        evidence: evidence,
        proposal: proposal,
        paper_ref: paper_ref_of(f.paper_ref, paper_root, paper_prefix),
    }
}

fn take_rows(seat_label, out, roots, paper_root, paper_prefix, cap) {
    let kept = [];
    let dropped = 0;
    let inspected = [];
    let note = "";
    if out == () {
        return #{ kept: kept, dropped: dropped, inspected: inspected, note: note };
    }
    note = trimmed(out.boundary_note);
    if type_of(out.inspected) == "array" {
        for p in out.inspected {
            if inspected.len() >= 24 {
                dropped += 1;
            } else if in_roots(p, roots) {
                inspected.push(repo_path(p));
            } else {
                dropped += 1;
            }
        }
    }
    if type_of(out.findings) == "array" {
        for f in out.findings {
            if kept.len() >= cap {
                dropped += 1;
            } else {
                let row = row_from(seat_label, f, roots, paper_root, paper_prefix);
                if row == () {
                    dropped += 1;
                } else {
                    kept.push(row);
                }
            }
        }
    }
    #{ kept: kept, dropped: dropped, inspected: inspected, note: note }
}

fn root_seen(root, seats) {
    let needle = root + "/";
    for seat in seats {
        if type_of(seat.inspected) == "array" {
            for p in seat.inspected {
                if p == root || starts_with(p, needle) {
                    return true;
                }
            }
        }
        if type_of(seat.findings) == "array" {
            for f in seat.findings {
                if type_of(f) == "map" && (f.path == root || starts_with(f.path, needle)) {
                    return true;
                }
            }
        }
    }
    false
}

fn script_slate(findings) {
    let slate = [];
    for f in findings {
        if slate.len() >= 12 {
            break;
        }
        slate.push(#{
            kind: f.kind,
            path: f.path,
            symbol: f.symbol,
            issue: f.issue,
            evidence: f.evidence,
            proposal: f.proposal,
            paper_ref: f.paper_ref,
            seats: f.seat,
            conflict: "",
            priority: kind_rank(f.kind),
        });
    }
    slate
}

fn filter_manager_slate(raw, roots, paper_root, paper_prefix) {
    let slate = [];
    let dropped = 0;
    if type_of(raw) != "array" {
        return #{ slate: slate, dropped: dropped, usable: false };
    }
    for item in raw {
        if slate.len() >= 12 {
            dropped += 1;
        } else {
            let row = row_from("manager", item, roots, paper_root, paper_prefix);
            if row == () {
                dropped += 1;
            } else {
                let seats = trimmed(item.seats);
                if seats == "" {
                    seats = "manager";
                }
                let conflict = trimmed(item.conflict);
                slate.push(#{
                    kind: row.kind,
                    path: row.path,
                    symbol: row.symbol,
                    issue: row.issue,
                    evidence: row.evidence,
                    proposal: row.proposal,
                    paper_ref: row.paper_ref,
                    seats: seats,
                    conflict: conflict,
                    priority: priority_of(item.priority, row.kind),
                });
            }
        }
    }
    #{ slate: slate, dropped: dropped, usable: true }
}

fn number_slate(slate) {
    let ranked = [];
    let i = 1;
    for row in slate {
        ranked.push(#{
            id: "S" + i.to_string(),
            kind: row.kind,
            path: row.path,
            symbol: row.symbol,
            issue: row.issue,
            evidence: row.evidence,
            proposal: row.proposal,
            paper_ref: row.paper_ref,
            seats: row.seats,
            conflict: row.conflict,
            priority: row.priority,
        });
        i += 1;
    }
    ranked
}

fn coverage_lines(coverage) {
    let s = "";
    for row in coverage {
        s += "- ";
        s += row.path;
        s += ": ";
        s += row.status;
        s += "\n";
    }
    s
}

fn slate_lines(slate) {
    if slate.len() == 0 {
        return "No in-scope finding survived the filter.\n";
    }
    let s = "";
    for row in slate {
        s += "### ";
        s += row.id;
        s += " (priority ";
        s += row.priority.to_string();
        s += ", ";
        s += row.kind;
        s += ")\n\n";
        s += "- Path: `";
        s += row.path;
        s += "`\n";
        if row.symbol != "" {
            s += "- Symbol: `";
            s += row.symbol;
            s += "`\n";
        }
        s += "- Issue: ";
        s += row.issue;
        s += "\n- Evidence: ";
        s += row.evidence;
        s += "\n- Proposal: ";
        s += row.proposal;
        s += "\n";
        if row.paper_ref != "" {
            s += "- Paper: `";
            s += row.paper_ref;
            s += "`\n";
        }
        if row.conflict != "" {
            s += "- Conflict: ";
            s += row.conflict;
            s += "\n";
        }
        s += "- Seats: ";
        s += row.seats;
        s += "\n\n";
    }
    s
}

fn fallback_report(roots, paper_root, paper_prefix, coverage, slate, dropped) {
    let s = "";
    s += "# WDP and early Genesis Rust swarm\n\n";
    s += "Read-only review. Papers under `";
    s += paper_root;
    s += "` with name prefix `";
    s += paper_prefix;
    s += "`.\n\n";
    s += "## Roots\n\n";
    for root in roots {
        s += "- `";
        s += root;
        s += "`\n";
    }
    s += "\n## Coverage\n\n";
    s += coverage_lines(coverage);
    s += "\n## Ranked actions\n\n";
    s += slate_lines(slate);
    s += "\nFiltered out ";
    s += dropped.to_string();
    s += " out-of-scope or incomplete rows.\n\n";
    s += "## Do not touch\n\n";
    s += "- `atlas/papers` and `atlas/archive` stay read-only for this workflow.\n";
    s += "- Do not add dependencies to the zero-dependency primitive crates.\n";
    s += "- Do not treat an OPEN paper obligation as a proved Rust claim.\n\n";
    s += "## Commands\n\n";
    s += "From `code/rust`, after a human confirms the packages exist:\n\n";
    s += "`cargo test --offline -p engine_wdp -p engine_wire_primitives -p omega_ooutwire_primitives`\n";
    s
}

let findings_schema = #{
    "type": "object",
    "required": ["findings", "inspected"],
    "properties": #{
        "boundary_note": #{ "type": "string" },
        "inspected": #{
            "type": "array",
            "maxItems": 24,
            "items": #{ "type": "string" },
        },
        "findings": #{
            "type": "array",
            "maxItems": 6,
            "items": #{
                "type": "object",
                "required": ["kind", "path", "issue", "evidence", "proposal"],
                "properties": #{
                    "kind": #{ "type": "string" },
                    "path": #{ "type": "string" },
                    "symbol": #{ "type": "string" },
                    "issue": #{ "type": "string" },
                    "evidence": #{ "type": "string" },
                    "proposal": #{ "type": "string" },
                    "paper_ref": #{ "type": "string" },
                },
            },
        },
    },
};

let brief_schema = #{
    "type": "object",
    "required": ["concepts", "roots"],
    "properties": #{
        "assignment": #{ "type": "string" },
        "do_not_touch": #{
            "type": "array",
            "maxItems": 8,
            "items": #{ "type": "string" },
        },
        "roots": #{
            "type": "array",
            "maxItems": 8,
            "items": #{
                "type": "object",
                "required": ["path", "present"],
                "properties": #{
                    "path": #{ "type": "string" },
                    "present": #{ "type": "boolean" },
                    "note": #{ "type": "string" },
                },
            },
        },
        "concepts": #{
            "type": "array",
            "maxItems": 16,
            "items": #{
                "type": "object",
                "required": ["name", "paper_path"],
                "properties": #{
                    "name": #{ "type": "string" },
                    "paper_path": #{ "type": "string" },
                    "holds_on": #{ "type": "string" },
                    "rust_hint": #{ "type": "string" },
                },
            },
        },
    },
};

let manager_schema = #{
    "type": "object",
    "required": ["slate"],
    "properties": #{
        "dropped_reason": #{ "type": "string" },
        "slate": #{
            "type": "array",
            "maxItems": 12,
            "items": #{
                "type": "object",
                "required": ["kind", "path", "issue", "evidence", "proposal"],
                "properties": #{
                    "kind": #{ "type": "string" },
                    "path": #{ "type": "string" },
                    "symbol": #{ "type": "string" },
                    "issue": #{ "type": "string" },
                    "evidence": #{ "type": "string" },
                    "proposal": #{ "type": "string" },
                    "paper_ref": #{ "type": "string" },
                    "seats": #{ "type": "string" },
                    "conflict": #{ "type": "string" },
                    "priority": #{ "type": "integer" },
                },
            },
        },
    },
};

let close_schema = #{
    "type": "object",
    "required": ["summary"],
    "properties": #{
        "summary": #{ "type": "string" },
        "report_md": #{ "type": "string" },
    },
};

let roots = [
    "code/rust/core/omega_codex_kernels",
    "code/rust/wdp",
    "code/rust/core/ooutwire_primitives",
    "code/rust/core/wire_primitives",
];
let paper_root = "atlas/papers";
let paper_prefix = "000";
let dropped_args = 0;

if args != () {
    if args.paper_root != () {
        let cleaned_papers = clean_paper_root(args.paper_root);
        if cleaned_papers == "" {
            dropped_args += 1;
        } else {
            paper_root = cleaned_papers;
        }
    }
    if args.paper_prefix != () {
        let cleaned_prefix = clean_prefix(args.paper_prefix);
        if cleaned_prefix == "" {
            dropped_args += 1;
        } else {
            paper_prefix = cleaned_prefix;
        }
    }
    if type_of(args.roots) == "array" && args.roots.len() > 0 {
        let chosen = [];
        for raw in args.roots {
            if chosen.len() >= 8 {
                dropped_args += 1;
            } else {
                let cleaned = clean_root(raw);
                if cleaned == "" {
                    dropped_args += 1;
                } else {
                    chosen.push(cleaned);
                }
            }
        }
        if chosen.len() > 0 {
            roots = chosen;
        } else {
            dropped_args += 1;
        }
    }
}

if roots.len() == 0 {
    pause("verification", "Pass args.roots as repo-relative paths under code/rust/.");
}

log("roots " + json_encode(roots));
log("papers " + paper_root + " prefix " + paper_prefix);
if dropped_args > 0 {
    log("ignored " + dropped_args.to_string() + " args that left code/rust or atlas/papers");
}

phase("Brief");
let brief_prompt = "";
brief_prompt += "You are the team lead for two teams: developers and testers. ";
brief_prompt += "A team manager will rank their work later. Two critics will try to refute it. ";
brief_prompt += "You assign the concept checklist. You do not review every Rust file yourself.\n\n";
brief_prompt += rules_block();
brief_prompt += "\n\nList each root with list_dir. Set present=false when the directory is missing. ";
brief_prompt += "code/rust/core/omega_codex_kernels may already be gone; record that and do not invent files there.\n\n";
brief_prompt += "Read the paper directories under the paper root whose names start with the prefix. ";
brief_prompt += "For prefix 000, read atlas/papers/000_genesis/paper.md (architecture map, active core chapters 1-3, deferred chapters 4-8, chapter 8 WDP handoff) ";
brief_prompt += "and atlas/papers/000_anomalon_cosmos/README.md. Open ANA-001 only when you need a named claim.\n\n";
brief_prompt += "concepts holds at most 12 rows the teams must cover. ";
brief_prompt += "Keep S(n) distinct from MSS-N. Keep active core distinct from deferred scope. ";
brief_prompt += "Keep an OPEN obligation out of the proved set. ";
brief_prompt += "rust_hint names a crate or module to open, not a conclusion.\n\n";
brief_prompt += "Roots:\n";
brief_prompt += json_encode(roots);
brief_prompt += "\nPaper root:\n";
brief_prompt += json_encode(paper_root);
brief_prompt += "\nPrefix:\n";
brief_prompt += json_encode(paper_prefix);

let brief_result = agent(brief_prompt, #{
    label: "lead:brief",
    capability_mode: "read-only",
    output_schema: brief_schema,
});
let brief = output_map(brief_result);
let brief_json = "{}";
if brief != () {
    brief_json = json_encode(brief);
} else {
    log("team lead brief missing; teams read the papers themselves");
}

phase("Teams");
let seats = [
    #{
        label: "dev:dedup",
        who: "a developer on the deduplication seat",
        task: "Find two implementations of one paper concept across the roots. Start with Cargo.toml and lib.rs in code/rust/core/wire_primitives (package engine_wire_primitives) and code/rust/core/ooutwire_primitives (package omega_ooutwire_primitives), then genesis_* modules in code/rust/wdp. A split the papers keep apart is not a duplicate. Propose one owner and what the other crate should call. kind=dedup.",
    },
    #{
        label: "dev:efficiency",
        who: "a developer on the efficiency seat",
        task: "Find repeated full scans, cloned structures on a witness path, and quadratic checks over a finite census the papers already bound. Stay with integers and exact rationals. Name the function and the loop bound you can see. kind=efficiency.",
    },
    #{
        label: "test:gaps",
        who: "a tester on the coverage seat",
        task: "For each concept in the brief, find whether a test under the roots asserts it. These crates set autotests and often doctest off, so read Cargo.toml test tables and tests/ directories. Name the missing assertion and the file that should hold it. Do not propose a test that freezes an OPEN obligation as proved. kind=test.",
    },
    #{
        label: "test:strength",
        who: "a tester on the assertion-strength seat",
        task: "Read existing tests under the roots. Flag an assertion that only checks a constructor, compares a value to itself, or skips the boundary the paper states. Point at the test function and the stronger assertion. Keep the proposal in the crate that already owns the test. kind=test.",
    },
    #{
        label: "critic:fidelity",
        who: "a critic on the paper-fidelity seat",
        task: "Refute a reading that treats deferred Genesis chapters 4-8 as the active core, that collapses S(n) into MSS-N, or that treats an OPEN register row as proved. Compare the paper sentence you read with the Rust symbol you opened. kind=fidelity. Quote a short paper phrase in evidence and put the paper path in paper_ref.",
    },
    #{
        label: "critic:correctness",
        who: "a critic on the correctness seat",
        task: "Look for behavior bugs and for constants or control flow that disagree between the twin primitive crates. Try to refute the claim that engine_wire_primitives and omega_ooutwire_primitives are interchangeable. kind=correctness. Evidence names both files when you claim a mismatch.",
    },
];

let jobs = [];
for seat in seats {
    let prompt = "";
    prompt += "You are ";
    prompt += seat.who;
    prompt += ".\n\n";
    prompt += rules_block();
    prompt += "\n\n";
    prompt += seat.task;
    prompt += "\n\nThe team lead's brief is binding for which concepts to cover. If concepts is empty, read the paper directories yourself.\n\nRoots:\n";
    prompt += json_encode(roots);
    prompt += "\nPaper root:\n";
    prompt += json_encode(paper_root);
    prompt += "\nPrefix:\n";
    prompt += json_encode(paper_prefix);
    prompt += "\nBrief:\n";
    prompt += brief_json;
    jobs.push(#{
        prompt: prompt,
        label: seat.label,
        capability_mode: "read-only",
        output_schema: findings_schema,
    });
}
let team_results = parallel(jobs);

let seat_reports = [];
let all_findings = [];
let dropped = 0;
let si = 0;
for seat in seats {
    let raw = ();
    if si < team_results.len() {
        raw = team_results[si];
    }
    let packed = take_rows(seat.label, output_map(raw), roots, paper_root, paper_prefix, 6);
    dropped += packed.dropped;
    log(seat.label + " kept " + packed.kept.len().to_string() + " dropped " + packed.dropped.to_string());
    for row in packed.kept {
        all_findings.push(row);
    }
    seat_reports.push(#{
        label: seat.label,
        ok: output_map(raw) != (),
        inspected: packed.inspected,
        note: packed.note,
        findings: packed.kept,
    });
    si += 1;
}

let coverage = [];
for root in roots {
    let status = "unseen";
    if root_seen(root, seat_reports) {
        status = "seen";
    }
    coverage.push(#{ path: root, status: status });
    if status == "unseen" {
        log("coverage gap " + root);
    }
}

phase("Manage");
let manage_payload = #{
    roots: roots,
    paper_root: paper_root,
    paper_prefix: paper_prefix,
    coverage: coverage,
    seats: seat_reports,
    findings: all_findings,
};
let manage_prompt = "";
manage_prompt += "You are the team manager for the developer team and the tester team. ";
manage_prompt += "The team lead briefed both teams. Two critics reported beside them. ";
manage_prompt += "Rank one slate of at most 12 rows from the filtered findings JSON only. ";
manage_prompt += "Do not add a path that is not already in that JSON. ";
manage_prompt += "Drop a row that has no evidence. ";
manage_prompt += "When two seats disagree, keep one row and write the disagreement in conflict. ";
manage_prompt += "seats is a short string naming who reported the row. ";
manage_prompt += "priority is an integer from 1 to 5: 1 correctness or paper mismatch, 2 missing test of an active-core concept, 3 duplication, 4 weak assertion, 5 efficiency. ";
manage_prompt += "If a root is unseen, say so in dropped_reason and do not invent a finding for it.\n\n";
manage_prompt += json_encode(manage_payload);

let manage_result = agent(manage_prompt, #{
    label: "mgr:slate",
    capability_mode: "read-only",
    output_schema: manager_schema,
});
let managed = output_map(manage_result);
let manager_ok = false;
let slate = [];
if managed != () && type_of(managed.slate) == "array" {
    let filtered = filter_manager_slate(managed.slate, roots, paper_root, paper_prefix);
    manager_ok = filtered.usable;
    slate = filtered.slate;
    dropped += filtered.dropped;
    log("manager kept " + slate.len().to_string());
}
if manager_ok == false {
    slate = script_slate(all_findings);
    log("manager slate unusable; script ranked " + slate.len().to_string() + " filtered findings");
}
slate = number_slate(slate);
if all_findings.len() > 12 {
    log("slate cap 12; extra filtered findings stay in the ledger only");
}

phase("Close");
let close_payload = #{
    roots: roots,
    paper_root: paper_root,
    paper_prefix: paper_prefix,
    brief: if brief == () { blank_map() } else { brief },
    coverage: coverage,
    slate: slate,
    dropped: dropped,
    manager_ok: manager_ok,
};
let close_prompt = "";
close_prompt += "You are the team lead closing the review for both teams. ";
close_prompt += "Write report_md in markdown with these sections: Scope, Concept checklist, Ranked actions, Conflicts, Coverage, Do not touch, Commands. ";
close_prompt += "Use only the slate, coverage, and brief in the JSON. Do not add a finding that is not in the slate. ";
close_prompt += "If a root was unseen or the brief says a root is absent, say that the directory was not reviewed. ";
close_prompt += "Commands a human can run from code/rust, only for packages whose Cargo.toml you can infer from the roots that were seen: ";
close_prompt += "engine_wdp, engine_wire_primitives, omega_ooutwire_primitives. ";
close_prompt += "Use cargo test --offline. Do not name omega_codex_kernels unless that root was present. ";
close_prompt += "summary is one sentence a manager can read without the slate.\n\n";
close_prompt += json_encode(close_payload);

let close_result = agent(close_prompt, #{
    label: "lead:close",
    capability_mode: "read-only",
    output_schema: close_schema,
});
let closed = output_map(close_result);
let summary = slate.len().to_string() + " ranked actions";
let report = fallback_report(roots, paper_root, paper_prefix, coverage, slate, dropped);
if closed != () {
    if trimmed(closed.summary) != "" {
        summary = trimmed(closed.summary);
    }
    if trimmed(closed.report_md) != "" {
        report = trimmed(closed.report_md);
    }
}

let report_path = write_scratch_file("wdp-genesis-rust-swarm.md", report);
let ledger_path = write_scratch_file("wdp-genesis-rust-swarm.json", json_encode(#{
    summary: summary,
    roots: roots,
    paper_root: paper_root,
    paper_prefix: paper_prefix,
    coverage: coverage,
    dropped: dropped,
    manager_ok: manager_ok,
    slate: slate,
    findings: all_findings,
}));
log(summary);
complete(#{
    summary: summary,
    path: report_path,
    ledger: ledger_path,
    report: report,
    agents: 9,
    slate: slate,
});
