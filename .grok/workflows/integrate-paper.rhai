let meta = #{
    name: "integrate-paper",
    description: "Place one paper into a collection, or recommend one or more new papers",
    when_to_use: "Read-only. Compare args.paper with the manuscripts under args.collection. Recommend integrate_into, add_new, split_new, or leave_aside. Does not edit the repo. /integrate-paper",
    phases: [
        #{ title: "Read", detail: "One reader for the paper, one for the collection" },
        #{ title: "Place", detail: "One judge per claim cluster, at most eight" },
        #{ title: "Verify", detail: "One skeptic per placement, fail closed" },
        #{ title: "Memo", detail: "Ledger plus a narrative that cannot add placements" },
    ],
};

let paper_schema = #{
    "type": "object",
    "required": ["notes", "claim_clusters"],
    "properties": #{
        "notes": #{ "type": "string" },
        "claim_clusters": #{
            "type": "array",
            "maxItems": 8,
            "items": #{
                "type": "object",
                "required": ["statement", "kind", "terms", "evidence_paths", "boundary"],
                "properties": #{
                    "statement": #{ "type": "string" },
                    "kind": #{ "type": "string" },
                    "terms": #{ "type": "array", "maxItems": 8, "items": #{ "type": "string" } },
                    "evidence_paths": #{ "type": "array", "maxItems": 8, "items": #{ "type": "string" } },
                    "boundary": #{ "type": "string" },
                    "bound_task": #{ "type": "string" },
                    "bound_class": #{ "type": "string" },
                    "bound_cost": #{ "type": "string" },
                },
            },
        },
    },
};

let collection_schema = #{
    "type": "object",
    "required": ["notes", "hosts"],
    "properties": #{
        "notes": #{ "type": "string" },
        "hosts": #{
            "type": "array",
            "maxItems": 16,
            "items": #{
                "type": "object",
                "required": ["path", "stated_result"],
                "properties": #{
                    "path": #{ "type": "string" },
                    "stated_result": #{ "type": "string" },
                    "terms": #{ "type": "array", "maxItems": 8, "items": #{ "type": "string" } },
                },
            },
        },
    },
};

let placement_schema = #{
    "type": "object",
    "required": ["cluster_id", "disposition", "reason"],
    "properties": #{
        "cluster_id": #{ "type": "string" },
        "disposition": #{ "type": "string" },
        "host_path": #{ "type": "string" },
        "reason": #{ "type": "string" },
        "terms_held": #{ "type": "array", "maxItems": 8, "items": #{ "type": "string" } },
        "conflicts": #{ "type": "array", "maxItems": 6, "items": #{ "type": "string" } },
        "new_papers": #{
            "type": "array",
            "maxItems": 3,
            "items": #{
                "type": "object",
                "required": ["title", "scope", "why_not_absorbed"],
                "properties": #{
                    "title": #{ "type": "string" },
                    "scope": #{ "type": "string" },
                    "why_not_absorbed": #{ "type": "string" },
                },
            },
        },
        "evidence": #{
            "type": "array",
            "maxItems": 6,
            "items": #{
                "type": "object",
                "required": ["path", "quote"],
                "properties": #{
                    "path": #{ "type": "string" },
                    "quote": #{ "type": "string" },
                },
            },
        },
    },
};

let verdict_schema = #{
    "type": "object",
    "required": ["cluster_id", "holds", "reason", "citation", "quoted"],
    "properties": #{
        "cluster_id": #{ "type": "string" },
        "holds": #{ "type": "boolean" },
        "reason": #{ "type": "string" },
        "citation": #{ "type": "string" },
        "quoted": #{ "type": "string" },
    },
};

let memo_schema = #{
    "type": "object",
    "required": ["narrative", "doubts"],
    "properties": #{
        "narrative": #{ "type": "string" },
        "doubts": #{ "type": "array", "maxItems": 8, "items": #{ "type": "string" } },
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
    if type_of(r) != "map" {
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

fn slashes(s) {
    let raw = trimmed(s);
    if raw == "" || raw.contains("\\") == false {
        return raw;
    }
    let parts = raw.split("\\");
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

fn strip_marker(s, marker) {
    if type_of(s) != "string" || s.contains(marker) == false {
        return s;
    }
    let parts = s.split(marker);
    if parts.len() < 2 {
        return s;
    }
    let rest = "";
    let i = 1;
    let first = true;
    while i < parts.len() {
        if first {
            first = false;
        } else {
            rest += marker;
        }
        rest += parts[i];
        i += 1;
    }
    rest
}

fn cut_token(s, token) {
    if type_of(s) != "string" || s.contains(token) == false {
        return s;
    }
    let parts = s.split(token);
    parts[0]
}

fn repo_path(raw) {
    let s = slashes(raw);
    let stripped = strip_marker(s, "omega_codex/tree/main/");
    if stripped == s {
        stripped = strip_marker(s, "omega_codex/blob/main/");
    }
    s = stripped;
    s = cut_token(s, "?");
    s = cut_token(s, "#");
    if ends_with(s, "/") && s.len() > 1 {
        s = s.sub_string(0, s.len() - 1);
    }
    s
}

fn safe_rel(p) {
    let path = trimmed(p);
    if path == "" || path.contains("\\") || path.contains(":") || path.contains(" ") {
        return "";
    }
    for segment in path.split("/") {
        if segment == "" || segment == "." || segment == ".." {
            return "";
        }
    }
    path
}

fn under_root(path, root) {
    let p = safe_rel(path);
    let r = safe_rel(root);
    if p == "" || r == "" || p == r {
        return "";
    }
    let prefix = r + "/";
    if starts_with(p, prefix) {
        return p;
    }
    if starts_with(p, "experiments/") || starts_with(p, "atlas/") || starts_with(p, "code/") || starts_with(p, "apps/") || starts_with(p, "dag/") || starts_with(p, "lean4/") || starts_with(p, "fm/") {
        return "";
    }
    prefix + p
}

fn evidence_path(path, paper, collection) {
    let from_paper = under_root(path, paper);
    if from_paper != "" {
        return from_paper;
    }
    under_root(path, collection)
}

fn clean_strings(raw, cap) {
    let out = [];
    if type_of(raw) != "array" {
        return out;
    }
    for item in raw {
        if out.len() >= cap {
            log("dropped extra string");
        } else {
            let s = trimmed(item);
            if s != "" {
                out.push(s);
            }
        }
    }
    out
}

fn legal_kind(k) {
    k == "formal" || k == "obstruction" || k == "operational" || k == "witness" || k == "prose"
}

fn legal_disposition(d) {
    d == "integrate_into" || d == "add_new" || d == "split_new" || d == "leave_aside"
}

fn has_path(rows, path) {
    for row in rows {
        if type_of(row) == "map" && row.path == path {
            return true;
        }
    }
    false
}

fn house_rules() {
    let s = "";
    s += "Use read_file and grep. Do not answer from memory. ";
    s += "Do not edit the repository. Do not run lake, cargo, git, or python. ";
    s += "Say terms, not admission. A result has force only on terms between the parties. ";
    s += "Keep a formal statement, a structural obstruction, an operational check, and a performed witness separate. ";
    s += "A bound must name its task, comparison class, and cost measure, or leave those three fields empty. ";
    s += "Do not promote a finite check into a general theorem. Do not recommend deleting, moving, or rewriting a historical manuscript. ";
    s += "Quote repository-relative paths with forward slashes. ";
    s += "An empty answer is valid only after you have opened the named files. ";
    s
}

fn paper_prompt(paper) {
    let s = house_rules();
    s += "Read the incoming paper at ";
    s += paper;
    s += ". Open README.md first. Then open, when they exist, paper.md, a claim ledger, INTEGRATION_CANDIDATES.md, and docs/integration_candidates.md. ";
    s += "Follow the README to the monograph only far enough to state each cluster. ";
    s += "Do not walk zip files, pdf files, logs, receipts, or prompts_and_outputs unless one claim-ledger row cites a single file you must open. ";
    s += "Return at most 8 claim clusters. kind is one of formal, obstruction, operational, witness, prose. ";
    s += "terms are the rows that must match for the result to count. evidence_paths are files you opened under the paper root. ";
    s += "boundary says what this cluster does not claim. ";
    s += "Put files you opened and files you could not open in notes.";
    s
}

fn collection_prompt(collection) {
    let s = house_rules();
    s += "Read the collection at ";
    s += collection;
    s += ". Open README.md first, then reading_guide.md when it exists. ";
    s += "A host is a manuscript or numbered paper directory that the README names. ";
    s += "Prefer the opening table, then combined drafts under synthesis/, then numbered paper directories. ";
    s += "Open that host's README or manuscript far enough to copy its stated result and the terms it names. ";
    s += "Return at most 16 hosts. path is the manuscript file or the paper directory, repository-relative, under the collection root. ";
    s += "Skip directories named 180_research, dist, build, or logs. Skip zip, pdf, and release-receipt files. ";
    s += "Put files you opened and hosts you skipped in notes.";
    s
}

fn bound_text(row) {
    let task = trimmed(row.bound_task);
    let klass = trimmed(row.bound_class);
    let cost = trimmed(row.bound_cost);
    if task == "" && klass == "" && cost == "" {
        return "";
    }
    if task == "" || klass == "" || cost == "" {
        return "";
    }
    let s = task;
    s += " | ";
    s += klass;
    s += " | ";
    s += cost;
    s
}

fn clean_papers(raw) {
    let out = [];
    if type_of(raw) != "array" {
        return out;
    }
    for item in raw {
        if out.len() >= 3 {
            log("dropped extra new paper");
        } else if type_of(item) != "map" {
            log("dropped non-map new paper");
        } else {
            let title = trimmed(item.title);
            let scope = trimmed(item.scope);
            let why = trimmed(item.why_not_absorbed);
            if title == "" || scope == "" || why == "" {
                log("dropped incomplete new paper");
            } else {
                out.push(#{
                    title: title,
                    scope: scope,
                    why_not_absorbed: why,
                });
            }
        }
    }
    out
}

fn clean_evidence(raw, paper, collection) {
    let out = [];
    if type_of(raw) != "array" {
        return out;
    }
    for item in raw {
        if out.len() >= 6 {
            log("dropped extra evidence quote");
        } else if type_of(item) != "map" {
            log("dropped non-map evidence");
        } else {
            let path = evidence_path(item.path, paper, collection);
            let quote = trimmed(item.quote);
            if path == "" || quote == "" {
                log("dropped evidence outside the paper and the collection");
            } else {
                out.push(#{ path: path, quote: quote });
            }
        }
    }
    out
}

fn headline_of(accepted) {
    let integrate_n = 0;
    let add_n = 0;
    let leave_n = 0;
    for row in accepted {
        if row.disposition == "integrate_into" {
            integrate_n += 1;
        } else if row.disposition == "add_new" || row.disposition == "split_new" {
            add_n += 1;
        } else if row.disposition == "leave_aside" {
            leave_n += 1;
        }
    }
    if integrate_n > 0 && add_n > 0 {
        return "mixed";
    }
    if integrate_n > 0 {
        return "integrate";
    }
    if add_n > 0 {
        return "add";
    }
    if leave_n > 0 {
        return "no_change";
    }
    "unresolved"
}

fn append_list(doc, rows) {
    if rows.len() == 0 {
        doc += "- None.\n";
        return doc;
    }
    for row in rows {
        doc += "- ";
        doc += row;
        doc += "\n";
    }
    doc
}

fn render(paper, collection, status, accepted, rejected, narrative, doubts) {
    let doc = "# Paper placement\n\n";
    doc += "Incoming paper: `";
    doc += paper;
    doc += "`\n\nCollection: `";
    doc += collection;
    doc += "`\n\nHeadline: `";
    doc += status;
    doc += "`\n\n";
    doc += "This memo recommends a placement. It does not edit the archive, promote a claim, or treat a finite check as a general theorem.\n\n";
    doc += "## Accepted\n\n";
    if accepted.len() == 0 {
        doc += "No placement survived verification.\n\n";
    }
    for row in accepted {
        doc += "### ";
        doc += row.cluster_id;
        doc += "\n\n";
        doc += "- Disposition: `";
        doc += row.disposition;
        doc += "`\n- Kind: ";
        doc += row.kind;
        doc += "\n- Statement: ";
        doc += row.statement;
        doc += "\n- Host: ";
        if row.host_path == "" {
            doc += "none";
        } else {
            doc += "`";
            doc += row.host_path;
            doc += "`";
        }
        doc += "\n- Reason: ";
        doc += row.reason;
        doc += "\n- Boundary: ";
        doc += row.boundary;
        doc += "\n";
        if row.bound != "" {
            doc += "- Bound (task | comparison class | cost): ";
            doc += row.bound;
            doc += "\n";
        }
        doc += "- Terms: ";
        let first = true;
        for term in row.terms {
            if first {
                first = false;
            } else {
                doc += "; ";
            }
            doc += term;
        }
        doc += "\n";
        if row.disposition == "add_new" || row.disposition == "split_new" {
            doc += "- New papers:\n";
            for np in row.new_papers {
                doc += "  - ";
                doc += np.title;
                doc += ". Scope: ";
                doc += np.scope;
                doc += " Why not absorbed: ";
                doc += np.why_not_absorbed;
                doc += "\n";
            }
        }
        doc += "- Verifier: ";
        doc += row.verifier_reason;
        doc += "\n- Citation: `";
        doc += row.citation;
        doc += "` ";
        doc += row.quoted;
        doc += "\n\n";
    }
    doc += "## Rejected or unverified\n\n";
    if rejected.len() == 0 {
        doc += "None.\n\n";
    }
    for row in rejected {
        doc += "- ";
        doc += row.cluster_id;
        doc += " `";
        doc += row.disposition;
        doc += "`: ";
        doc += row.verifier_reason;
        doc += "\n";
    }
    doc += "\n## Narrative\n\n";
    if narrative == "" {
        doc += "The narrative seat did not return usable prose. The lists above are the placement.\n\n";
    } else {
        doc += narrative;
        doc += "\n\n";
    }
    doc += "## Doubts\n\n";
    doc = append_list(doc, doubts);
    doc += "\n## What this memo does not claim\n\n";
    doc += "- It does not assert that a recommended new paper already exists on disk.\n";
    doc += "- It does not authorize a move, a deletion, or a rewrite of a historical manuscript.\n";
    doc += "- It does not widen a finite witness, an operational check, or a prose reading into a theorem.\n";
    doc
}

let paper_raw = "";
let collection_raw = "";
if args != () && type_of(args) == "map" {
    if args.paper != () {
        paper_raw = trimmed(args.paper);
    }
    if args.collection != () {
        collection_raw = trimmed(args.collection);
    }
}
if paper_raw == "" {
    paper_raw = "experiments/institutional_dark_age";
}
if collection_raw == "" {
    collection_raw = "atlas/archive/004_cognitive_warfare_and_limits_of_knowing";
}

let paper = safe_rel(repo_path(paper_raw));
let collection = safe_rel(repo_path(collection_raw));
if paper == "" || collection == "" {
    pause("verification", "args.paper and args.collection must be repository paths or omega_codex GitHub tree URLs.");
}
if paper == collection {
    pause("verification", "args.paper and args.collection must be different paths.");
}

log("paper " + paper);
log("collection " + collection);

phase("Read");
let reads = parallel([
    #{
        prompt: paper_prompt(paper),
        label: "read:paper",
        capability_mode: "read-only",
        output_schema: paper_schema,
    },
    #{
        prompt: collection_prompt(collection),
        label: "read:collection",
        capability_mode: "read-only",
        output_schema: collection_schema,
    },
]);

let paper_out = ();
let collection_out = ();
if type_of(reads) == "array" {
    if reads.len() > 0 {
        paper_out = output_map(reads[0]);
    }
    if reads.len() > 1 {
        collection_out = output_map(reads[1]);
    }
}
if paper_out == () {
    log("paper reader returned nothing usable");
}
if collection_out == () {
    log("collection reader returned nothing usable");
}

let clusters = [];
if paper_out != () && type_of(paper_out.claim_clusters) == "array" {
    for row in paper_out.claim_clusters {
        if clusters.len() >= 8 {
            log("dropped extra claim cluster");
        } else if type_of(row) != "map" {
            log("dropped non-map claim cluster");
        } else {
            let statement = trimmed(row.statement);
            let kind = trimmed(row.kind);
            let boundary = trimmed(row.boundary);
            let terms = clean_strings(row.terms, 8);
            let paths = [];
            if type_of(row.evidence_paths) == "array" {
                for item in row.evidence_paths {
                    if paths.len() >= 8 {
                        log("dropped extra cluster path");
                    } else {
                        let ep = under_root(item, paper);
                        if ep == "" {
                            let shown = trimmed(item);
                            if shown != "" {
                                log("dropped cluster path outside the paper " + shown);
                            }
                        } else {
                            paths.push(ep);
                        }
                    }
                }
            }
            let task = trimmed(row.bound_task);
            let klass = trimmed(row.bound_class);
            let cost = trimmed(row.bound_cost);
            if (task != "" || klass != "" || cost != "") && (task == "" || klass == "" || cost == "") {
                log("cleared incomplete bound on a cluster");
                task = "";
                klass = "";
                cost = "";
            }
            if statement == "" || legal_kind(kind) == false || boundary == "" || terms.len() == 0 || paths.len() == 0 {
                log("dropped unsourced or incomplete cluster");
            } else {
                clusters.push(#{
                    cluster_id: "c" + clusters.len().to_string(),
                    statement: statement,
                    kind: kind,
                    terms: terms,
                    evidence_paths: paths,
                    boundary: boundary,
                    bound_task: task,
                    bound_class: klass,
                    bound_cost: cost,
                });
            }
        }
    }
}

let hosts = [];
if collection_out != () && type_of(collection_out.hosts) == "array" {
    for row in collection_out.hosts {
        if hosts.len() >= 16 {
            log("dropped extra host");
        } else if type_of(row) != "map" {
            log("dropped non-map host");
        } else {
            let path = under_root(row.path, collection);
            let stated = trimmed(row.stated_result);
            let terms = clean_strings(row.terms, 8);
            if path == "" || stated == "" {
                log("dropped host outside the collection or without a stated result");
            } else if has_path(hosts, path) {
                log("dropped duplicate host " + path);
            } else {
                hosts.push(#{
                    host_id: "h" + hosts.len().to_string(),
                    path: path,
                    stated_result: stated,
                    terms: terms,
                });
            }
        }
    }
}

log(clusters.len().to_string() + " sourced clusters, " + hosts.len().to_string() + " in-scope hosts");

if clusters.len() == 0 {
    let empty_note = render(paper, collection, "unresolved", [], [], "", ["The paper reader returned no sourced claim cluster under the paper root."]);
    let empty_path = write_scratch_file("integrate-paper.md", empty_note);
    let empty_ledger = write_scratch_file("integrate-paper.json", json_encode(#{
        paper: paper,
        collection: collection,
        status: "NO_CLUSTERS",
        accepted: [],
        rejected: [],
    }));
    complete(#{
        path: empty_path,
        ledger: empty_ledger,
        report: empty_note,
        headline: "unresolved",
        accepted: 0,
        rejected: 0,
        new_papers: 0,
        status: "NO_CLUSTERS",
    });
}

phase("Place");
let place_jobs = [];
for cluster in clusters {
    let prompt = house_rules();
    prompt += "Decide where one claim cluster sits relative to the collection ";
    prompt += collection;
    prompt += ". Read the cluster evidence paths and any host you name. ";
    prompt += "Cluster JSON: ";
    prompt += json_encode(cluster);
    prompt += ". Eligible hosts JSON (no other host is allowed): ";
    prompt += json_encode(hosts);
    prompt += ". disposition is one of integrate_into, add_new, split_new, leave_aside. ";
    prompt += "integrate_into: one eligible host already carries the terms, and the cluster extends that host rather than opening a new comparison class. Set host_path to that host path. ";
    prompt += "add_new: no eligible host covers the cluster. Propose exactly one new paper with title, scope, and why_not_absorbed. ";
    prompt += "split_new: the cluster mixes two or three comparison classes that should not share a manuscript. Propose two or three new papers. ";
    prompt += "leave_aside: the collection already states this result on the same terms, or the cluster is outside the collection. ";
    prompt += "If the host list is empty, do not use integrate_into. ";
    prompt += "Echo cluster_id. evidence items need a path you opened and a short quote. ";
    prompt += "terms_held lists the terms that must match for this placement to count.";
    place_jobs.push(#{
        prompt: prompt,
        label: "place:" + cluster.cluster_id,
        capability_mode: "read-only",
        output_schema: placement_schema,
    });
}
let place_results = parallel(place_jobs);

let placements = [];
let place_i = 0;
if type_of(place_results) != "array" {
    log("placement panel returned nothing usable");
    place_results = [];
}
for r in place_results {
    if place_i >= clusters.len() {
        log("ignored extra placement result");
    } else {
    let cluster = clusters[place_i];
    let out = output_map(r);
    if out == () {
        log("place failed: " + cluster.cluster_id);
    } else {
        let disposition = trimmed(out.disposition);
        let reason = trimmed(out.reason);
        let echoed = trimmed(out.cluster_id);
        if echoed != "" && echoed != cluster.cluster_id {
            log("dropped placement with mismatched cluster id " + echoed);
        } else if legal_disposition(disposition) == false || reason == "" {
            log("dropped illegal placement for " + cluster.cluster_id);
        } else {
            let host_path = "";
            if disposition == "integrate_into" {
                host_path = under_root(out.host_path, collection);
                if host_path == "" || has_path(hosts, host_path) == false {
                    log("dropped integrate_into with no eligible host for " + cluster.cluster_id);
                    disposition = "";
                }
            }
            let papers = clean_papers(out.new_papers);
            if disposition == "add_new" && papers.len() != 1 {
                log("dropped add_new that did not propose exactly one paper for " + cluster.cluster_id);
                disposition = "";
            }
            if disposition == "split_new" && (papers.len() < 2 || papers.len() > 3) {
                log("dropped split_new outside two or three papers for " + cluster.cluster_id);
                disposition = "";
            }
            if disposition == "leave_aside" || disposition == "integrate_into" {
                papers = [];
            }
            let evidence = clean_evidence(out.evidence, paper, collection);
            if disposition != "" && evidence.len() == 0 {
                log("dropped placement without an in-scope quote for " + cluster.cluster_id);
                disposition = "";
            }
            if disposition != "" {
                placements.push(#{
                    cluster_id: cluster.cluster_id,
                    statement: cluster.statement,
                    kind: cluster.kind,
                    terms: cluster.terms,
                    boundary: cluster.boundary,
                    bound: bound_text(cluster),
                    disposition: disposition,
                    host_path: host_path,
                    reason: reason,
                    new_papers: papers,
                    evidence: evidence,
                    terms_held: clean_strings(out.terms_held, 8),
                    conflicts: clean_strings(out.conflicts, 6),
                });
            }
        }
    }
    }
    place_i += 1;
}

log(placements.len().to_string() + " placements entered verification of " + clusters.len().to_string() + " clusters");

let accepted = [];
let rejected = [];
if placements.len() == 0 {
    log("no placements to verify");
} else {
    phase("Verify");
    let verify_jobs = [];
    for row in placements {
        let prompt = house_rules();
        prompt += "Try to refute this placement. Open every evidence path and the host path, when one is set, with read_file. ";
        prompt += "Set holds=true only if the disposition still stands after that reading, citation is a repository-relative path you opened, and quoted is a short excerpt from that file. ";
        prompt += "If you cannot open the files, or the quote does not support the disposition, set holds=false. Default holds=false. ";
        prompt += "Do not repair the placement. Echo cluster_id. Placement JSON: ";
        prompt += json_encode(row);
        verify_jobs.push(#{
            prompt: prompt,
            label: "verify:" + row.cluster_id,
            capability_mode: "read-only",
            output_schema: verdict_schema,
        });
    }
    let verdicts = parallel(verify_jobs);
    let verdict_i = 0;
    if type_of(verdicts) == "array" {
        for v in verdicts {
            if verdict_i >= placements.len() {
                log("ignored extra verdict");
            } else {
                let row = placements[verdict_i];
                let out = output_map(v);
                let holds = false;
                let why = "verifier returned nothing usable";
                let citation = "";
                let quoted = "";
                if out != () {
                    let echoed = trimmed(out.cluster_id);
                    citation = evidence_path(out.citation, paper, collection);
                    quoted = trimmed(out.quoted);
                    why = trimmed(out.reason);
                    if echoed != "" && echoed != row.cluster_id {
                        holds = false;
                        why = "verifier cited a different cluster";
                    } else if out.holds == true && citation != "" && quoted != "" && why != "" {
                        holds = true;
                    } else {
                        holds = false;
                        if why == "" {
                            why = "verifier did not supply a citation and a quote";
                        }
                    }
                }
                let judged = #{
                    cluster_id: row.cluster_id,
                    statement: row.statement,
                    kind: row.kind,
                    terms: row.terms,
                    boundary: row.boundary,
                    bound: row.bound,
                    disposition: row.disposition,
                    host_path: row.host_path,
                    reason: row.reason,
                    new_papers: row.new_papers,
                    citation: citation,
                    quoted: quoted,
                    verifier_reason: why,
                };
                if holds {
                    accepted.push(judged);
                } else {
                    rejected.push(judged);
                }
            }
            verdict_i += 1;
        }
    }
    while verdict_i < placements.len() {
        let row = placements[verdict_i];
        rejected.push(#{
            cluster_id: row.cluster_id,
            statement: row.statement,
            kind: row.kind,
            terms: row.terms,
            boundary: row.boundary,
            bound: row.bound,
            disposition: row.disposition,
            host_path: row.host_path,
            reason: row.reason,
            new_papers: row.new_papers,
            citation: "",
            quoted: "",
            verifier_reason: "no verdict returned",
        });
        verdict_i += 1;
    }
}

for cluster in clusters {
    let seen = false;
    for row in accepted {
        if row.cluster_id == cluster.cluster_id {
            seen = true;
        }
    }
    for row in rejected {
        if row.cluster_id == cluster.cluster_id {
            seen = true;
        }
    }
    if seen == false {
        rejected.push(#{
            cluster_id: cluster.cluster_id,
            statement: cluster.statement,
            kind: cluster.kind,
            terms: cluster.terms,
            boundary: cluster.boundary,
            bound: bound_text(cluster),
            disposition: "leave_aside",
            host_path: "",
            reason: "",
            new_papers: [],
            citation: "",
            quoted: "",
            verifier_reason: "no placement survived the script filter",
        });
    }
}

log(accepted.len().to_string() + " accepted, " + rejected.len().to_string() + " rejected or unverified");

phase("Memo");
let status = headline_of(accepted);
let narrative = "";
let doubts = [];
let memo_prompt = house_rules();
memo_prompt += "Write a short placement narrative from this ledger only. Do not add a placement, a host, or a new paper that is not in the accepted list. ";
memo_prompt += "If you doubt a row, name it under doubts and leave the lists unchanged. ";
memo_prompt += "Headline: ";
memo_prompt += status;
memo_prompt += ". Accepted JSON: ";
memo_prompt += json_encode(accepted);
memo_prompt += ". Rejected JSON: ";
memo_prompt += json_encode(rejected);
let memo = agent(memo_prompt, #{
    label: "memo",
    capability_mode: "read-only",
    output_schema: memo_schema,
});
let memo_out = output_map(memo);
if memo_out != () {
    narrative = trimmed(memo_out.narrative);
    doubts = clean_strings(memo_out.doubts, 8);
}
if narrative == "" {
    log("memo narrative missing; ledger stands alone");
}

let new_titles = [];
for row in accepted {
    if row.disposition == "add_new" || row.disposition == "split_new" {
        for np in row.new_papers {
            new_titles.push(np.title);
        }
    }
}

let report = render(paper, collection, status, accepted, rejected, narrative, doubts);
let path = write_scratch_file("integrate-paper.md", report);
let ledger_path = write_scratch_file("integrate-paper.json", json_encode(#{
    paper: paper,
    collection: collection,
    status: status,
    accepted: accepted,
    rejected: rejected,
    new_papers: new_titles,
}));
complete(#{
    path: path,
    ledger: ledger_path,
    report: report,
    headline: status,
    accepted: accepted.len(),
    rejected: rejected.len(),
    new_papers: new_titles.len(),
    status: status,
});
