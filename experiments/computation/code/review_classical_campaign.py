"""Offline review of the saved classical-computation attempts and the continuation criterion."""
import argparse
from collections import Counter
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, lean, require

PREFIX = "experiments/z_jhc/pfp_classical_computation/"
RECORD = "derivations/classical_campaign_evidence.json"
LOCAL = ("code/Continuation.lean", "code/continuation.rs", "code/review_classical_campaign.py", "code/check_lean_package.py")


def digest(b):
    return "sha256:" + hashlib.sha256(b).hexdigest()


def canonical(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def chart(family):
    n, links = family["num_charts"], family["links"]
    # Build equivalence classes using identification links alone. Opposite poles are a separate map.
    pole = lambda i, p: 2 * i + int(p)
    classes = [{i} for i in range(2 * n)]
    for i, p, j, q in links:
        left, right = pole(i, p), pole(j, q)
        merged = set.union(*(g for g in classes if left in g or right in g))
        classes = [g for g in classes if g.isdisjoint(merged)] + [merged]
    groups = sorted(sorted(g) for g in classes)
    group_of = {p: i for i, g in enumerate(groups) for p in g}
    partner = [[group_of[p ^ 1] for p in g] for g in groups]
    colorings = [list(bits) for bits in itertools.product((False, True), repeat=n)
                 if all((bits[i] ^ p) == (bits[j] ^ q) for i, p, j, q in links)]
    return {"components": groups, "colorings": colorings,
            "descends": all(len(set(vals)) == 1 and vals[0] != i for i, vals in enumerate(partner))}


def swap_result(initial, moves):
    word = list(initial)
    for pos in moves:
        require(word[pos:pos + 2] == list("12"), "disabled historical swap")
        word[pos:pos + 2] = "21"
    return "".join(word)


def computed_fields(task, data):
    if task.startswith("CAL_01"):
        results = []
        for m in data["monoids"]:
            values = list(itertools.product((False, True), repeat=2))
            add = {"OR": lambda a, b: a or b, "XOR": lambda a, b: a ^ b}[m["op"]]
            witnesses = [(a, b) for a, b in values if not add(a, b) and (a or b)]
            x, y = witnesses[0] if witnesses else (None, None)
            results.append(dict(id=m["id"], zero_sum_free=not witnesses,
                                faithful_support_exists=all(add(a, b) == (a or b) for a, b in values),
                                cex_x=x, cex_y=y))
        return {"results": results}
    if task.startswith("CAL_02"):
        p = data["partner_map"]
        s = data["anchor"]
        orbit = []
        while s not in orbit:
            orbit.append(s)
            s = p[s]
        def walk(k):
            s = data["anchor"]
            for _ in range(k):
                s = p[s]
            return s
        outside = sorted(set(range(data["carrier_size"])) - set(orbit))
        return dict(orbit_walk_step_6=walk(data["even_k"]), orbit_walk_step_7=walk(data["odd_k"]),
                    everywhere_free_involutive=all(x != i and p[x] == i for i, x in enumerate(p)),
                    orbit_covers_whole_carrier=not outside, unreached_elements=outside)
    if task.startswith("CAL_03"):
        c = chart(data)
        sample = next((w for w in c["colorings"] if not w[0]), None)
        return dict(two_colorable=bool(c["colorings"]), sample_coloring=sample, partner_descent_exists=c["descends"])
    if task.startswith("H1_"):
        # In Z and Z[i], 1 and -1 cancel. With min, the result is infinity iff both inputs are infinity.
        zsf = {"Int_Add": False, "GI_Add": False, "Tropical_Nat_Min": True}
        return {"results": [dict(id=m["id"], zero_sum_free=zsf[m["id"]], faithful_support_exists=zsf[m["id"]],
                                 classical_witness_pushforward=zsf[m["id"]]) for m in data["monoids"]]}
    if task.startswith("H2_"):
        return {"families": [dict(id=k, two_colorable=bool(c["colorings"]), partner_descent_exists=c["descends"])
                             for k, f in data.items() if (c := chart(f))]}
    if task.startswith("H3_"):
        a, b = data["list_A"], data["list_B"]
        queue, visited = [tuple(a)], {tuple(a)}
        while queue:
            seq = queue.pop()
            for i, (x, y) in enumerate(zip(seq, seq[1:])):
                if abs(x-y) >= 2:
                    nxt = (*seq[:i], y, x, *seq[i+2:])
                    if nxt not in visited:
                        queue.append(nxt)
                        visited.add(nxt)
        return dict(endpoint_A=swap_result(data["word"], a), endpoint_B=swap_result(data["word"], b),
                    list_equal=a == b, interchange_equivalent=tuple(b) in visited,
                    pair_1_2_disjoint=abs(1-2) >= 2, normalized_list=list(min(visited)))
    if task.startswith("H4_"):
        words = data["support_list"]
        active = sorted(w for w, n in Counter(words).items() if n % 2)
        return dict(canonical_support=active, cancels_even_duplicates="101" not in active,
                    witness_escape_word="0"*(max(map(len, words))+1), everywhere_flip_in_finite_class=False)
    if task.startswith("H5_"):
        a, b = data["g1_states"], data["g2_states"]
        first = next(k for k in range(a*b) if (k % a == a-1) != (k % b == b-1))
        return dict(product_bound=a*b, first_mismatch_step=first,
                    minimal_twin_flip_index=max(data["queried_indices"])+1, realizes_all_threads=False)
    raise ValueError(task)


def read_archive(graph, sources):
    rows = {row["path"][len(PREFIX):]: row for row in sources if row["path"].startswith(PREFIX)}
    used, attempts, finite, charts = {}, {}, {}, {}
    def read(rel):
        row = rows[rel]
        b = Path(row["location"]).read_bytes()
        require(digest(b) == "sha256:" + row["sha256"], "archive drift: "+rel)
        used[rel] = (row["id"], row["sha256"])
        return b
    def obj(rel):
        return json.loads(read(rel))

    ledger = obj("evidence/budget_ledger.json")
    budget = {a["run_name"]: a for a in ledger["attempts"]}
    require(len(budget) == len(ledger["attempts"]) and
            [a["attempt_id"] for a in ledger["attempts"]] == list(range(1, len(budget)+1)), "ledger order")
    require(sum(a["actual_microusd"] or 0 for a in budget.values()) == ledger["spent_microusd"] <= ledger["cap_microusd"],
            "ledger subtotal")
    for path in sorted(k for k in rows if k.startswith("runs/") and k.endswith("/replay_manifest.json")):
        d, name = path.rsplit("/", 1)[0]+"/", path.split("/")[1]
        m, h = obj(path), obj(d+"host_receipt.json")
        prompt, raw, meta = read(d+"rendered_prompt.json"), read(d+"raw_output.txt"), obj(d+"provider_meta.json")
        p = json.loads(prompt)
        task, acc = m["task_id"], h["accepted"]
        require(name == m["run_name"] == p["run_name"] == meta["run_name"] and task == p["task_id"] == h["task_id"]
                and m["provider"] == p["provider"] == meta["provider"]
                and m["model"] == p["model"] == meta["requested_model"], "identity: "+name)
        cfg = {k:p[k] for k in ("generation_id","effort","temperature","max_output_tokens","logit_bias")}
        require(m["decoding_config"] == cfg and digest(prompt) == m["prompt_sha256"]
                and digest(raw) == m["raw_reply_sha256"] and digest(canonical(h)) == m["receipt_digest"]
                and h["checker_sha256"] == m["checker_digest"] and m["host_accepted"] is acc
                and h["authority_effect"] == "None" and type(acc) is bool and acc == (h["errors"] == [])
                and h["terminal"] == ("HOST_ACCEPTED" if acc else "TYPED_REFUSAL"), "manifest: "+name)
        a = budget[name]
        require((a["model"],a["provider"],a["state"],a["actual_microusd"],a["cost_source"]) ==
                (m["model"],m["provider"],meta["status"],meta["actual_microusd"],meta["cost_source"]), "budget: "+name)
        attempts[name] = dict(task=task, host_accepted=acc, checker_digest=m["checker_digest"],
                              provider_status=meta["status"], reply_bytes=len(raw))
        if raw:
            try:
                reply = json.loads(raw)
            except ValueError:
                reply = None
        else:
            reply = None
        attempts[name]["reply_format"] = "json" if reply is not None else "malformed" if raw else "empty"
        if task.startswith(("CAL_", "H1_", "H2_", "H3_", "H4_", "H5_")):
            data = json.JSONDecoder().raw_decode(p["user_prompt"].split("Input Data (exact JSON):",1)[1].lstrip())[0]
            fields = computed_fields(task, data)
            require(finite.setdefault(task, fields) == fields, "finite task variant: "+task)
            correct = isinstance(reply,dict) and all(k in reply and canonical(reply[k]) == canonical(v) for k,v in fields.items())
            attempts[name]["answer_fields_correct"] = correct
            if task.startswith("H2_"):
                charts.update({key:chart(f) for key,f in data.items()})
        if "lean_verified" in h:
            sub = obj(d+"lean_receipt.json")
            candidate = read(d+"Candidate.lean").decode().replace("\r\n","\n")
            require(sub["accepted"] is h["lean_verified"] is True and sub["exit_code"] == 0
                    and sub["code_sha256"] == digest(candidate.encode()) and not sub["disallowed_axioms"]
                    and not sub["missing_expected_theorems"] and reply["lean_code"] == candidate,
                    "candidate subcheck: "+name)
            attempts[name]["lean_subcheck"] = sub["axioms_reported"]
    require(set(attempts) == set(budget), "run coverage")
    require({k for k in rows if k.startswith("runs/")} == {k for k in used if k.startswith("runs/")}, "extra run file")
    summaries = {}
    def verify_summary(value, names):
        if isinstance(value, list):
            for item in value:
                verify_summary(item, names)
        elif isinstance(value, dict) and "run_name" not in value:
            for item in value.values():
                verify_summary(item, names)
        elif isinstance(value, dict):
            name = value["run_name"]
            names.append(name)
            path = "runs/"+name+"/"
            m, h, meta = (obj(path+f) for f in ("replay_manifest.json","host_receipt.json","provider_meta.json"))
            expected = {"run_name":name, "provider_status":meta["status"], "task_id":m["task_id"],
                        "accepted":h["accepted"], "errors":h["errors"], "model":m["model"], "provider":m["provider"],
                        "raw_sha256":m["raw_reply_sha256"]}
            for key in ("usage","elapsed_ms","cost_source","actual_microusd"):
                expected[key] = meta[key]
            if "file_search_call_count" in value:
                expected["file_search_call_count"] = meta["file_search_call_count"]
            preview = value["raw_preview"].replace("\r\n","\n")
            text = read(path+"raw_output.txt").decode("utf8").replace("\r\n","\n")
            require(text.startswith(preview) and {k:v for k,v in value.items() if k!="raw_preview"} == expected,
                    "summary fields differ: "+name)

    for filename in ("wave1_mining_receipt", "wave2_paired_trial_receipt", "seam2_logit_probe_receipt",
                     "wave3_frontier_receipt", "wave4_vector_store_receipt"):
        wave = obj("evidence/"+filename+".json")
        require(wave["authority_effect"] == "None","wave authority: "+filename)
        names = []
        verify_summary(wave, names)
        summaries[filename] = len(names)
        if filename == "wave1_mining_receipt":
            winners = sum(attempts[n]["host_accepted"] for n in names)
            require((len(names), winners, len(names)-winners) ==
                    (wave["total_runs"],wave["accepted_count"],wave["rejected_count"]), "wave one totals")
        if filename == "wave2_paired_trial_receipt":
            for row in wave["rows"]:
                for gen in ("g0","g2"):
                    name = "w2_"+gen+"_"+row["reader"]+"_"+row["task_id"].lower()
                    h = obj("runs/"+name+"/host_receipt.json")
                    require(row[gen+"_accepted"] == h["accepted"] and row[gen+"_errors"] == h["errors"]
                            and row["model"] == budget[name]["model"], "held-out panel: "+name)
            require((len(wave["rows"]),sum(v["g0_accepted"] for v in wave["rows"]),
                     sum(v["g2_accepted"] for v in wave["rows"])) ==
                    (wave["heldout_panels"],wave["g0_baseline_correct"],wave["g2_immunized_correct"]), "wave two totals")
    whole = obj("evidence/campaign_summary_receipt.json")
    require(whole["wave4"] == obj("evidence/wave4_vector_store_receipt.json") and whole["budget_snapshot"] == ledger
            and whole["ledger_entry_count"] == len(read("evidence/wf55_failure_rule_ledger.jsonl").splitlines()),
            "campaign summary")
    h1 = "w2_g2_nv_minimax_h1_semiring_mixed_three"
    h2 = "w2_g0_nv_minimax_h2_chart_five_cycle_compare"
    square = ["w2_seam2_oai_4omini_base", "w2_seam2_oai_4omini_logit_steered"]
    require(all(attempts[n]["host_accepted"] and attempts[n]["answer_fields_correct"] for n in (h1,h2)),
            "accepted finite example changed")
    require([len(charts[k]["components"]) for k in ("PentagonTwist","HexagonSplit")] == [5,4]
            and [False,True,False,True] not in charts["HexagonSplit"]["colorings"], "chart correction")
    require(read("runs/"+square[0]+"/raw_output.txt") == read("runs/"+square[1]+"/raw_output.txt")
            and all(attempts[n]["reply_format"] == "json" and not attempts[n]["answer_fields_correct"] for n in square),
            "steered square correction")
    findings = {"accepted_wrong_witnesses":[h1,h2],"parsed_but_incorrect":square,
                "split_coloring_in_accepted_explanation":[False,True,False,True],
                "tropical_min_counterexample":"min(0, infinity) = 0"}
    return {"authority_effect":"None","findings":findings,"summary_rows":summaries,"attempt_files":sum(k.startswith("runs/") for k in used),
            "source_set_digest":digest(canonical(used)), "attempts":attempts,"finite_fields":finite,"charts":charts,
            "priced_subtotal_microusd":ledger["spent_microusd"], "unpriced_attempts":sum(a["actual_microusd"] is None for a in budget.values())}


def query_dependencies(src, names, cwd):
    require(all(re.fullmatch(r"[\w.]+", n) for n in names), "unexpected theorem name")
    # Some archived files already contain their own #print commands; inspect each named report.
    output = lean(src.replace("\r\n","\n")+"\n"+"\n".join("#print axioms "+n for n in names), cwd)
    reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output, re.M)
    actual = {n:sorted(x.strip() for x in ds.split(",") if x.strip()) for n,ds in reports}
    require(actual.keys() == set(names), "Lean report coverage")
    return actual


def replay(graph, sources):
    result = read_archive(graph, sources)
    idx = {r["path"]:r for r in sources}
    def source(rel):
        row = idx[PREFIX+rel]
        data = Path(row["location"]).read_bytes()
        require(digest(data) == "sha256:"+row["sha256"], rel)
        return data
    cwd = ROOT.parents[1]/"lean4"
    version = subprocess.check_output(["lean","--version"],cwd=cwd,encoding="utf8").strip()
    require("version 4.33.0," in version.lower(), "wrong Lean toolchain")
    audit = json.loads(source("evidence/lean_axiom_audit.json"))
    archive = source("lean4/ClassicalComputationDefinitive.lean")
    require(digest(archive) == "sha256:"+audit["source_sha256"], "kernel source changed")
    deps = query_dependencies(archive.decode("utf-8-sig"),audit["theorems"],cwd)
    require(deps == {n: sorted(ds) for n,ds in audit["theorems"].items()} and len(deps)==audit["theorem_count"]
            and sum(not ds for ds in deps.values()) == audit["zero_axiom_count"] and audit["authority_effect"]=="None",
            "archived dependency census")
    names = ["Continuation."+x for x in ("futureEq_stable","stable_preserves_futures","record_suffices_iff")]
    local = query_dependencies((ROOT/LOCAL[0]).read_text(encoding="utf8"),names,cwd)
    require(all(ds == ["propext"] for ds in local.values()), "local dependency change")
    d = "runs/w3_lean_sol62/"
    sub = json.loads(source(d+"lean_receipt.json"))
    require(query_dependencies(source(d+"Candidate.lean").decode(),sub["axioms_reported"],cwd) ==
            {n:sorted(ds) for n,ds in sub["axioms_reported"].items()}, "Lean subcheck dependencies")
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/("controls.exe" if os.name=="nt" else "controls")
        subprocess.run(["rustc","--edition=2021","--test",str(ROOT/LOCAL[1]),"-o",str(exe)],check=True)
        output=subprocess.check_output([str(exe),"--test-threads=1"],encoding="utf8")
    tests=sorted(re.findall(r"^test (\w+) \.\.\. ok$",output,re.M))
    require(tests == sorted(re.findall(r"#\[test\]\s+fn (\w+)",(ROOT/LOCAL[1]).read_text(encoding="utf8")))
            and len(tests)==3,"Rust coverage")
    revision = graph["guide"]["repository_revision"]
    path = "code/rust/src/spine/succession/relational_retention.rs"
    reviewed = subprocess.check_output(["git", "cat-file", "blob", revision + ":" + path], cwd=graph["source_root"])
    with tempfile.TemporaryDirectory() as tmp:
        crate = Path(tmp) / "relational_retention.rs"
        crate.write_bytes(reviewed)
        binary = Path(tmp) / ("relational.exe" if os.name == "nt" else "relational")
        subprocess.run(["rustc", "--edition=2021", "--test", str(crate), "-o", str(binary)], check=True)
        log = subprocess.check_output([str(binary), "--test-threads=1"], encoding="utf8")
    old_tests = sorted(re.findall(r"^test tests::(\w+) \.\.\. ok$", log, re.M))
    require(len(old_tests) == 6 and old_tests == sorted(re.findall(
        r"#\[test\]\s+fn (\w+)", reviewed.decode())), "DER-35 Rust coverage")
    result["der35_rust"] = {"path": path, "revision": revision, "source_sha256":digest(reviewed),
                            "tests":old_tests, "scope":"Three-state finite relational mirrors and branching fixture"}
    bindings = {PREFIX + rel: {"source_id":idx[PREFIX+rel]["id"], "sha256":idx[PREFIX+rel]["sha256"]}
                for rel in ("lean4/ClassicalComputationDefinitive.lean", "evidence/lean_axiom_audit.json",
                            d+"Candidate.lean", d+"lean_receipt.json")}
    result.update(kernel_sources=bindings, guide_revision=graph["guide"]["repository_revision"], local_sha256={f:digest((ROOT/f).read_bytes()) for f in LOCAL},
                  lean_version=version, rust_version=subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),
                  archived_declarations=deps, local_declarations=local, rust_controls=tests)
    return result


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    graph=json.loads((ROOT/"computation_dag.json").read_bytes())
    sources=[json.loads(l) for l in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    result=replay(graph,sources)
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(result,indent=2)+"\n",encoding="utf8",newline="\n")
    else:
        require(result==json.loads((ROOT/RECORD).read_bytes()),"replay differs")
    print(f"{len(result['attempts'])} attempts, {result['attempt_files']} files, {len(result['archived_declarations'])} archived and 3 local theorems, 3 local and 6 DER-35 Rust tests")
