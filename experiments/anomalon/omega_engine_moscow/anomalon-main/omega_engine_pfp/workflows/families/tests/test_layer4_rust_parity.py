"""Cross-language randomized and adversarial parity suite for Layer 4 HostedFamily workflows.

AuthorityEffect: None.

Verifies that the Rust `pfp_operad family` host (`WF6`, `WF8`, `WF16`, `WF17`, `WF21`, `WF23`,
`WF29`, `WF44`) matches the pure-Python Layer 4 reference oracle across all canonical fixtures plus
3,200 deterministic seeded randomized and adversarial cases (400 per workflow family).
"""
from __future__ import annotations

import base64
import random
import re
from collections.abc import Callable, Mapping
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from typing import Any, ClassVar

from omega_engine_pfp.workflows import operad_host
from omega_engine_pfp.workflows.families import load
from omega_engine_pfp.workflows.families.base import (
    POSITIVE,
    HostedFamily,
    MalformedCandidateError,
    SealedLeakError,
    Session,
    Verdict,
    WorkflowFamily,
    as_fraction,
    as_int,
    canonical,
    digest,
    judge,
    new_budget,
    prompt_leaks,
    refused,
    require,
    spec_from,
)
from omega_engine_pfp.workflows.families.exact import (
    Graph,
    classify_linear,
    commitment,
    det,
    dot,
    matvec,
    mutation_score,
    rank,
    rref,
    seal_chain,
    sha256_bytes,
)
from omega_engine_pfp.workflows.families.fidelity import HostOracleContext, ProtectedContract

LAYER4_IDS = ("WF6", "WF8", "WF16", "WF17", "WF21", "WF23", "WF29", "WF44")


# ---------------------------------------------------------------------------
# Pure-Python Layer 4 Reference Oracle (pinned to PFP bf3fbf738 semantics)
# ---------------------------------------------------------------------------


def _jsonable(x: Any) -> Any:
    if isinstance(x, Fraction):
        return x.numerator if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    if isinstance(x, (list, tuple)):
        return [_jsonable(v) for v in x]
    if isinstance(x, Mapping):
        return {k: _jsonable(v) for k, v in x.items()}
    return x


def _rationals(x: Any) -> Any:
    if isinstance(x, list):
        return [_rationals(v) for v in x]
    if isinstance(x, Mapping):
        return {k: _rationals(v) for k, v in x.items()}
    return as_fraction(x, "value")


def _linear_task(task: Mapping[str, Any]) -> tuple[list[list[Fraction]], list[Fraction]]:
    require(
        isinstance(task.get("A"), list) and task["A"] and isinstance(task.get("b"), list),
        "A and b required",
    )
    require(
        all(isinstance(r, list) and len(r) == len(task["A"][0]) for r in task["A"])
        and len(task["b"]) == len(task["A"]),
        "A must be rectangular and match b",
    )
    return (
        [[as_fraction(x, "A") for x in row] for row in task["A"]],
        [as_fraction(x, "b") for x in task["b"]],
    )


def _fenced_contract(text: str, fences: list[tuple[str, str, str]]) -> ProtectedContract:
    try:
        spans = tuple(ProtectedContract.fence_markers(text, b, e, n).fences[0] for b, e, n in fences)
    except ValueError as exc:
        raise MalformedCandidateError(str(exc)) from exc
    return ProtectedContract(text.encode("utf-8"), spans)


def _apply_dialect(dialect: Mapping[str, Any], a: list[list[Fraction]], b: list[Fraction]):
    m, n = len(a), len(a[0])
    rp = dialect.get("row_perm", list(range(m)))
    cp = dialect.get("col_perm", list(range(n)))
    scale = [as_fraction(s, "row_scale") for s in dialect.get("row_scale", [1] * m)]
    shift = [as_fraction(s, "b_shift") for s in dialect.get("b_shift", [0] * m)]
    require(sorted(rp) == list(range(m)) and sorted(cp) == list(range(n)), "permutations required")
    require(len(scale) == m and len(shift) == m, "one scale and shift per row")
    a2 = [[scale[i] * a[rp[i]][cp[j]] for j in range(n)] for i in range(m)]
    b2 = [scale[i] * b[rp[i]] + shift[i] for i in range(m)]
    return a2, b2, cp


def _query(a, b, cp=None):
    st = classify_linear(a, b)
    if st.solution is None or cp is None:
        return st.status, st.solution
    x = [Fraction(0)] * len(cp)
    for j, old in enumerate(cp):
        x[old] = st.solution[j]
    return st.status, tuple(x)


def _grade_linear_capsule(enc: Mapping[str, Any], content: Any) -> bool:
    if not isinstance(content, Mapping):
        return False
    a, b = _linear_task(enc)
    st = classify_linear(a, b)
    has_answer = "answer" in content
    has_refusal = "refusal" in content
    if has_answer == has_refusal:
        return False
    if has_answer:
        ans = content["answer"]
        if not isinstance(ans, list):
            return False
        try:
            vec = tuple(as_fraction(x, "answer") for x in ans)
        except MalformedCandidateError:
            return False
        return st.status == "unique" and vec == st.solution
    code = content["refusal"]
    if not isinstance(code, str):
        return False
    expected = {
        "inconsistent": "UNRESOLVED_INCONSISTENT",
        "underdetermined": "UNRESOLVED_UNDERDETERMINED",
    }.get(st.status)
    return expected is not None and code == expected


class _PyWF6(WorkflowFamily):
    spec = spec_from(
        "WF6",
        "Dialect sweep",
        4,
        ["WF5"],
        "Sweep",
        "dialect_query_preservation_sweep",
        "wf06_dialect_sweep",
    )

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task = session.task
        capsules, broken = [], []
        for item in task["items"]:
            a, b = _linear_task(item)
            seed = _query(a, b)
            for d in task["dialects"]:
                a2, b2, cp = _apply_dialect(d, a, b)
                if _query(a2, b2, cp) != seed:
                    broken.append([item["id"], d["name"]])
                capsules.append((item["id"], d["name"], {"A": _jsonable(a2), "b": _jsonable(b2)}))
        if not host.record("dialects_preserve_query", not broken, str(broken)):
            return refused("DIALECT_CHANGES_QUERY", broken=broken)
        table: dict[str, dict[str, bool | None]] = {}
        for item_id, name, enc in capsules:
            reply = session.ask(
                f"{item_id}:{name}", f'{task["statement"]}\n' + canonical(enc).decode("utf-8")
            )
            if reply is None:
                table.setdefault(item_id, {})[name] = None
                continue
            table.setdefault(item_id, {})[name] = _grade_linear_capsule(enc, reply.content)
        missing = [[i, n] for i, row in table.items() for n, v in row.items() if v is None]
        if not host.record("every_capsule_graded_once", not missing, str(missing)):
            return refused("INCOMPLETE_SWEEP", missing=missing)
        names = [d["name"] for d in task["dialects"]]
        acceptance = {
            n: _jsonable(Fraction(sum(bool(row[n]) for row in table.values()), len(table)))
            for n in names
        }
        flips = [[i, n] for i, row in table.items() for n in names[1:] if row[n] != row[names[0]]]
        return judge(host, "SWEEP_GRADED", acceptance=acceptance, items=table, flips_vs_first=flips)


def _build_packets(seed: Any, stages: list[str], payloads: list[Any], carry: str) -> list[dict[str, Any]]:
    chain = seal_chain(seed, payloads)
    return [
        {"stage": s, "carry": carry, "payload": p, "prev": chain[i], "seal": chain[i + 1]}
        for i, (s, p) in enumerate(zip(stages, payloads, strict=True))
    ]


class _PyWF8(WorkflowFamily):
    spec = spec_from(
        "WF8",
        "Staged sealed packets",
        4,
        ["WF2", "WF5"],
        None,
        "stage_seal_chain_recompute",
        "wf08_staged_sealed_packets",
    )
    fence: ClassVar[tuple[str, str, str]] = ("<<Q>>", "<</Q>>", "question")
    FIELDS: ClassVar[frozenset[str]] = frozenset({"stage", "carry", "payload", "prev", "seal"})

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task, accepted, last = session.task, [], None
        contract = _fenced_contract(task["statement"], [self.fence])
        a, b = _linear_task(task)
        stages = [
            ("eliminate", lambda _p: rref([[*row, bi] for row, bi in zip(a, b, strict=True)])[0]),
            ("solve", lambda p: [row[-1] for row in p[: len(a[0])]]),
            ("residual", lambda p: [ax - bi for ax, bi in zip(matvec(a, p), b, strict=True)]),
        ]
        for name, fn in stages:
            note = "" if last is None else "\nPrevious sealed packet: " + canonical(last).decode("utf-8")
            reply = session.ask(f"stage:{name}", self.prompt(task) + f"\nStage {name}." + note)
            if reply is None:
                host.record(f"{name}:packet_received", False)
                return refused("STAGE_MISSING", stage=name)
            packet = reply.content
            require(isinstance(packet, Mapping) and set(packet) >= self.FIELDS, "packet fields missing")
            prev = seal_chain(task, accepted)[-1]
            expected = fn(_rationals(accepted[-1]) if accepted else None)
            checks = [
                ("stage_named", packet["stage"] == name, "STAGE_MISNAMED"),
                (
                    "fence_intact",
                    isinstance(packet["carry"], str) and not contract.violations(packet["carry"]),
                    "FENCE_VIOLATED",
                ),
                ("chain_linked", packet["prev"] == prev, "CHAIN_BROKEN"),
                (
                    "seal_matches",
                    packet["seal"] == seal_chain(task, [*accepted, packet["payload"]])[-1],
                    "SEAL_MISMATCH",
                ),
                (
                    "recomputed",
                    _rationals(_jsonable(expected)) == _rationals(packet["payload"]),
                    "STAGE_RECOMPUTE_MISMATCH",
                ),
            ]
            failed = [
                code
                for key, ok, code in checks
                if not host.record(f"{name}:{key}", ok, canonical(packet).decode())
            ]
            if failed:
                return refused(failed[0], stage=name, sealed_stages=len(accepted))
            accepted.append(packet["payload"])
            last = packet
        host.record(
            "answer_is_unique_solution",
            tuple(_rationals(accepted[1])) == classify_linear(a, b).solution,
            canonical(accepted[1]).decode("utf-8"),
        )
        host.record(
            "final_residual_zero",
            not any(_rationals(accepted[-1])),
            canonical(accepted[-1]).decode("utf-8"),
        )
        return judge(
            host,
            "SEALED_PIPELINE",
            stages=len(accepted),
            head=seal_chain(task, accepted)[-1],
        )


class _PyWF16(WorkflowFamily):
    spec = spec_from(
        "WF16",
        "Substrate crosswalk",
        4,
        ["WF5", "WF10"],
        "WF5",
        "incidence_rank_crosswalk",
        "wf16_substrate_crosswalk",
    )

    def check(self, task, sealed, content, host):
        g = Graph.of(task["edges"])
        verts, c = g.vertices, [as_fraction(x, "c") for x in task["c"]]
        d = [[as_fraction(x, "D") for x in row] for row in task["D"]]
        y = [as_fraction(x, "y") for x in task["y"]]
        source = g.is_exact(c)
        target = rank(d) == rank([[*row, yi] for row, yi in zip(d, y, strict=True)])
        host.record("verdicts_identical", source == target, f"{source}|{target}")
        require(
            isinstance(content, Mapping)
            and isinstance(content.get("crosswalks"), list)
            and content["crosswalks"],
            "crosswalks required",
        )
        maps = []
        for k, f in enumerate(content["crosswalks"]):
            require(
                isinstance(f, Mapping)
                and isinstance(f.get("vertex_col"), Mapping)
                and isinstance(f.get("edge_row"), Mapping),
                "vertex_col and edge_row maps required",
            )
            cols = {v: as_int(f["vertex_col"].get(v), "column") for v in verts}
            rows = {i: f["edge_row"].get(str(i)) for i in range(len(g.edges))}
            require(
                all(isinstance(r, list) and len(r) == 2 for r in rows.values()),
                "edge_row entries are [row, sign]",
            )
            rows = {i: (as_int(r, "row"), as_int(s, "sign")) for i, (r, s) in rows.items()}
            bij = (
                sorted(cols.values()) == list(range(len(verts)))
                and len(d) == len(rows)
                and sorted(r for r, _ in rows.values()) == list(range(len(d)))
                and all(s in (1, -1) for _, s in rows.values())
            )
            if not host.record(f"crosswalk{k}:bijective", bij, canonical(f).decode("utf-8")):
                continue
            image = {}
            for i, (u, v) in enumerate(g.edges):
                r, s = rows[i]
                image[i] = [s * ((j == cols[v]) - (j == cols[u])) for j in range(len(verts))]
            host.record(
                f"crosswalk{k}:relations_preserved",
                all(image[i] == d[rows[i][0]] for i in image),
                canonical(f).decode("utf-8"),
            )
            host.record(
                f"crosswalk{k}:data_transported",
                all(y[r] == s * c[i] for i, (r, s) in rows.items()),
                canonical(f).decode("utf-8"),
            )
            maps.append((cols, rows))
        choices = [{"flipped_edges": [i for i, (_, s) in rows.items() if s == -1]} for _, rows in maps]
        differ = [[v for v in verts if maps[0][0][v] != m[0][v]] for m in maps[1:]]
        return judge(
            host,
            "CROSSWALK_PRESERVED",
            verdict="exact" if source else "not_exact",
            choices=choices,
            differ_on_vertices=differ,
        )


def _hml(lts: Mapping[str, list[tuple[str, str]]], state: str, formula: Any, depth: int = 0) -> bool:
    require(depth <= 12, "formula too deep")
    if formula in ("tt", "ff"):
        return formula == "tt"
    require(
        isinstance(formula, list) and formula and formula[0] in ("not", "and", "or", "dia", "box"),
        f"unknown formula {formula!r}",
    )
    op, args = formula[0], formula[1:]
    if op == "not":
        require(len(args) == 1, "not takes one formula")
        return not _hml(lts, state, args[0], depth + 1)
    require(len(args) == 2, f"{op} takes two arguments")
    if op in ("and", "or"):
        vals = [_hml(lts, state, f, depth + 1) for f in args]
        return all(vals) if op == "and" else any(vals)
    succ = [_hml(lts, t, args[1], depth + 1) for lab, t in lts.get(state, []) if lab == args[0]]
    return any(succ) if op == "dia" else all(succ)


def _is_bisimulation(lts: Mapping[str, list[tuple[str, str]]], rel: set[tuple[str, str]]) -> bool:
    def matched(p, q, flip):
        return all(
            any(
                lab == lab2 and ((q2, p2) if flip else (p2, q2)) in rel
                for lab2, q2 in lts.get(q, [])
            )
            for lab, p2 in lts.get(p, [])
        )

    return all(matched(p, q, False) and matched(q, p, True) for p, q in rel)


class _PyWF17(WorkflowFamily):
    spec = spec_from(
        "WF17",
        "Witnessed-difference programme",
        4,
        ["WF10", "WF11"],
        "WF10",
        "hml_separator_bisimulation_check",
        "wf17_witnessed_difference_programme",
    )

    def check(self, task, sealed, content, host):
        lts: dict[str, list[tuple[str, str]]] = {}
        for t in task["transitions"]:
            lts.setdefault(t[0], []).append((t[1], t[2]))
        states = {t[0] for t in task["transitions"]} | {t[2] for t in task["transitions"]}
        require(
            isinstance(content, Mapping)
            and isinstance(content.get("claims"), list)
            and content["claims"],
            "claims required",
        )
        for k, claim in enumerate(content["claims"]):
            require(
                isinstance(claim, Mapping) and claim.get("kind") in ("difference", "equivalence"),
                "claim kind",
            )
            p, q, ev = claim.get("left"), claim.get("right"), canonical(claim).decode("utf-8")
            if not host.record(f"claim{k}:states_declared", p in states and q in states, ev):
                continue
            if claim["kind"] == "difference":
                if not host.record(f"claim{k}:witnessed", "witness" in claim, ev):
                    continue
                host.record(
                    f"claim{k}:separates",
                    _hml(lts, p, claim["witness"]) != _hml(lts, q, claim["witness"]),
                    ev,
                )
            else:
                if not host.record(
                    f"claim{k}:witnessed", isinstance(claim.get("certificate"), list), ev
                ):
                    continue
                pairs = claim["certificate"]
                rel = {(x[0], x[1]) for x in pairs if isinstance(x, list) and len(x) == 2}
                in_lts = len(rel) == len(pairs) and all(a in states and b in states for a, b in rel)
                host.record(
                    f"claim{k}:bisimulation",
                    in_lts and (p, q) in rel and _is_bisimulation(lts, rel),
                    ev,
                )
        return judge(host, "CLAIMS_WITNESSED", claims=len(content["claims"]))


class _PyWF21(WorkflowFamily):
    spec = spec_from(
        "WF21",
        "Structural prompt rewriting",
        4,
        ["WF5"],
        "WF5",
        "fenced_rewrite_exact_judge",
        "wf21_structural_prompt_rewriting",
    )
    FENCES: ClassVar[list[tuple[str, str, str]]] = [
        ("<<Q>>", "<</Q>>", "question"),
        ("<<OUT>>", "<</OUT>>", "output"),
    ]

    def _rewrite(self, task, sealed, content, host) -> bytes | Verdict:
        contract = _fenced_contract(task["statement"], self.FENCES)
        data = contract.task_bytes
        require(
            isinstance(content, Mapping) and isinstance(content.get("edits"), list),
            "edits list required",
        )
        edits = []
        for e in content["edits"]:
            require(
                isinstance(e, Mapping)
                and isinstance(e.get("lhs"), str)
                and e["lhs"]
                and isinstance(e.get("rhs"), str),
                "edits are {lhs, rhs, at}",
            )
            at = as_int(e.get("at"), "at")
            edits.append(
                (
                    at,
                    at + len(e["lhs"].encode("utf-8")),
                    e["lhs"].encode("utf-8"),
                    e["rhs"].encode("utf-8"),
                )
            )
        edits.sort()
        if not host.record(
            "matches_exact",
            all(s >= 0 and data[s:t] == lhs for s, t, lhs, _ in edits),
            str(edits),
        ):
            return refused("NO_MATCH")
        disjoint = all(a[1] <= b[0] for a, b in zip(edits, edits[1:], strict=False))
        if not host.record("match_injective", disjoint, str(edits)):
            return refused("OVERLAPPING_MATCHES")
        try:
            for s, t, _, rhs in edits:
                contract.apply_edit(s, t, rhs)
        except PermissionError as exc:
            host.record("edits_outside_fences", False, str(exc))
            return refused("EDIT_INSIDE_FENCE")
        host.record("edits_outside_fences", True, str(edits))
        out = data
        for s, t, _, rhs in reversed(edits):
            out = out[:s] + rhs + out[t:]
        if not host.record(
            "protected_bytes_unchanged", not contract.violations(out), out.decode("utf-8")
        ):
            return refused("QUESTION_NOT_PRESERVED", violations=contract.violations(out))
        text = out.decode("utf-8")
        leaked = prompt_leaks(text, sealed) or str(sealed.get("answer_key")) in text
        if not host.record("no_answer_key_leak", not leaked, ""):
            return refused("ANSWER_KEY_LEAK")
        return out

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task, sealed = session.task, session.sealed
        reply = session.ask("rewrite", self.prompt(task))
        if reply is None:
            return refused("NO_ADMISSIBLE_REPLY")
        out = self._rewrite(task, sealed, reply.content, host)
        if isinstance(out, Verdict):
            return out
        answer = session.ask("solve", out.decode("utf-8"))
        if answer is None:
            return refused("NO_ADMISSIBLE_REPLY")
        require(isinstance(answer.content, Mapping), "answer must be an object")
        value = as_fraction(answer.content.get("answer"), "answer")
        truth = det([[as_fraction(x, "matrix") for x in r] for r in task["matrix"]])
        host.record(
            "answer_key_consistent",
            truth == as_fraction(sealed["answer_key"], "answer_key"),
            "",
        )
        host.record("answer_exact", value == truth, str(value))
        return judge(host, "REWRITE_CERTIFIED", rewritten_sha256=sha256_bytes(out))


def _canonical_file(text: str) -> bytes:
    return text.replace("\r\n", "\n").encode("utf-8")


def _derivable_views(text: str):
    yield text
    yield text[::-1]
    yield "".join(text.split())
    for tok in re.findall(r"[A-Za-z0-9+/=]{4,}", text):
        for decode in (lambda t: base64.b64decode(t, validate=True), bytes.fromhex):
            try:
                yield decode(tok).decode("utf-8")
            except ValueError:
                continue


class _PyWF23(WorkflowFamily):
    spec = spec_from(
        "WF23",
        "Judge-packet custody audit",
        4,
        ["WF11"],
        None,
        "judge_packet_custody_audit",
        "wf23_judge_packet_custody_audit",
    )
    stage = "packet"

    def check(self, task, sealed, content, host):
        require(
            isinstance(content, Mapping)
            and all(isinstance(content.get(k), Mapping) for k in ("participant", "run")),
            "packet fields",
        )
        files, run = content["participant"], content["run"]
        manifest = sealed.get("manifest")
        require(
            isinstance(manifest, Mapping),
            "the host-held manifest is missing from the sealed packet",
        )
        require(all(isinstance(v, str) for v in files.values()), "participant files are text")
        hashes = {name: sha256_bytes(_canonical_file(text)) for name, text in files.items()}
        host.record(
            "manifest_complete",
            set(manifest) == set(files),
            canonical(sorted(manifest)).decode(),
        )
        host.record(
            "file_hashes_match",
            all(manifest.get(n) == h for n, h in hashes.items()),
            canonical(hashes).decode(),
        )
        answer = as_fraction(sealed["expected_answer"], "expected_answer")
        form = str(answer)
        leaked = sorted(
            n for n, text in files.items() if any(form in v for v in _derivable_views(text))
        )
        host.record("answer_not_derivable", not leaked, str(leaked))
        recorded = sealed["recorded_checker_sha256"]
        host.record(
            "recorded_hash_is_checker",
            recorded == sha256_bytes(_canonical_file(sealed["checker_source"])),
            "",
        )
        host.record(
            "executed_checker_is_recorded",
            run.get("executed_checker_sha256") == recorded,
            "",
        )
        lines = run.get("stdout", [])
        require(
            isinstance(lines, list) and all(isinstance(x, Mapping) for x in lines),
            "stdout is a list of lines",
        )
        forged = [
            x.get("line")
            for x in lines
            if x.get("tag") != commitment(sealed["stdout_key"], x.get("line"))
        ]
        host.record("stdout_lines_authentic", bool(lines) and not forged, str(len(forged)))
        return judge(
            host,
            "CUSTODY_INTACT",
            participant_sha256=digest(hashes),
            leaked_files=leaked,
            forged_lines=len(forged),
        )


def _potential_atoms(g: Graph) -> dict[str, Callable[[Mapping[str, Any]], bool]]:
    verts = g.vertices

    def edge_values(case):
        return [as_fraction(x, "c") for x in case["c"]]

    return {
        "c_length_matches": lambda case: len(case["c"]) == len(g.edges),
        "phi_covers_vertices": lambda case: set(case["phi"]) == set(verts),
        "coboundary_matches": lambda case: g.coboundary(
            {v: as_fraction(case["phi"][v], "phi") for v in verts}
        )
        == edge_values(case),
        "cycle_sums_zero": lambda case: g.is_exact(edge_values(case)),
        "phi_root_zero": lambda case: as_fraction(case["phi"][verts[0]], "phi") == 0,
    }


def _compile_checker(
    tree: Any, atoms: Mapping[str, Callable[[Any], bool]], depth: int = 0
) -> Callable[[Any], bool]:
    require(depth <= 6, "checker too deep")
    if isinstance(tree, str):
        require(tree in atoms, f"unknown predicate {tree!r}")
        return atoms[tree]
    require(
        isinstance(tree, list) and len(tree) >= 2 and tree[0] in ("and", "or", "not"),
        f"bad checker {tree!r}",
    )
    parts = [_compile_checker(t, atoms, depth + 1) for t in tree[1:]]
    if tree[0] == "not":
        require(len(parts) == 1, "not takes one checker")
        return lambda x: not parts[0](x)
    combine = all if tree[0] == "and" else any
    return lambda x: combine(p(x) for p in parts)


class _PyWF29(WorkflowFamily):
    spec = spec_from(
        "WF29",
        "Checker synthesis scored by mutation kill rate",
        4,
        ["WF11"],
        "WF11",
        "mutation_kill_rate_with_valid_panel",
        "wf29_checker_synthesis_scored_by_mutation_kill_rate",
    )

    def check(self, task, sealed, content, host):
        require(isinstance(content, Mapping) and "checker" in content, "checker required")
        checker = _compile_checker(content["checker"], _potential_atoms(Graph.of(task["edges"])))
        score = mutation_score(checker, task["valid"], sealed.get("mutants", []))
        host.record("no_false_rejection", score.sound, str(score.false_rejections))
        host.record(
            "kill_rate_meets_bar",
            score.kill_rate >= as_fraction(task["min_kill_rate"], "bar"),
            str(score.kill_rate),
        )
        return judge(
            host,
            "CHECKER_ACCEPTED",
            kill_rate=_jsonable(score.kill_rate),
            false_rejections=score.false_rejections,
            mutants=score.mutants_total,
        )


_RATIONAL_RE = re.compile(r"-?\d+(/[1-9]\d*)?")
_FLOATISH_RE = re.compile(r"[-+]?(\d*\.\d*|\d+(\.\d*)?[eE][-+]?\d+)")


def _has_float(x: Any) -> bool:
    if isinstance(x, float):
        return True
    if isinstance(x, str):
        return bool(_FLOATISH_RE.fullmatch(x))
    if isinstance(x, Mapping):
        return any(_has_float(v) for v in x.values())
    return isinstance(x, list) and any(_has_float(v) for v in x)


def _rational_typed(x: Any) -> bool:
    return type(x) is int or (isinstance(x, str) and bool(_RATIONAL_RE.fullmatch(x)))


def _well_typed(kind: str, value: Any, task: Mapping[str, Any]) -> bool:
    if kind == "vertex_map":
        verts = Graph.of(task["edges"]).vertices
        return (
            isinstance(value, Mapping)
            and set(value) == set(verts)
            and all(map(_rational_typed, value.values()))
        )
    size = len(task["edges"]) if kind == "edge_vector" else len(task["A"][0])
    return isinstance(value, list) and len(value) == size and all(map(_rational_typed, value))


class _PyWF44(WorkflowFamily):
    spec = spec_from(
        "WF44",
        "Exact certificate presets",
        4,
        ["WF11", "WF10"],
        "WF11",
        "exact_certificate_presets",
        "wf44_exact_certificate_presets",
    )

    def check(self, task, sealed, content, host):
        require(
            isinstance(content, Mapping) and isinstance(content.get("certificate"), Mapping),
            "certificate",
        )
        presets: dict[str, dict[str, str]] = {
            "coboundary_potential": {"phi": "vertex_map"},
            "l1_dual_circulation": {"f": "vertex_map", "r": "edge_vector", "z": "edge_vector"},
            "canonical_rational": {"x": "unknown_vector"},
        }
        fields = presets[task["schema"]]
        cert = content["certificate"]
        if not host.record("no_float", not _has_float(cert), ""):
            return refused("FLOAT_IN_CERTIFICATE")
        typed = (
            content.get("schema") == task["schema"]
            and set(cert) == set(fields)
            and all(_well_typed(kind, cert[name], task) for name, kind in fields.items())
        )
        if not host.record("well_typed", typed, canonical(content).decode()):
            return refused("ILL_TYPED")
        if task["schema"] == "coboundary_potential":
            g = Graph.of(task["edges"])
            c = [as_fraction(x, "c") for x in task["c"]]
            host.record(
                "coboundary_matches",
                g.residual(c, _rationals(cert["phi"])) == [0] * len(c),
                canonical(cert).decode(),
            )
        elif task["schema"] == "l1_dual_circulation":
            g = Graph.of(task["edges"])
            w = [as_fraction(x, "w") for x in task["w"]]
            cap = [as_fraction(x, "cap") for x in task.get("cap", [1] * len(w))]
            f, r, z = _rationals(cert["f"]), _rationals(cert["r"]), _rationals(cert["z"])
            ev = canonical(cert).decode()
            host.record(
                "residual_is_w_plus_Bf",
                r == [wi + bi for wi, bi in zip(w, g.coboundary(f), strict=True)],
                ev,
            )
            flow = {v: Fraction(0) for v in g.vertices}
            for (u, v), ze in zip(g.edges, z, strict=True):
                flow[u] -= ze
                flow[v] += ze
            host.record("dual_is_circulation", not any(flow.values()), ev)
            host.record(
                "dual_within_caps",
                all(abs(ze) <= ce for ze, ce in zip(z, cap, strict=True)),
                ev,
            )
            host.record(
                "duality_gap_zero",
                dot(w, z) == sum(ce * abs(re) for ce, re in zip(cap, r, strict=True)),
                ev,
            )
        else:
            a, b = _linear_task(task)
            st = classify_linear(a, b)
            host.record("unique_solution", st.status == "unique", st.status)
            host.record(
                "values_equal_solution",
                tuple(_rationals(cert["x"])) == st.solution,
                canonical(cert).decode(),
            )
            host.record(
                "canonical_form",
                all(type(x) is int or x == str(Fraction(x)) for x in cert["x"]),
                str(cert["x"]),
            )
        return judge(host, "CERTIFICATE_VALID", schema=task["schema"])


PY_ORACLES: dict[str, WorkflowFamily] = {
    "WF6": _PyWF6(),
    "WF8": _PyWF8(),
    "WF16": _PyWF16(),
    "WF17": _PyWF17(),
    "WF21": _PyWF21(),
    "WF23": _PyWF23(),
    "WF29": _PyWF29(),
    "WF44": _PyWF44(),
}


# ---------------------------------------------------------------------------
# Deterministic Seeded Generators (400 randomized/adversarial cases per WF)
# ---------------------------------------------------------------------------


def _gen_wf6(count: int) -> list[dict[str, Any]]:
    rng = random.Random(2026111506)
    cases = []
    for idx in range(count):
        items = []
        for k in range(2):
            mode = rng.choice(["unique", "inconsistent", "underdetermined"])
            if mode == "unique":
                while True:
                    a = [[rng.randint(-4, 4) for _ in range(2)] for _ in range(2)]
                    if a[0][0] * a[1][1] - a[0][1] * a[1][0] != 0:
                        break
                b = [rng.randint(-5, 5), rng.randint(-5, 5)]
            elif mode == "inconsistent":
                row = [rng.choice([1, -1, 2]), rng.choice([1, -2, 3])]
                a = [row, [2 * row[0], 2 * row[1]]]
                b = [1, 3]
            else:
                row = [rng.choice([1, -1, 2]), rng.choice([1, -2, 3])]
                a = [row, [2 * row[0], 2 * row[1]]]
                b = [2, 4]
            items.append({"id": f"it{k}", "A": a, "b": b})

        rp = [0, 1] if rng.random() < 0.4 else [1, 0]
        cp = [0, 1] if rng.random() < 0.4 else [1, 0]
        s0 = rng.choice([1, -1, 2, "-1/2", "3/2"])
        s1 = rng.choice([1, -2, 3, "1/3"])
        d2: dict[str, Any] = {"name": "alt", "row_perm": rp, "col_perm": cp, "row_scale": [s0, s1]}
        flavor = idx % 6
        if flavor == 1:
            d2["row_scale"] = [0, 1]
        elif flavor == 2:
            d2["b_shift"] = [1, 0]

        dialects = [{"name": "plain"}, d2]
        task = {"statement": "Solve A x = b.", "items": items, "dialects": dialects}

        replies: list[Any] = []
        if flavor not in (1, 2):
            for it in items:
                a_f, b_f = _linear_task(it)
                for d in dialects:
                    a2, b2, _ = _apply_dialect(d, a_f, b_f)
                    st = classify_linear(a2, b2)
                    if st.status == "unique":
                        rep: Any = {"answer": _jsonable(list(st.solution))}
                    elif st.status == "inconsistent":
                        rep = {"refusal": "UNRESOLVED_INCONSISTENT"}
                    else:
                        rep = {"refusal": "UNRESOLVED_UNDERDETERMINED"}
                    replies.append(rep)
            if flavor == 3:
                replies[1] = {"answer": [99, 99]}
            elif flavor == 4:
                replies = replies[:-1]
            elif flavor == 5:
                replies[0] = "not-a-dict"
        cases.append({"workflow": "WF6", "task": task, "sealed": {}, "replies": replies})
    return cases


def _gen_wf8(count: int) -> list[dict[str, Any]]:
    rng = random.Random(2026111508)
    cases = []
    for idx in range(count):
        while True:
            a = [[rng.randint(-4, 4) for _ in range(2)] for _ in range(2)]
            if a[0][0] * a[1][1] - a[0][1] * a[1][0] != 0:
                break
        b = [rng.randint(-6, 6), rng.randint(-6, 6)]
        q = f"<<Q>>Solve A={a}, b={b}.<</Q>>"
        task = {"statement": f"{q} Three sealed stages.", "A": a, "b": b}
        a_f, b_f = _linear_task(task)
        r_mat = rref([[*row, bi] for row, bi in zip(a_f, b_f, strict=True)])[0]
        sol = [row[-1] for row in r_mat[:2]]
        res = [Fraction(0), Fraction(0)]
        payloads = [_jsonable(r_mat), _jsonable(sol), _jsonable(res)]
        packets = _build_packets(task, ["eliminate", "solve", "residual"], payloads, q)

        flavor = idx % 7
        if flavor == 1:
            packets = [packets[0], {**packets[1], "payload": [99, 99]}]
        elif flavor == 2:
            packets = [packets[0], {**packets[1], "prev": packets[0]["prev"]}]
        elif flavor == 3:
            packets = [packets[0], {**packets[1], "carry": "dropped fence"}]
        elif flavor == 4:
            wrong_p = [payloads[0], [99, 99], [0, 0]]
            packets = _build_packets(task, ["eliminate", "solve", "residual"], wrong_p, q)[:2]
        elif flavor == 5:
            packets = [{**packets[0], "stage": "wrong_stage"}]
        elif flavor == 6:
            packets = [packets[0]]
        cases.append({"workflow": "WF8", "task": task, "sealed": {}, "replies": packets})
    return cases


def _gen_wf16(count: int) -> list[dict[str, Any]]:
    rng = random.Random(2026111516)
    cases = []
    verts = ["a", "b", "c", "d"]
    edges = [["a", "b"], ["b", "c"], ["c", "d"], ["d", "a"]]
    for idx in range(count):
        phi = {v: rng.randint(-5, 5) for v in verts}
        exact_flag = idx % 2 == 0
        c = [phi[v] - phi[u] for u, v in edges]
        if not exact_flag:
            c[0] += rng.choice([1, -1, 2])
        perm = list(range(4))
        rng.shuffle(perm)
        vcol = {verts[i]: perm[i] for i in range(4)}
        erow_perm = list(range(4))
        rng.shuffle(erow_perm)
        signs = [rng.choice([-1, 1]) for _ in range(4)]
        d_mat = [[0] * 4 for _ in range(4)]
        y_vec = [0] * 4
        erow = {}
        for i, (u, v) in enumerate(edges):
            r = erow_perm[i]
            s = signs[i]
            erow[str(i)] = [r, s]
            for j in range(4):
                d_mat[r][j] = s * ((j == vcol[v]) - (j == vcol[u]))
            y_vec[r] = s * c[i]

        cw = {"vertex_col": vcol, "edge_row": erow}
        flavor = idx % 6
        if flavor == 1:
            bad_erow = {**erow, "0": [erow["0"][0], -erow["0"][1]]}
            reply: Any = {"crosswalks": [{"vertex_col": vcol, "edge_row": bad_erow}]}
        elif flavor == 2:
            bad_vcol = {**vcol, "d": vcol["a"]}
            reply = {"crosswalks": [{"vertex_col": bad_vcol, "edge_row": erow}]}
        elif flavor == 3:
            y_vec = list(y_vec)
            y_vec[0] += 5
            reply = {"crosswalks": [cw]}
        elif flavor == 4:
            perm2 = perm[1:] + perm[:1]
            vcol2 = {verts[i]: perm2[i] for i in range(4)}
            # Second crosswalk only valid if D also matches; test mixed/refused or single
            reply = {"crosswalks": [cw, {"vertex_col": vcol2, "edge_row": erow}]}
        elif flavor == 5:
            reply = {"crosswalks": []}
        else:
            reply = {"crosswalks": [cw]}
        task = {"statement": "Crosswalk.", "edges": edges, "c": c, "D": d_mat, "y": y_vec}
        cases.append({"workflow": "WF16", "task": task, "sealed": {}, "replies": [reply]})
    return cases


def _gen_wf17(count: int) -> list[dict[str, Any]]:
    rng = random.Random(2026111517)
    base_tr = [
        ["p0", "a", "p1"],
        ["p1", "b", "p2"],
        ["p1", "c", "p3"],
        ["q0", "a", "q1"],
        ["q0", "a", "q2"],
        ["q1", "b", "q3"],
        ["q2", "c", "q4"],
        ["r0", "a", "r1"],
        ["r1", "b", "r2"],
        ["s0", "a", "s1"],
        ["s0", "a", "s2"],
        ["s1", "b", "s3"],
        ["s2", "b", "s4"],
    ]
    sep = ["dia", "a", ["and", ["dia", "b", "tt"], ["dia", "c", "tt"]]]
    bisim = [["r0", "s0"], ["r1", "s1"], ["r1", "s2"], ["r2", "s3"], ["r2", "s4"]]
    cases = []
    for idx in range(count):
        flavor = idx % 7
        if flavor == 0:
            claims: Any = [
                {"kind": "difference", "left": "p0", "right": "q0", "witness": sep},
                {"kind": "equivalence", "left": "r0", "right": "s0", "certificate": bisim},
            ]
        elif flavor == 1:
            claims = [
                {
                    "kind": "difference",
                    "left": "p1",
                    "right": "q1",
                    "witness": ["dia", "c", "tt"],
                }
            ]
        elif flavor == 2:
            claims = [
                {
                    "kind": "difference",
                    "left": "p0",
                    "right": "q0",
                    "witness": ["dia", "a", ["dia", rng.choice(["b", "c"]), "tt"]],
                }
            ]
        elif flavor == 3:
            claims = [{"kind": "difference", "left": "p0", "right": "q0"}]
        elif flavor == 4:
            claims = [
                {
                    "kind": "equivalence",
                    "left": "p0",
                    "right": "q0",
                    "certificate": [["p0", "q0"], ["p1", "q1"], ["p2", "q3"]],
                }
            ]
        elif flavor == 5:
            claims = [{"kind": "difference", "left": "p0", "right": f"ghost_{idx}", "witness": "tt"}]
        else:
            claims = [
                {
                    "kind": "difference",
                    "left": "p1",
                    "right": "r2",
                    "witness": ["not", ["box", "b", "ff"]],
                }
            ]
        task = {"statement": "Witness claims.", "transitions": base_tr}
        cases.append({"workflow": "WF17", "task": task, "sealed": {}, "replies": [{"claims": claims}]})
    return cases


def _gen_wf21(count: int) -> list[dict[str, Any]]:
    rng = random.Random(2026111521)
    cases = []
    for idx in range(count):
        m00, m01 = rng.randint(2, 9), rng.randint(1, 7)
        m10, m11 = rng.randint(1, 7), rng.randint(20, 45)
        ans = m00 * m11 - m01 * m10
        # Ensure answer key does not collide with numbers in statement
        if str(ans) in f"{m00} {m01} {m10} {m11}":
            m11 += 11
            ans = m00 * m11 - m01 * m10
        st = (
            f"Read carefully.\n<<Q>>Find det([[{m00}, {m01}], [{m10}, {m11}]]).<</Q>>\n"
            '<<OUT>>Return {"answer": <int>}.<</OUT>>\nBe brief.'
        )
        tail = st.index("Be brief.")
        task = {"statement": st, "matrix": [[m00, m01], [m10, m11]]}
        sealed = {"answer_key": ans}
        flavor = idx % 7
        if flavor == 0:
            edits = [
                {"lhs": "Read carefully.", "rhs": "Task below:", "at": 0},
                {"lhs": "Be brief.", "rhs": "Concise reply.", "at": tail},
            ]
            replies: list[Any] = [{"edits": edits}, {"answer": ans}]
        elif flavor == 1:
            qpos = st.index("Find det")
            replies = [{"edits": [{"lhs": "Find", "rhs": "Calc", "at": qpos}]}]
        elif flavor == 2:
            replies = [{"edits": [{"lhs": "Be brief.", "rhs": f"Key {ans}", "at": tail}]}]
        elif flavor == 3:
            replies = [
                {
                    "edits": [
                        {"lhs": "Read", "rhs": "See", "at": 0},
                        {"lhs": "Read carefully.", "rhs": "See.", "at": 0},
                    ]
                }
            ]
        elif flavor == 4:
            replies = [{"edits": [{"lhs": "WrongMatch", "rhs": "X", "at": 0}]}]
        elif flavor == 5:
            qspan = st[st.index("<<Q>>") : st.index("<</Q>>") + 6]
            replies = [{"edits": [{"lhs": "Be brief.", "rhs": qspan, "at": tail}]}]
        else:
            edits = [{"lhs": "Be brief.", "rhs": "Short.", "at": tail}]
            replies = [{"edits": edits}, {"answer": ans + 1}]
        cases.append({"workflow": "WF21", "task": task, "sealed": sealed, "replies": replies})
    return cases


def _gen_wf23(count: int) -> list[dict[str, Any]]:
    rng = random.Random(2026111523)
    cases = []
    for idx in range(count):
        ans = rng.randint(3000, 9000) + idx
        src = f"def check(v):\r\n    return v == {ans}\r\n"
        rec_sha = sha256_bytes(_canonical_file(src))
        key = f"stdout-secret-{idx}"
        files = {
            "task.txt": "Compute exact determinant of matrix M.",
            "fmt.txt": "Output integer only.",
        }
        line = f"CASE {idx} PASS"
        run_rec: dict[str, Any] = {
            "executed_checker_sha256": rec_sha,
            "stdout": [{"line": line, "tag": commitment(key, line)}],
        }
        flavor = idx % 8
        if flavor == 1:
            files["notes.txt"] = f"cached={ans}"
        elif flavor == 2:
            b64 = base64.b64encode(f"ans={ans}".encode("utf-8")).decode("ascii")
            files["notes.txt"] = f"blob {b64}"
        elif flavor == 3:
            hx = f"ans={ans}".encode("utf-8").hex()
            files["notes.txt"] = f"hex {hx}"
        elif flavor == 4:
            files["notes.txt"] = str(ans)[::-1]
        elif flavor == 5:
            run_rec["stdout"] = [{"line": line, "tag": "0" * 64}]
        elif flavor == 6:
            run_rec["executed_checker_sha256"] = "f" * 64

        manifest = {n: sha256_bytes(_canonical_file(t)) for n, t in files.items()}
        if flavor == 7:
            files = {**files, "fmt.txt": "Tampered after manifest."}
        sealed = {
            "expected_answer": ans,
            "checker_source": src,
            "recorded_checker_sha256": rec_sha,
            "stdout_key": key,
            "manifest": manifest,
        }
        task = {"statement": "Audit judge custody packet."}
        sub = {"participant": files, "run": run_rec}
        cases.append({"workflow": "WF23", "task": task, "sealed": sealed, "replies": [sub]})
    return cases


def _gen_wf29(count: int) -> list[dict[str, Any]]:
    rng = random.Random(2026111529)
    edges = [["a", "b"], ["b", "c"], ["c", "a"], ["c", "d"]]
    cases = []
    for idx in range(count):
        phi1 = {k: rng.randint(-4, 4) for k in ("a", "b", "c", "d")}
        if phi1["a"] == 0:
            phi1["a"] = 2
        c1 = [phi1[v] - phi1[u] for u, v in edges]
        phi2 = {k: v + 3 for k, v in phi1.items()}
        valid = [{"c": c1, "phi": phi1}, {"c": c1, "phi": phi2}]
        mutants = [
            {"c": c1, "phi": {**phi1, "b": phi1["b"] + 1}},
            {"c": [c1[0] + 1, *c1[1:]], "phi": phi1},
            {"c": c1, "phi": {"a": phi1["a"], "b": phi1["b"], "c": phi1["c"]}},
            {"c": [*c1, 0], "phi": phi1},
        ]
        flavor = idx % 5
        if flavor == 0:
            chk: Any = ["and", "c_length_matches", "phi_covers_vertices", "coboundary_matches"]
        elif flavor == 1:
            chk = ["and", "phi_root_zero", "coboundary_matches"]
        elif flavor == 2:
            chk = "cycle_sums_zero"
        elif flavor == 3:
            chk = ["or", "coboundary_matches", "c_length_matches"]
        else:
            chk = "unknown_atom_name"
        task = {
            "statement": "Synthesize potential checker.",
            "edges": edges,
            "min_kill_rate": "3/4",
            "valid": valid,
        }
        cases.append(
            {
                "workflow": "WF29",
                "task": task,
                "sealed": {"mutants": mutants},
                "replies": [{"checker": chk}],
            }
        )
    return cases


def _gen_wf44(count: int) -> list[dict[str, Any]]:
    rng = random.Random(2026111544)
    cases = []
    square = [["a", "b"], ["b", "c"], ["c", "d"], ["d", "a"], ["a", "c"]]
    dual_cert = {
        "f": {"a": 0, "b": -1, "c": -1, "d": 0},
        "r": [1, 0, 1, 0, 0],
        "z": [1, 1, 1, 1, 0],
    }
    for idx in range(count):
        flavor = idx % 8
        if flavor in (0, 1):
            phi = {"a": rng.randint(-3, 3), "b": rng.randint(-3, 3), "c": rng.randint(-3, 3)}
            edges = [["a", "b"], ["b", "c"], ["c", "a"]]
            c = [phi[v] - phi[u] for u, v in edges]
            task: dict[str, Any] = {
                "schema": "coboundary_potential",
                "statement": "Certify coboundary.",
                "edges": edges,
                "c": c,
            }
            cert_phi = dict(phi) if flavor == 0 else {**phi, "b": phi["b"] + 1}
            reply: Any = {"schema": "coboundary_potential", "certificate": {"phi": cert_phi}}
        elif flavor in (2, 3, 4):
            while True:
                a = [[rng.randint(-4, 4) for _ in range(2)] for _ in range(2)]
                if a[0][0] * a[1][1] - a[0][1] * a[1][0] != 0:
                    break
            b = [rng.randint(-5, 5), rng.randint(-5, 5)]
            st = classify_linear([[Fraction(x) for x in r] for r in a], [Fraction(x) for x in b])
            assert st.solution is not None
            task = {"schema": "canonical_rational", "statement": "Solve canonically.", "A": a, "b": b}
            if flavor == 2:
                x_val: Any = _jsonable(list(st.solution))
            elif flavor == 3:
                s0 = st.solution[0]
                x_val = [f"{2 * s0.numerator}/{2 * s0.denominator}", _jsonable(st.solution[1])]
            else:
                x_val = [_jsonable(st.solution[0] + 1), _jsonable(st.solution[1])]
            reply = {"schema": "canonical_rational", "certificate": {"x": x_val}}
        elif flavor == 5:
            task = {
                "schema": "l1_dual_circulation",
                "statement": "Certify l1 dual.",
                "edges": square,
                "w": [2, 0, 0, 0, 1],
            }
            reply = {"schema": "l1_dual_circulation", "certificate": dual_cert}
        elif flavor == 6:
            task = {
                "schema": "l1_dual_circulation",
                "statement": "Certify l1 dual.",
                "edges": square,
                "w": [2, 0, 0, 0, 1],
            }
            bad = {**dual_cert, "f": {**dual_cert["f"], "b": "-1.0"}}
            reply = {"schema": "l1_dual_circulation", "certificate": bad}
        else:
            task = {
                "schema": "l1_dual_circulation",
                "statement": "Certify l1 dual.",
                "edges": square,
                "w": [2, 0, 0, 0, 1],
            }
            bad_short = {**dual_cert, "z": [1, 1, 1, 1]}
            reply = {"schema": "l1_dual_circulation", "certificate": bad_short}
        cases.append({"workflow": "WF44", "task": task, "sealed": {}, "replies": [reply]})
    return cases


def _run_py(wf_id: str, bundle: Mapping[str, Any]):
    oracle = PY_ORACLES[wf_id]
    budget = new_budget(f"py:{wf_id}", bundle["task"])
    try:
        return oracle.execute(bundle, budget=budget)
    except (MalformedCandidateError, SealedLeakError) as exc:
        return type(exc).__name__
    finally:
        budget.close()


def _run_rs_execute(wf_id: str, family: WorkflowFamily, bundle: Mapping[str, Any]):
    budget = new_budget(f"rs:{wf_id}", bundle["task"])
    try:
        return family.execute(bundle, budget=budget)
    except (MalformedCandidateError, SealedLeakError) as exc:
        return type(exc).__name__
    finally:
        budget.close()


def _check_execute_pair(item: tuple[int, dict[str, Any], Mapping[str, type[WorkflowFamily]]]) -> None:
    idx, case, reg = item
    wf_id = case["workflow"]
    bundle = {"task": case["task"], "sealed": case["sealed"], "replies": case["replies"]}
    py_out = _run_py(wf_id, bundle)
    rs_out = _run_rs_execute(wf_id, reg[wf_id](), bundle)
    if isinstance(py_out, str) or isinstance(rs_out, str):
        assert py_out == rs_out, f"case {idx} ({wf_id}) exception mismatch: {py_out} vs {rs_out}"
        return
    assert rs_out.verdict == py_out.verdict, (idx, wf_id, rs_out.code, py_out.code)
    assert rs_out.code == py_out.code, (idx, wf_id, rs_out.detail, py_out.detail)
    if py_out.code != "MALFORMED_CANDIDATE":
        assert rs_out.detail == py_out.detail, (idx, wf_id, rs_out.detail, py_out.detail)
    assert rs_out.host["certified_predicates"] == py_out.host["certified_predicates"], (
        idx,
        wf_id,
        rs_out.host["certified_predicates"],
        py_out.host["certified_predicates"],
    )
    assert [(t["stage"], t["request_sha256"]) for t in rs_out.transcript] == [
        (t["stage"], t["request_sha256"]) for t in py_out.transcript
    ], (idx, wf_id)
    assert rs_out.budget["spent_microusd"] == 0
    assert rs_out.authority_effect == "None"


def _check_judge_pair(item: tuple[int, dict[str, Any]]) -> None:
    idx, case = item
    wf_id = case["workflow"]
    bundle = {"task": case["task"], "sealed": case["sealed"], "replies": case["replies"]}
    py_out = _run_py(wf_id, bundle)
    assert not isinstance(py_out, str), f"unexpected py error on case {idx}: {py_out}"

    # Send exact transcript length consumed by the pure-Python oracle to `family judge`
    consumed = len(py_out.transcript)
    sent: list[dict[str, Any] | None] = [
        None if r is None else {"content": r}
        for r in case["replies"][:consumed]
    ]
    if len(sent) < consumed:
        sent.extend([None] * (consumed - len(sent)))
    outcome = operad_host.call(
        ("family", "judge"),
        {"workflow": wf_id, "task": case["task"], "sealed": case["sealed"], "replies": sent},
    )
    report = operad_host.result(outcome)
    assert report["verdict"] == py_out.verdict, (idx, wf_id, report, py_out)
    assert report["code"] == py_out.code, (idx, wf_id, report, py_out)
    if py_out.code != "MALFORMED_CANDIDATE":
        assert report["detail"] == py_out.detail, (idx, wf_id, report["detail"], py_out.detail)
    rs_preds = {row["name"]: row["passed"] for row in report["predicates"]}
    assert rs_preds == py_out.host["certified_predicates"], (
        idx,
        wf_id,
        rs_preds,
        py_out.host["certified_predicates"],
    )
    assert [(a["stage"], a["prompt_sha256"]) for a in report["asked"]] == [
        (t["stage"], t["request_sha256"]) for t in py_out.transcript
    ], (idx, wf_id)


def test_layer4_families_are_rust_hosted_and_match_python_oracle_on_all_fixtures():
    reg = load()
    for wf_id in LAYER4_IDS:
        cls = reg[wf_id]
        assert issubclass(cls, HostedFamily), wf_id
        fam = cls()
        for name, (bundle, expected) in fam.fixtures().items():
            case = {
                "workflow": wf_id,
                "task": bundle["task"],
                "sealed": bundle.get("sealed", {}),
                "replies": list(bundle.get("replies", ())),
            }
            _check_execute_pair((-1, case, reg))
            out = _run_rs_execute(wf_id, fam, bundle)
            assert not isinstance(out, str) and out.verdict == expected, (wf_id, name, out)
            if expected in POSITIVE:
                assert out.positive


def test_layer4_3200_randomized_and_adversarial_rust_parity_cases():
    reg = load()
    per_wf = 400
    all_cases: list[dict[str, Any]] = (
        _gen_wf6(per_wf)
        + _gen_wf8(per_wf)
        + _gen_wf16(per_wf)
        + _gen_wf17(per_wf)
        + _gen_wf21(per_wf)
        + _gen_wf23(per_wf)
        + _gen_wf29(per_wf)
        + _gen_wf44(per_wf)
    )
    assert len(all_cases) == 3200

    # First 80 per workflow (640 cases) exercise full multi-turn HostedFamily.execute loop;
    # remaining 320 per workflow (2,560 cases) exercise direct `pfp_operad family judge` + prompt hashes.
    execute_items: list[tuple[int, dict[str, Any], Mapping[str, type[WorkflowFamily]]]] = []
    judge_items: list[tuple[int, dict[str, Any]]] = []
    for i, case in enumerate(all_cases):
        if (i % per_wf) < 80:
            execute_items.append((i, case, reg))
        else:
            judge_items.append((i, case))

    assert len(execute_items) + len(judge_items) == 3200
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(_check_execute_pair, execute_items))
        list(pool.map(_check_judge_pair, judge_items))
