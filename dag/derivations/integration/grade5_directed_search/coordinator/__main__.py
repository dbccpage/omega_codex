"""CLI for a local research coordinator. Use --help for state and evidence inputs."""

import argparse
import hashlib
import json
import re
import sqlite3
import sys
import time
from contextlib import closing, nullcontext
from decimal import Decimal
from pathlib import Path

from . import providers
from .consult import consult
from .packet import GRAPH, digest, encode, get_graph
from .runner import finish, run
from .state import (
    RELEASE_GRAPH,
    authoritative_db,
    bind_input,
    exclusive,
    handoff,
    history,
    import_receipt,
    incoming,
    phase,
    used,
    validate_receipt,
)
from .stream_journal import inspect_stream

DEFAULT_INDEX = GRAPH.parent / "../campaign_evidence/index.json"


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--repo",
        type=Path,
        default=Path.cwd(),
        help="Omega Codex checkout (default current directory)",
    )
    p.add_argument(
        "--state-dir",
        type=Path,
        help="private persistent journal/cache, default .cache/grade5_campaign",
    )
    p.add_argument(
        "--env-file", type=Path, help="explicit .ENV path; no shell evaluation"
    )
    sub = p.add_subparsers(dest="action", required=True)
    go = sub.add_parser("run", help="dispatch eligible work and resume saved receipts")
    go.add_argument(
        "--resume", action="store_true", help="continue an existing campaign"
    )
    go.add_argument(
        "--openai-budget-usd",
        type=Decimal,
        required=True,
        help="cumulative OpenAI spending ceiling, including in-flight work",
    )
    go.add_argument(
        "--route",
        action="append",
        choices=tuple(providers.ROUTES),
        help="restrict provider routes; repeat to allow independent challengers",
    )
    go.add_argument("--workers", type=int, default=3, choices=range(1, 9))
    go.add_argument("--max-output-tokens", type=int, default=4096)
    go.add_argument(
        "--minutes",
        type=int,
        default=120,
        help="dispatch and backoff window; drain previously submitted requests",
    )
    go.add_argument(
        "--job",
        action="append",
        default=[],
        help="restrict dispatch to this job; repeat for several",
    )
    go.add_argument(
        "--evidence-index", type=Path, help=f"defaults to {DEFAULT_INDEX} when present"
    )
    sub.add_parser(
        "status", help="list all jobs, their named prerequisites and budget commitments"
    )
    load = sub.add_parser(
        "import-evidence", help="bind a checked index, including during an active run"
    )
    load.add_argument("index", nargs="?", type=Path, help=f"default {DEFAULT_INDEX}")
    view = sub.add_parser(
        "inspect", help="emit a candidate and its receipt metadata for local challenge"
    )
    view.add_argument("attempt", type=int)
    snap = sub.add_parser(
        "checkpoint",
        help="export a coherent SQLite journal, including raw replies and in-flight reservations",
    )
    snap.add_argument(
        "destination", type=Path, help="new journal path on persistent storage"
    )
    move = sub.add_parser(
        "handoff",
        help="atomically move the sole live journal directory on the same shared filesystem",
    )
    move.add_argument("destination", type=Path)
    show = sub.add_parser(
        "versions",
        help="list canonical evidence transitions and historical fingerprints",
    )
    show.add_argument("job")
    ac = sub.add_parser(
        "accept",
        help="import independently checked evidence; never update the derivation DAG",
    )
    ac.add_argument("job")
    ac.add_argument("--artifact", type=Path, required=True)
    ac.add_argument("--receipt", type=Path, required=True)
    bi = sub.add_parser(
        "bind-input",
        help="bind a cross-program input artifact (slot index starts at zero)",
    )
    bi.add_argument("job")
    bi.add_argument("slot", type=int)
    bi.add_argument("--leaf", required=True)
    bi.add_argument("--artifact", type=Path, required=True)
    ask = sub.add_parser(
        "consult",
        help="one explicitly bounded consultation of a checked residual or a measured token-limit stop",
    )
    ask.add_argument("job")
    ask.add_argument("--from-attempt", type=int)
    ask.add_argument("--route", choices=tuple(providers.ROUTES))
    ask.add_argument("--effort", choices=("xhigh", "max"), default="xhigh")
    ask.add_argument("--max-output-tokens", required=True, type=int)
    ask.add_argument("--openai-budget-usd", required=True, type=Decimal)
    ask.add_argument(
        "--evidence-index",
        type=Path,
        help="include this leaf's current checked evidence without rebinding any prior receipts",
    )
    rc = sub.add_parser(
        "recover", help="retrieve an ambiguous OpenAI response by known provider ID"
    )
    rc.add_argument("attempt", type=int)
    rc.add_argument("--response-id", required=True)
    return p


def add_evidence(db, jobs, sha, job, raw, receipt, *, canonical_update=False):
    r = json.loads(receipt)
    allowed = r.get("conditional_for", [])
    if not isinstance(allowed, list) or not all(
        isinstance(k, str) and k in jobs and job in jobs[k]["requires"] for k in allowed
    ):
        raise ValueError("conditional_for may name direct successors only")
    if job not in jobs:
        raise ValueError("unknown evidence job")
    import_receipt(db, job, sha, raw, encode(r), canonical_update=canonical_update)


def index_entries(path, root, selected=None):
    entries = json.loads(path.read_bytes())
    if not isinstance(entries, list):
        raise TypeError("evidence index must be a list")
    base = path.resolve().parent

    def read(name):
        if Path(name).is_absolute():
            raise ValueError("expected relative evidence path")
        # Evidence can point from the index directory to a checked-in proof owner.
        target = (base / name).resolve(strict=True)
        relative = target.relative_to(root.resolve())
        if any(
            p.startswith(".") for p in relative.parts
        ) or target.suffix.lower() not in {
            ".md",
            ".json",
            ".tsv",
            ".txt",
            ".lean",
            ".rs",
            ".agda",
        }:
            raise ValueError("index entries must name repository evidence files")
        if target.stat().st_size > 1024 * 1024:
            raise ValueError("indexed evidence exceeds 1 MiB")
        return target.read_bytes()

    canonical = path.resolve() == (root / DEFAULT_INDEX).resolve()
    strict = canonical or (
        (root / GRAPH).is_file()
        and hashlib.sha256((root / GRAPH).read_bytes()).hexdigest() == RELEASE_GRAPH
    )
    ids = [entry["job"] for entry in entries]
    if len(ids) != len(set(ids)):
        raise ValueError("duplicate evidence job")
    if canonical:
        expected = {
            job["id"]
            for job in json.loads((root / GRAPH).read_bytes())["jobs"]
            if not job["id"].startswith("PFP-")
        }
        if set(ids) != expected:
            raise ValueError(
                "canonical index requires exactly 32 mathematical task IDs"
            )
    checked_support = {}
    claim_hashes = {}
    dag = None
    for entry in entries:
        job = entry["job"]
        if selected and job != selected:
            continue
        raw = entry["receipt"]
        receipt = raw.copy() if isinstance(raw, dict) else json.loads(read(raw))
        support = entry.get("support")
        owed = not job.startswith("PFP-")
        if strict and owed and (not support or not entry.get("dag_claim_sha256")):
            raise ValueError(f"released mathematical row lacks source bindings: {job}")
        provenance = {}
        if support is not None:
            if not isinstance(support, dict) or not support:
                raise ValueError("invalid empty support map")
            for file, expected in support.items():
                target = (root / file).resolve(strict=True)
                relative = target.relative_to(root.resolve())
                if Path(file).is_absolute() or any(
                    x.startswith(".") for x in relative.parts
                ):
                    raise ValueError("support path must refer to repository evidence")
                if file not in checked_support:
                    checked_support[file] = hashlib.sha256(
                        target.read_bytes()
                    ).hexdigest()
                if expected != checked_support[file]:
                    raise ValueError(f"support changed for {job}: {file}")
            provenance["support"] = support
        if "dag_claim_sha256" in entry:
            parent = "OWE-" + job.split("-")[0]
            if parent not in claim_hashes:
                if dag is None:
                    dag = json.loads((root / "dag/derivation_dag.json").read_bytes())
                node = next((n for n in dag["nodes"] if n["id"] == parent), None)
                if (
                    not node
                    or not node.get("statement")
                    or node.get("bucket") != "OWED"
                ):
                    raise ValueError(f"missing source OWE: {parent}")
                claim = {
                    "statement": node["statement"],
                    "holds_on": node.get("holds_on", []),
                    "incoming": [edge for edge in dag["edges"] if edge["to"] == parent],
                }
                claim_hashes[parent] = hashlib.sha256(encode(claim)).hexdigest()
            if claim_hashes[parent] != entry["dag_claim_sha256"]:
                raise ValueError(f"DAG claim changed for {job}")
            provenance["dag_claim_sha256"] = claim_hashes[parent]
        if provenance:
            receipt["source_provenance"] = provenance
        yield job, read(entry["artifact"]), encode(receipt)


def import_index(db, jobs, sha, path, root):
    db.execute("BEGIN IMMEDIATE")
    try:
        for job, artifact, raw in index_entries(path, root):
            add_evidence(
                db,
                jobs,
                sha,
                job,
                artifact,
                raw,
                canonical_update=path.resolve() == (root / DEFAULT_INDEX).resolve(),
            )
        db.execute("COMMIT")
    except BaseException:
        db.execute("ROLLBACK")
        raise


def status(db, jobs, keys):
    for id, j in jobs.items():
        evidence = db.execute(
            "SELECT receipt FROM receipts WHERE job=?", (id,)
        ).fetchone()
        stage, prev, _ = phase(db, id)
        if id == "PFP-F":
            from importlib import import_module

            live = import_module(
                "dag.derivations.integration.grade5_directed_search.campaign_evidence.pilot.live"
            )
            panel = live.pilot_status(db)
            if panel["scored"] == 4 and panel["input_verified"] == 4:
                state = f"LIVE_PILOT_VERIFIED baseline {panel['baseline_pass']}/2; guard {panel['guard_pass']}/2"
            else:
                state = f"LIVE_PILOT_PARTIAL_OR_UNVERIFIED acquired {panel['acquired']}/4, scored {panel['scored']}/4, inputs verified {panel['input_verified']}/4"
        elif evidence:
            state = "CHECKED_EVIDENCE " + json.loads(evidence[0])["evidence"]
        elif incoming(db, j) is None:
            state = "WAITING_FOR_CHECKED_INPUT"
        elif prev:
            state = prev["state"] + (" / next " + stage if stage else " / local review")
        elif not any(keys.values()):
            state = "READY / no provider credential"
        else:
            state = "READY"
        print(id, state)
    print(
        "OpenAI charged/reserved upper estimate: $" + str(Decimal(used(db)) / 1000000)
    )
    for r in db.execute(
        "SELECT n,job,stage,route,state FROM attempts WHERE state IN ('AMBIGUOUS','NEEDS_INSPECTION')"
    ):
        print("inspect", *r)


def checkpoint(db, destination):
    # Take a consistent backup including WAL contents while dispatch continues.
    # Only publish the complete copy, and never overwrite an earlier snapshot.
    import os
    import tempfile

    destination.parent.mkdir(parents=True, mode=0o700, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=destination.parent) as tmp:
        with closing(sqlite3.connect(tmp.name)) as replica:
            db.backup(replica)
            replica.execute(
                "INSERT OR REPLACE INTO meta VALUES ('spend_role','checkpoint')"
            )
            replica.commit()
        os.fsync(tmp.fileno())
        os.link(tmp.name, destination)
        fd = os.open(destination.parent, os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)


def recover(db, n, rid, keys):
    a = db.execute("SELECT * FROM attempts WHERE n=?", (n,)).fetchone()
    if (
        not a
        or a["state"] != "AMBIGUOUS"
        or not re.fullmatch(r"resp_[a-zA-Z0-9_-]+", rid)
    ):
        raise ValueError("require an ambiguous attempt and valid response ID")
    route = providers.ROUTES[a["route"]]
    if route.name == "fugu" or not keys[route.name]:
        raise ValueError(
            "retrieve requires an OpenAI route and its original credential"
        )
    code, headers, raw = providers.transport(
        route, keys[route.name], "GET", "/v1/responses/" + rid
    )
    if code != 200:
        raise ValueError("provider response unavailable; reservation retained")
    obj = json.loads(raw)
    expected = json.loads(a["request"])["metadata"]
    if (
        obj.get("id") != rid
        or obj.get("metadata") != expected
        or not providers.matches_model(route, obj.get("model"))
    ):
        raise ValueError("retrieved response is not bound to this exact attempt")
    if a["job"] == "PFP-F/05-C":
        from importlib import import_module

        pilot = import_module(
            "dag.derivations.integration.grade5_directed_search.campaign_evidence.pilot.live"
        )
        pilot.recover_pilot(db, a, rid, raw, headers)
    else:
        finish(db, n, code, headers, raw)


def inspect_receipt(db, attempt):
    row = db.execute("SELECT * FROM attempts WHERE n=?", (attempt,)).fetchone()
    if not row:
        raise ValueError("unknown attempt")
    receipt = {
        k: row[k]
        for k in (
            "n",
            "job",
            "stage",
            "route",
            "created",
            "state",
            "prompt_sha",
            "contract_sha",
            "raw_sha",
            "http",
            "reserve",
            "charge",
            "reason",
        )
    }
    receipt["charge_unit"] = (
        "micro-USD, standard short-context rates; rounded up and reserved conservatively if usage is incomplete"
    )
    request = json.loads(row["request"])
    receipt["requested_settings"] = {
        k: request.get(k)
        for k in (
            "model",
            "reasoning",
            "max_output_tokens",
            "service_tier",
            "stream",
        )
    }
    if row["http"] == 200 and row["raw"]:
        try:
            provider_reply = json.loads(row["raw"])
        except ValueError:
            provider_reply = {}
        if isinstance(provider_reply, dict):
            receipt["provider_result"] = {
                k: provider_reply.get(k)
                for k in ("model", "status", "usage", "incomplete_details")
            }
    reference = row["provider_id"]
    receipt["provider_reference"] = {
        "captured": bool(reference),
        "sha256": digest(reference.encode()) if reference else None,
    }
    if row["route"] == "fugu":
        stream = inspect_stream(db, row)
        if stream:
            receipt["bound_sse"] = stream
        receipt["retrieval"] = (
            "The local stream is the evidence source. Sakana GET retrieval has not been validated for this route."
        )
    receipt["candidate"] = json.loads(row["answer"]) if row["answer"] else None
    return receipt


def main(argv=None):
    args = parser().parse_args(argv)
    root = args.repo.resolve()
    sha, g, jobs = get_graph(root)
    path = (args.state_dir or root / ".cache" / "grade5_campaign").resolve()
    if args.action != "inspect":
        print("task graph SHA-256:", sha)
    if args.action == "inspect":
        # Operators can inspect an archive or ongoing stream without modifying
        # the journal, reconciling spend, or loading a provider credential.
        with closing(
            sqlite3.connect((path / "journal.sqlite").as_uri() + "?mode=ro", uri=True)
        ) as db:
            db.row_factory = sqlite3.Row
            db.execute("PRAGMA query_only=ON")
            graph_row = db.execute("SELECT v FROM meta WHERE k='graph'").fetchone()
            if not graph_row or graph_row[0] != sha:
                raise ValueError("receipt belongs to a different graph")
            print(json.dumps(inspect_receipt(db, args.attempt), indent=2))
        return 0
    files = (
        [args.env_file]
        if args.env_file
        else [
            root / ".ENV",
            root / ".env",
            Path.home() / "fugu" / ".ENV",
            Path.home() / "fugu" / ".env",
        ]
    )
    keys = providers.credentials(files)
    if args.action == "handoff":
        handoff(path / "journal.sqlite", args.destination, sha)
        print("Authoritative state directory:", args.destination.resolve())
        return 0
    # Only one process sends or reconciles paid requests. Readers and evidence
    # imports can proceed against the same WAL while a worker is waiting.
    guard = (
        exclusive(path)
        if args.action in {"run", "recover", "consult"}
        else nullcontext()
    )
    with authoritative_db(path / "journal.sqlite", sha) as db, guard:
        if args.action == "run":
            if (
                not args.openai_budget_usd.is_finite()
                or not (0 <= args.openai_budget_usd <= 50)
                or not (64 <= args.max_output_tokens <= 16384)
                or args.minutes < 0
            ):
                raise ValueError("invalid budget, output cap or time window")
            if set(args.job) - jobs.keys():
                raise ValueError("unrecognized job filter")
            if (
                not args.resume
                and db.execute("SELECT 1 FROM attempts LIMIT 1").fetchone()
            ):
                raise ValueError("existing attempts; include --resume")
            default_index = root / DEFAULT_INDEX
            if sha == RELEASE_GRAPH or default_index.is_file():
                import_index(db, jobs, sha, default_index, root)
            if (
                args.evidence_index
                and args.evidence_index.resolve() != default_index.resolve()
            ):
                import_index(db, jobs, sha, args.evidence_index, root)
            if args.route:
                keys = {name: key for name, key in keys.items() if name in args.route}
            cache = path / "blobs"
            cache.mkdir(mode=0o700, exist_ok=True)
            run(
                db,
                root,
                cache,
                g,
                jobs,
                keys,
                int(args.openai_budget_usd * 1000000),
                args.workers,
                args.max_output_tokens,
                set(args.job),
                time.time() + args.minutes * 60,
            )
        elif args.action == "versions":
            if args.job not in jobs:
                raise ValueError("unknown job")
            print(json.dumps(history(db, args.job), indent=2))
            return 0
        elif args.action == "checkpoint":
            checkpoint(db, args.destination)
        elif args.action == "import-evidence":
            import_index(db, jobs, sha, args.index or root / DEFAULT_INDEX, root)
        elif args.action == "consult":
            if not args.openai_budget_usd.is_finite() or not (
                0 <= args.openai_budget_usd <= 50
            ):
                raise ValueError(
                    "campaign spend ceiling is $50 cumulatively for all OpenAI attempts"
                )
            cache = path / "blobs"
            cache.mkdir(mode=0o700, exist_ok=True)
            local = None
            idx = args.evidence_index or root / DEFAULT_INDEX
            if sha == RELEASE_GRAPH and not (root / DEFAULT_INDEX).is_file():
                raise ValueError(
                    "released source index missing; keep the existing spend ledger"
                )
            if args.evidence_index or idx.is_file():
                if args.evidence_index and sha == RELEASE_GRAPH:
                    # Check the released source ledger for this leaf even when an
                    # operator selects an additional changed-evidence packet.
                    list(index_entries(root / DEFAULT_INDEX, root, args.job))
                if args.from_attempt is None and args.job in jobs:
                    # Only bind absent ancestors from the selected index. A
                    # changed source cannot overwrite prior dispatch evidence.
                    for ancestor in jobs[args.job]["requires"]:
                        if not db.execute(
                            "SELECT 1 FROM receipts WHERE job=?", (ancestor,)
                        ).fetchone():
                            matches = list(index_entries(idx, root, ancestor))
                            if len(matches) == 1:
                                _, artifact, raw = matches[0]
                                add_evidence(db, jobs, sha, ancestor, artifact, raw)
                entries = list(index_entries(idx, root, args.job))
                if len(entries) > 1 or (args.evidence_index and not entries):
                    raise ValueError("expected one selected evidence row")
                if entries:
                    _, artifact, raw = entries[0]
                    validate_receipt(args.job, sha, artifact, raw)
                    local = {"artifact": artifact, "receipt": raw}
            consult(
                db,
                root,
                cache,
                g,
                jobs,
                keys,
                args.job,
                args.from_attempt,
                args.route,
                args.effort,
                args.max_output_tokens,
                int(args.openai_budget_usd * 1000000),
                local,
            )
        elif args.action == "accept":
            raw = args.receipt.read_bytes()
            if sha == RELEASE_GRAPH and not args.job.startswith("PFP-"):
                bound = list(index_entries(root / DEFAULT_INDEX, root, args.job))
                if len(bound) != 1:
                    raise ValueError("no released evidence row")
                _, ref_artifact, ref_bytes = bound[0]
                ref = json.loads(ref_bytes)
                supplied = json.loads(raw)
                supplied.pop("source_provenance", None)
                original = {k: v for k, v in ref.items() if k != "source_provenance"}
                if supplied != original or args.artifact.read_bytes() != ref_artifact:
                    raise ValueError(
                        "manual accept differs from validated released evidence"
                    )
                raw = ref_bytes
            add_evidence(
                db,
                jobs,
                sha,
                args.job,
                args.artifact.read_bytes(),
                raw,
            )
        elif args.action == "bind-input":
            if args.job not in jobs:
                raise ValueError("unknown task")
            bind_input(
                db, jobs, args.job, args.slot, args.leaf, args.artifact.read_bytes()
            )
        elif args.action == "recover":
            recover(db, args.attempt, args.response_id, keys)
        status(db, jobs, keys)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, TypeError, ValueError, KeyError, sqlite3.Error) as exc:
        sys.exit(f"campaign: {exc}")
