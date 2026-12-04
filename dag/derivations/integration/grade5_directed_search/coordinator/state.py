"""Crash-safe attempt journal, receipt gate, and conservative spend ledger."""

import fcntl
import json
import os
import sqlite3
import time
import uuid
from contextlib import closing, contextmanager
from pathlib import Path

from . import providers
from .packet import digest, encode

AUTHORITY = Path("/workspace/shared/grade5-campaign-authority.json")
RELEASE_GRAPH = "68c9744adfe4ed9cb88bfd51ea3bd33adae1ed1144464f3f7a8ad620fbd77a1c"


def require_authority(db):
    raw = db.execute("PRAGMA database_list").fetchone()
    path = Path(raw[2])
    fence = match_storage(path)
    meta = dict(db.execute("SELECT k,v FROM meta"))
    if (
        meta.get("campaign_id") != fence["campaign_id"]
        or meta.get("graph") != fence["graph"]
        or meta.get("spend_role") == "checkpoint"
    ):
        raise ValueError("non-authoritative campaign journal; paid dispatch is fenced")


def match_storage(path):
    if not AUTHORITY.is_file():
        raise ValueError(
            "shared campaign authority anchor unavailable; recover original storage before paid work"
        )
    if not path.is_file():
        raise ValueError(
            "authoritative journal missing; refusing to create a replacement spend ledger"
        )
    fence = json.loads(AUTHORITY.read_bytes())
    dbstat = path.stat()
    lock = path.parent / "coordinator.lock"
    if (
        not lock.is_file()
        or dbstat.st_dev != fence["device"]
        or dbstat.st_ino != fence["journal_inode"]
        or path.parent.stat().st_ino != fence["directory_inode"]
        or lock.stat().st_ino != fence["lock_inode"]
    ):
        raise ValueError(
            "copied or stale journal; only the original shared storage may spend"
        )
    return fence


@contextmanager
def storage_guard(path, move=False):
    match_storage(path)
    with (path.parent / "handoff.lock").open("a+b") as fp:
        try:
            fcntl.flock(fp, (fcntl.LOCK_EX if move else fcntl.LOCK_SH) | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError(
                "campaign storage is in use; handoff cannot overlap an open client"
            ) from None
        match_storage(path)
        yield


@contextmanager
def authoritative_db(path, graph_sha):
    path = Path(path).resolve()
    with (
        storage_guard(path),
        closing(open_db(path, graph_sha, authoritative=True)) as db,
    ):
        yield db


def handoff(path, destination, graph_sha):
    import ctypes

    path = Path(path).resolve()
    dest = Path(destination).resolve()
    if (
        not dest.parent.is_dir()
        or dest.parent.stat().st_dev != path.parent.stat().st_dev
    ):
        raise ValueError(
            "handoff requires an existing destination parent on the same shared filesystem"
        )
    with storage_guard(path, move=True), exclusive(path.parent):
        with closing(open_db(path, graph_sha, authoritative=True)) as db:
            if db.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone()[0]:
                raise ValueError("busy SQLite reader; retry handoff after it exits")
        # Linux RENAME_NOREPLACE: never clobber even an empty destination
        # directory. Do not fall back to a copy across filesystems.
        rename = getattr(ctypes.CDLL(None, use_errno=True), "renameat2", None)
        if rename is None:
            raise ValueError("atomic fenced directory rename unavailable")
        if rename(-100, os.fsencode(path.parent), -100, os.fsencode(dest), 1):
            err = ctypes.get_errno()
            raise OSError(err, os.strerror(err), str(dest))
        for parent in {path.parent.parent, dest.parent}:
            fd = os.open(parent, os.O_RDONLY)
            try:
                os.fsync(fd)
            finally:
                os.close(fd)
        match_storage(dest / "journal.sqlite")


def provider_reset(db, route_name):
    lanes = ("fugu",) if route_name == "fugu" else ("astra", "sol")
    marks = ",".join("?" for _ in lanes)
    return db.execute(
        f"SELECT COALESCE(MAX(retry_at),0) FROM attempts WHERE route IN ({marks})",
        lanes,
    ).fetchone()[0]


def open_db(path, graph_sha, authoritative=False):
    db = sqlite3.connect(
        Path(path).resolve().as_uri() + "?mode=rw" if authoritative else path,
        uri=authoritative,
        isolation_level=None,
    )
    if authoritative:
        try:
            require_authority(db)
        except BaseException:
            db.close()
            raise
    db.row_factory = sqlite3.Row
    db.execute("pragma journal_mode=WAL")
    db.execute("pragma synchronous=FULL")
    db.executescript("""
        CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY,v TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS attempts (
            n INTEGER PRIMARY KEY, job TEXT, stage TEXT, route TEXT, request BLOB,
            prompt_sha TEXT, contract_sha TEXT, created REAL, state TEXT,
            reserve INTEGER, charge INTEGER, http INTEGER, raw BLOB, raw_sha TEXT,
            provider_id TEXT, answer TEXT, retry_at REAL, reason TEXT
        );
        CREATE INDEX IF NOT EXISTS by_job ON attempts(job,stage,n);
        CREATE TABLE IF NOT EXISTS receipts (
            job TEXT PRIMARY KEY, artifact BLOB NOT NULL, receipt BLOB NOT NULL
        );
        CREATE TABLE IF NOT EXISTS consultations (
            job TEXT PRIMARY KEY, n INTEGER UNIQUE NOT NULL, parent_n INTEGER
        );
        CREATE TABLE IF NOT EXISTS receipt_provenance(job TEXT PRIMARY KEY, pins BLOB NOT NULL);
        CREATE TABLE IF NOT EXISTS receipt_versions(
            job TEXT, version TEXT, artifact BLOB NOT NULL, receipt BLOB NOT NULL,
            pins BLOB, PRIMARY KEY(job,version)
        );
        CREATE TABLE IF NOT EXISTS receipt_transitions(
            seq INTEGER PRIMARY KEY, job TEXT, prior TEXT, current TEXT NOT NULL, utc REAL NOT NULL
        );
        CREATE TABLE IF NOT EXISTS stream_chunks (
            attempt INTEGER, seq INTEGER, data BLOB NOT NULL, PRIMARY KEY(attempt,seq)
        );
        CREATE TABLE IF NOT EXISTS inputs (
            job TEXT, slot INTEGER, leaf TEXT, value BLOB NOT NULL,
            PRIMARY KEY(job,slot)
        );
    """)
    db.execute("INSERT OR IGNORE INTO meta VALUES ('graph',?)", (graph_sha,))
    if db.execute("SELECT v FROM meta WHERE k='graph'").fetchone()[0] != graph_sha:
        raise ValueError(
            "graph changed; keep this spend journal and restore its pinned task graph before dispatch"
        )
    db.execute(
        "INSERT OR IGNORE INTO meta VALUES ('campaign_id',?)", (uuid.uuid4().hex,)
    )
    reprice_cached_inputs(db)
    return db


def reprice_cached_inputs(db):
    # Older workers priced all input at the ordinary rate. Re-evaluate their
    # raw receipts and commitments on open. Comparing state/raw hash avoids
    # racing an in-flight worker which is committing its terminal receipt.
    for row in db.execute("SELECT * FROM attempts WHERE route IN ('sol','astra')"):
        request = json.loads(row["request"])
        cap = request.get("max_output_tokens")
        if type(cap) is not int:
            continue
        route = providers.ROUTES[row["route"]]
        reserve = max(
            row["reserve"], providers.reserve_micro_usd(route, row["request"], cap)
        )
        charge = row["charge"]
        if row["http"] == 200 and row["raw"]:
            try:
                obj = json.loads(row["raw"])
            except ValueError:
                obj = None
            if isinstance(obj, dict):
                charge = providers.measured_micro_usd(route, obj.get("usage"))
        if (reserve, charge) != (row["reserve"], row["charge"]):
            db.execute(
                """UPDATE attempts SET reserve=?,charge=? WHERE n=? AND state=?
                        AND raw_sha IS ?""",
                (reserve, charge, row["n"], row["state"], row["raw_sha"]),
            )


@contextmanager
def exclusive(path):
    import fcntl

    path.mkdir(mode=0o700, parents=True, exist_ok=True)
    with (path / "coordinator.lock").open("a+") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError("campaign coordinator already active") from None
        yield


def used(db):
    return db.execute(
        "SELECT COALESCE(SUM(COALESCE(charge,reserve)),0) FROM attempts WHERE route IN ('sol','astra')"
    ).fetchone()[0]


def begin(db, job, stage, route, wire, contract, reserve, limit):
    meta = dict(db.execute("SELECT k,v FROM meta"))
    if meta.get("spend_role") == "checkpoint":
        raise ValueError("checkpoint is read-only evidence for spending purposes")
    if meta.get("graph") == RELEASE_GRAPH:
        require_authority(db)
    if route.name != "fugu" and used(db) + reserve > min(limit, 50_000_000):
        return None
    return db.execute(
        """INSERT INTO attempts(job,stage,route,request,prompt_sha,contract_sha,
        created,state,reserve) VALUES (?,?,?,?,?,?,?,'SENT',?)""",
        (job, stage, route.name, wire, digest(wire), contract, time.time(), reserve),
    ).lastrowid


def record(
    db,
    n,
    state,
    raw=b"",
    status=None,
    charge=None,
    reason="",
    response_id=None,
    answer=None,
    retry_at=None,
):
    db.execute(
        """UPDATE attempts SET state=?,raw=?,raw_sha=?,http=?,charge=?,reason=?,
        provider_id=COALESCE(?,provider_id),answer=?,retry_at=? WHERE n=?""",
        (
            state,
            raw,
            digest(raw),
            status,
            charge,
            reason,
            response_id,
            answer,
            retry_at,
            n,
        ),
    )


def validate_receipt(job, graph_sha, artifact, raw_receipt):
    receipt = json.loads(raw_receipt)
    if not artifact or len(artifact) > 1024 * 1024:
        raise ValueError("provide a nonempty source artifact of at most 1 MiB")
    artifact.decode("utf-8")
    required = (
        "checker",
        "command",
        "checker_version",
        "statement",
        "remaining",
        "evidence",
    )
    if not all(k in receipt for k in required) or not all(
        isinstance(receipt[k], str) and receipt[k].strip()
        for k in ("checker", "checker_version", "statement")
    ):
        raise ValueError("missing checker, statement or receipt fields")
    if (
        not isinstance(receipt["command"], list)
        or not receipt["command"]
        or not all(isinstance(x, str) for x in receipt["command"])
    ):
        raise ValueError("checker command must be an argument vector")
    if not isinstance(receipt["remaining"], list) or not all(
        isinstance(x, str) for x in receipt["remaining"]
    ):
        raise ValueError("residual terms must be a list of strings")
    if receipt["evidence"] not in (
        "checked-source-ledger",
        "finite-check",
        "kernel-check",
        "checked-countermodel",
        "checked-residual",
    ):
        raise ValueError("unsupported checked evidence")
    if (
        receipt.get("job") != job
        or receipt.get("graph_sha256") != graph_sha
        or receipt.get("artifact_sha256") != digest(artifact)
        or type(receipt.get("exit_code")) is not int
        or receipt["exit_code"] != 0
    ):
        raise ValueError("wrong job, graph, artifact digest or checker exit code")
    return receipt


def version_key(artifact, receipt, pins):
    return digest(
        encode(
            {
                "artifact": digest(artifact),
                "receipt": digest(receipt),
                "pins": digest(pins) if pins is not None else None,
            }
        )
    )


def save_version(db, job, artifact, receipt, pins):
    key = version_key(artifact, receipt, pins)
    db.execute(
        "INSERT OR IGNORE INTO receipt_versions VALUES (?,?,?,?,?)",
        (job, key, artifact, receipt, pins),
    )
    return key


def import_receipt(
    db, job, graph_sha, artifact, raw_receipt, *, canonical_update=False
):
    # A savepoint makes a single operator import atomic as well as allowing
    # the entire canonical 32-row transaction to roll back together.
    db.execute("SAVEPOINT evidence_version")
    try:
        if job == "PFP-F":
            from .pilot_gate import verified_trial_receipt

            raw_receipt = verified_trial_receipt(db, artifact, raw_receipt)
        check = validate_receipt(job, graph_sha, artifact, raw_receipt)
        pins = check.pop("source_provenance", None)
        if (
            graph_sha == RELEASE_GRAPH
            and not job.startswith("PFP-")
            and (
                not pins or not pins.get("dag_claim_sha256") or not pins.get("support")
            )
        ):
            raise ValueError("released receipt requires checked DAG and support pins")
        latest = encode(check)
        bound_pins = encode(pins) if pins is not None else None
        old = db.execute(
            """SELECT r.artifact,r.receipt,p.pins FROM receipts r LEFT JOIN receipt_provenance p ON p.job=r.job WHERE r.job=?""",
            (job,),
        ).fetchone()
        before = None
        if old:
            before = save_version(db, job, *old)
            unchanged = (old["artifact"], old["receipt"], old["pins"]) == (
                artifact,
                latest,
                bound_pins,
            )
            if unchanged:
                db.execute("RELEASE evidence_version")
                return
            if not canonical_update:
                raise ValueError(
                    "receipt already bound; updated evidence needs the validated canonical release or a separate consultation"
                )
        after = save_version(db, job, artifact, latest, bound_pins)
        db.execute(
            """INSERT INTO receipts VALUES (?,?,?) ON CONFLICT(job)
                      DO UPDATE SET artifact=excluded.artifact,receipt=excluded.receipt""",
            (job, artifact, latest),
        )
        if bound_pins is not None:
            db.execute(
                """INSERT INTO receipt_provenance VALUES (?,?) ON CONFLICT(job)
                          DO UPDATE SET pins=excluded.pins""",
                (job, bound_pins),
            )
        elif old and old["pins"] is not None:
            raise ValueError("cannot drop checked source pins")
        db.execute(
            "INSERT INTO receipt_transitions(job,prior,current,utc) VALUES (?,?,?,?)",
            (job, before, after, time.time()),
        )
        db.execute("RELEASE evidence_version")
    except BaseException:
        db.execute("ROLLBACK TO evidence_version")
        db.execute("RELEASE evidence_version")
        raise


def history(db, job):
    return [
        dict(row)
        for row in db.execute(
            """SELECT t.seq,t.prior,t.current,t.utc,v.pins IS NOT NULL AS source_pins_recorded
           FROM receipt_transitions t JOIN receipt_versions v ON v.job=t.job AND v.version=t.current
           WHERE t.job=? ORDER BY t.seq""",
            (job,),
        )
    ]


def incoming(db, job):
    inputs = []
    for parent in job["requires"]:
        row = db.execute(
            "SELECT artifact,receipt FROM receipts WHERE job=?", (parent,)
        ).fetchone()
        if not row:
            return None
        receipt = json.loads(row["receipt"])
        pins = db.execute(
            "SELECT pins FROM receipt_provenance WHERE job=?", (parent,)
        ).fetchone()
        if pins:
            receipt["source_provenance"] = json.loads(pins[0])
        if (receipt["evidence"] == "checked-residual" or receipt["remaining"]) and job[
            "id"
        ] not in receipt.get("conditional_for", []):
            return None
        text = row["artifact"].decode()
        inputs.append(
            {
                "parent": parent,
                "evidence_version": version_key(
                    row["artifact"], row["receipt"], pins[0] if pins else None
                ),
                "artifact_excerpt": text[:2200],
                "complete": len(text) <= 2200,
                "artifact_sha256": digest(row["artifact"]),
                "receipt": receipt,
            }
        )
    for i, label in enumerate(job.get("required_inputs", [])):
        row = db.execute(
            "SELECT leaf,value FROM inputs WHERE job=? AND slot=?", (job["id"], i)
        ).fetchone()
        if not row:
            return None
        inputs.append(
            {"slot": label, "leaf": row["leaf"], "artifact": row["value"].decode()}
        )
    return inputs


def phase(db, job):
    rows = list(db.execute("SELECT * FROM attempts WHERE job=? ORDER BY n", (job,)))
    if not rows:
        return "propose", None, []
    prev = rows[-1]
    if prev["stage"] == "consult":
        return None, prev, []
    if prev["state"] == "THROTTLED":
        return prev["stage"], prev, [r for r in rows if r["state"] == "CANDIDATE"]
    if prev["state"] != "CANDIDATE":
        return None, prev, []
    if prev["stage"] == "propose":
        return "challenge", prev, [prev]
    if (
        prev["stage"] == "challenge"
        and json.loads(prev["answer"]).get("verdict") == "repair"
    ):
        return "repair", prev, [r for r in rows if r["state"] == "CANDIDATE"]
    return None, prev, []


def bind_input(db, jobs, job, slot, leaf, raw):
    labels = jobs[job].get("required_inputs", [])
    if slot < 0 or slot >= len(labels) or leaf not in jobs or leaf.startswith("PFP-"):
        raise ValueError("invalid input slot or mathematical leaf")
    if not raw or len(raw) > 16384:
        raise ValueError("provide a nonempty scoped artifact of at most 16 KiB")
    raw.decode()
    old = db.execute(
        "SELECT leaf,value FROM inputs WHERE job=? AND slot=?", (job, slot)
    ).fetchone()
    if old and (old["leaf"], old["value"]) != (leaf, raw):
        raise ValueError("input slot already bound")
    db.execute("INSERT OR IGNORE INTO inputs VALUES (?,?,?,?)", (job, slot, leaf, raw))
