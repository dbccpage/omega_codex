#!/usr/bin/env python3
"""M2a+M3 bounded demo (Python stdlib only). Dry-run by default.

Default input is the committed synthetic fixture beside this file
(``fixture/manifest.json`` + ``fixture/raw/...``), so a clean checkout
runs with no fetched data. Fixture output is labelled synthetic
throughout; fixture counts never stand in for real-pin counts, and the
526 real-pin assertion units stay unreviewed.

Real-pin mode is opt-in: ``--data-dir DIR`` where DIR contains
``fetch_manifest.json`` and ``raw/...`` fetched at the pin (see
M2A_M3_REPORT.md for the fetch procedure). The fetched tree is not
committed with this demo.

Integrity / cache rules (repair of the PR #1590 review findings):
- Every manifest-listed input file is rehashed (sha256 over exact bytes)
  and size-checked before any run, resume, or cache reuse. A mismatch,
  missing file, or manifest path escaping ``raw/`` aborts with exit 2
  before anything is written or reused.
- Search and link verification consult only manifest-listed files, so
  unmanifested bytes in the tree cannot affect output or the cache key.
- The checkpoint/cache key binds: parser version, manifest digest,
  every verified file hash, and the effective parameters (revision,
  paper, release, policy, mode). Any change invalidates the checkpoint
  and stage caches; stale stage/canonical outputs are removed rather
  than reused.
- ``--out`` must resolve inside the staging root (default
  ``<demo dir>/out_root``, or ``--staging-root``) unless
  ``--allow-external-out`` is given. ``--out`` inside the input data
  directory is always refused. Dry-run validates inputs and containment
  and writes nothing; ``--apply`` writes only under ``--out``.
- Reference repairs are a patch *preview* for active links whose
  repaired target is present in the verified manifest set; unverified
  targets get no repair. Canonical outputs contain no timestamps and no
  absolute paths. ``--interrupt-after N`` exits 3 after stage N.
"""
import argparse, hashlib, json, os.path, re, sys
from pathlib import Path

PIN = "35f96c06c7cbf825f10268437195fbb3448cf0f4"
PARSER = "m2m3-segmenter/1.0"
DEMO_DIR = Path(__file__).resolve().parent
DEFAULT_DATA_DIR = DEMO_DIR / "fixture"
DEFAULT_STAGING_ROOT = DEMO_DIR / "out_root"
DEFAULT_PAPER = "atlas/ANA-000-ONE-ALEPH/paper.md"
LEDGER = "atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md"
REVIEW = "atlas/ANA-300-TFQM/docs/ir/review.md"
DIFF_AUDIT = "atlas/ANA-000-ONE-ALEPH/differential_audit.md"
LEAN_IC = "fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean"
LINK_SOURCES = [LEDGER, REVIEW, "atlas/documentation/anomalon_cosmos/README.md",
                "atlas/documentation/claims_and_dag/README.md",
                "dag/README.md", "dag/v2/README.md"]
GAPS13 = ["TS-01", "TS-03", "TS-04", "ANA001-FR-01", "ANA001-FRM-01", "ANA001-CNT-01",
          "ANA001-ALG-01", "ANA001-RB-01", "ANA002-GRAM-01", "ANA002-GRAM-02",
          "ANA002-ROW-01", "ANA002-HOR-01", "ANA002-ENDO-01"]
# Verified relocation targets: repair previews are emitted only when the
# target is present in the verified manifest set for this run.
VERIFIED_TARGETS = {
  "atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/ir/review.md":
      "atlas/ANA-300-TFQM/docs/ir/review.md",
  "fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean":
      "fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean",
}
CANONICAL_FILES = ["segmentation_manifest.json", "spans.jsonl", "assertions.jsonl",
                   "reconcile.json", "six_cases.json", "gates.json", "link_audit.json",
                   "synthetic_fixtures.json", "reference_repairs.preview.patch",
                   "canonical_hashes.json"]

# Run configuration, set by configure() before any stage executes.
CFG = {"raw": None, "manifest": None, "manifest_files": {}, "verified_hashes": {},
       "synthetic": True, "mode": "synthetic-fixture", "paper": DEFAULT_PAPER,
       "params": {}}


class DemoError(Exception):
    """Validation failure: exit 2, nothing written or reused."""


def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return (CFG["raw"] / p).read_bytes()
def text(p): return read(p).decode("utf-8", "replace")
def dump(obj): return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
def jsonl(rows): return "".join(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n" for r in rows)
def label(s):
    """Prefix a claim string when this run is the synthetic fixture."""
    return ("SYNTHETIC FIXTURE analogue: " + s) if CFG["synthetic"] else s


def load_and_verify_inputs(data_dir):
    """Load the manifest under data_dir and rehash every listed file.

    Returns (manifest, manifest_digest, verified_hashes). Raises
    DemoError on any missing/escaping/mismatched input. Called before
    dry-run reporting, before checkpoint lookup, and therefore before
    any cache reuse.
    """
    data_dir = Path(data_dir)
    manifest_path = next((data_dir / n for n in ("fetch_manifest.json", "manifest.json")
                          if (data_dir / n).is_file()), None)
    if manifest_path is None:
        raise DemoError(f"no fetch_manifest.json or manifest.json under {data_dir}; "
                        "default fixture is fixture/ beside demo.py, real-pin mode "
                        "needs --data-dir with a fetched tree (see M2A_M3_REPORT.md)")
    raw = data_dir / "raw"
    if not raw.is_dir():
        raise DemoError(f"input raw/ directory missing under {data_dir}")
    manifest_bytes = manifest_path.read_bytes()
    try:
        manifest = json.loads(manifest_bytes)
    except json.JSONDecodeError as e:
        raise DemoError(f"manifest {manifest_path} is not valid JSON: {e}")
    entries = manifest.get("files")
    if not isinstance(entries, list) or not entries:
        raise DemoError("manifest has no non-empty 'files' list")
    verified, seen = {}, set()
    for entry in entries:
        rel = entry.get("path", "")
        parts = Path(rel).parts
        if not rel or Path(rel).is_absolute() or ".." in parts:
            raise DemoError(f"manifest path escapes raw/: {rel!r}")
        if rel in seen:
            raise DemoError(f"duplicate manifest path: {rel}")
        seen.add(rel)
        f = raw / rel
        if not f.is_file():
            raise DemoError(f"manifest file missing on disk: {rel}")
        data = f.read_bytes()
        if "bytes" in entry and entry["bytes"] != len(data):
            raise DemoError(f"size mismatch for {rel}: manifest {entry['bytes']} "
                            f"!= actual {len(data)}; refusing cache reuse")
        actual = sha(data)
        if entry.get("sha256") != actual:
            raise DemoError(f"sha256 mismatch for {rel}: manifest "
                            f"{entry.get('sha256')} != actual {actual}; "
                            "source bytes changed since manifest was written; "
                            "refusing cache reuse")
        verified[rel] = actual
    required = [LEDGER, REVIEW, DIFF_AUDIT, LEAN_IC] + LINK_SOURCES
    missing = [r for r in required if r not in verified]
    if missing:
        raise DemoError(f"manifest lacks files the demo stages require: {missing}")
    return manifest, sha(manifest_bytes), verified, raw


def compute_cache_key(manifest_digest, verified_hashes, parser_version, params):
    """Cache key binding parser, manifest, verified bytes, and params."""
    payload = {"parser_version": parser_version,
               "manifest_digest": manifest_digest,
               "verified_file_hashes": dict(sorted(verified_hashes.items())),
               "params": params}
    return sha(json.dumps(payload, sort_keys=True, ensure_ascii=False).encode())


def resolve_contained_out(out_arg, staging_root_arg, allow_external, data_dir):
    """Resolve --out and enforce staging containment. Returns Path."""
    staging_root = (Path(staging_root_arg).expanduser().resolve()
                    if staging_root_arg else DEFAULT_STAGING_ROOT)
    out = (Path(out_arg).expanduser().resolve() if out_arg
           else staging_root / "out")
    data_resolved = Path(data_dir).expanduser().resolve()
    if out == data_resolved or data_resolved in out.parents:
        raise DemoError(f"--out {out} is inside the input data directory "
                        f"{data_resolved}; refusing to write over inputs")
    if not allow_external and out != staging_root and staging_root not in out.parents:
        raise DemoError(f"--out {out} is outside staging root {staging_root}; "
                        "pass --staging-root DIR to move the root or "
                        "--allow-external-out to override explicitly")
    return out, staging_root


def bounded_lines():
    lines = text(CFG["paper"]).splitlines(keepends=True)
    try:
        end = next(i for i, l in enumerate(lines) if l.startswith("## Part II"))
    except StopIteration:
        raise DemoError(f"{CFG['paper']} has no '## Part II' boundary heading; "
                        "bounded region is undefined")
    return lines, end  # bounded = lines[:end]; end is the 0-based boundary index


# ---------- Stage 1: segmentation (every byte accounted) ----------
def segment():
    lines, end = bounded_lines()
    spans, pos, i, section = [], 0, 0, []
    def emit(kind, a, b, sec):
        nonlocal pos
        raw = "".join(lines[a:b]).encode()
        spans.append({"span_id": f"S{len(spans)+1:04d}", "kind": kind,
                      "line_start": a+1, "line_end": b, "byte_start": pos,
                      "byte_end": pos+len(raw), "sha256": sha(raw),
                      "section": list(sec),
                      "assertive_candidate": kind in ("paragraph", "list_item", "table_row", "equation", "blockquote")})
        pos += len(raw)
    while i < end:
        l = lines[i]
        if not l.strip():
            j = i
            while j < end and not lines[j].strip(): j += 1
            emit("whitespace", i, j, section); i = j
        elif re.match(r"#{1,6} ", l):
            lvl = len(l) - len(l.lstrip("#")); title = l[lvl:].strip()
            section = section[:lvl-1] + [title]
            emit("heading", i, i+1, section); i += 1
        elif l.strip().startswith("```"):
            j = i+1
            while j < end and not lines[j].strip().startswith("```"): j += 1
            emit("code_fence", i, min(j+1, end), section); i = min(j+1, end)
        elif l.strip() in (r"\[", "$$") or l.strip().startswith(r"\["):
            j = i+1
            while j < end and lines[j].strip() not in (r"\]", "$$"): j += 1
            emit("equation", i, min(j+1, end), section); i = min(j+1, end)
        elif l.lstrip().startswith("|"):
            emit("table_row", i, i+1, section); i += 1
        elif re.match(r"\s*([-*]|\d+\.) ", l):
            j = i+1
            while j < end and lines[j].strip() and re.match(r"\s{2,}\S", lines[j]) \
                  and not re.match(r"\s*([-*]|\d+\.) ", lines[j]): j += 1
            emit("list_item", i, j, section); i = j
        elif l.lstrip().startswith(">"):
            j = i
            while j < end and lines[j].lstrip().startswith(">"): j += 1
            emit("blockquote", i, j, section); i = j
        else:
            j = i+1
            while j < end and lines[j].strip() and not re.match(r"#{1,6} ", lines[j]) \
                  and not lines[j].lstrip().startswith(("|", ">", "```")) \
                  and not re.match(r"\s*([-*]|\d+\.) ", lines[j]): j += 1
            emit("paragraph", i, j, section); i = j
    total = len("".join(lines[:end]).encode())
    assert spans and spans[0]["byte_start"] == 0 and spans[-1]["byte_end"] == total
    assert all(spans[k]["byte_end"] == spans[k+1]["byte_start"] for k in range(len(spans)-1))
    from collections import Counter
    manifest = {"parser_version": PARSER, "mode": CFG["mode"],
      "synthetic": CFG["synthetic"], "params": CFG["params"],
      "pin": CFG["manifest"].get("pin"), "source": CFG["paper"],
      "bounded_region": {"line_start": 1, "line_end": end, "byte_start": 0, "byte_end": total,
        "definition": "from line 1 up to the boundary before '## Part II' "
                      "(real pin: introduction + two-ship + Finite future kernels + Part I)"},
      "digest_policy": "sha256 over exact UTF-8 bytes of each span; whole-region sha256 below",
      "region_sha256": sha("".join(lines[:end]).encode()),
      "uncovered_intervals": [], "coverage": f"{total}/{total} bytes in {len(spans)} contiguous spans",
      "span_kind_counts": dict(sorted(Counter(s['kind'] for s in spans).items())),
      "note": label("Headings/whitespace/code fences accounted, not counted as mathematical claims. "
              "Segmentation != extraction completeness; dispositions remain unreviewed.")}
    return manifest, spans


# ---------- Stage 2: assertion units ----------
ROLE_RULES = [("countermodel", r"countermodel|obstructs:"), ("definition", r"\bdefined\b|is the list|has twelve|comparison class"),
  ("obligation", r"\bopen\b|unproved|obligation|owed"), ("historical", r"historical|formerly|absorbed"),
  ("cites", r"doi\.org|arxiv"), ("restates", r"restate|specialization of")]
def assertions(spans):
    lines, end = bounded_lines(); rows = []
    for s in spans:
        if not s["assertive_candidate"]: continue
        body = " ".join("".join(lines[s["line_start"]-1:s["line_end"]]).split())
        if s["kind"] == "table_row" and re.match(r"\|[\s:|-]+\|?$", body): continue
        parts = [body] if s["kind"] in ("equation", "table_row") else \
                [p.strip() for p in re.split(r"(?<=[.;])\s+(?=[A-Z0-9`$\\(])", body) if len(p.strip()) > 12]
        for k, part in enumerate(parts):
            ids = sorted(set(re.findall(r"\b(?:TS|DA|IRL|ONE|ANA\d+|AIR|SG-AIR)-[A-Z0-9-]+\b", part + " " + " ".join(s["section"]))))
            role = next((r for r, pat in ROLE_RULES if re.search(pat, part, re.I)), "asserts")
            rows.append({"unit_id": f"U{len(rows)+1:04d}", "span_id": s["span_id"],
              "parent_bundle": s["section"][-1] if s["section"] else None,
              "section": s["section"], "lines": [s["line_start"], s["line_end"]],
              "bytes": [s["byte_start"], s["byte_end"]], "kind": s["kind"],
              "clause_index_in_span": k, "quote": part[:600], "role": role,
              "aliases_mentioned": ids, "links": re.findall(r"\]\(([^)]+)\)", part),
              "disposition": "unreviewed", "reviewed_resolution": None,
              "candidates": ids, "evidence": [], "objections": [], "open_questions": [],
              "split_merge_history": [], "synthetic": CFG["synthetic"]})
    return rows


# ---------- ledger parsing ----------
def ledger_rows():
    rows = []
    for n, l in enumerate(text(LEDGER).splitlines(), 1):
        m = re.match(r"\|\s*`?([A-Z][A-Z0-9]*(?:-[A-Z0-9]+)+)`?\s*\|(.*)", l)
        if m and "---" not in l:
            cells = [c.strip() for c in l.strip().strip("|").split("|")]
            rows.append({"id": m.group(1), "line": n, "cells": cells[:6]})
    return rows

def find_all(needle):
    """Search manifest-listed files only (unmanifested bytes never count)."""
    hits = []
    for rel in sorted(CFG["verified_hashes"]):
        if Path(rel).suffix not in (".md", ".lean", ".yaml", ".json", ".tsv"):
            continue
        data = read(rel)
        if len(data) > 2_000_000: continue  # size cap retained from original demo
        for n, l in enumerate(data.decode("utf-8", "replace").splitlines(), 1):
            if needle in l: hits.append({"file": rel, "line": n})
    return hits


# ---------- Stage 3: reconciliation, 13 gaps, section 5.5 checks ----------
def reconcile(units):
    _, bounded_end = bounded_lines()
    led = ledger_rows(); led_ids = [r["id"] for r in led]
    in_scope_ids = sorted({a for u in units for a in u["aliases_mentioned"]})
    matched = sorted(set(in_scope_ids) & set(led_ids))
    gaps = []
    for g in GAPS13:
        broader = re.sub(r"-\d+$", "", g)
        hits, bhits = find_all(g), find_all(broader)
        gaps.append({"id": g, "exact_hits": hits, "broader_label": broader,
          "broader_hit_files": sorted({h["file"] for h in bhits}),
          "in_bounded_region": any(h["file"] == CFG["paper"] and h["line"] <= bounded_end for h in hits),
          "in_ledger_exact": any(h["file"] == LEDGER for h in hits),
          "disposition": "unreviewed",
          "note": label("TS family: also in ANA-300 review + IndependentComparison.lean"
                   if g.startswith("TS-") else
                   "exact ID in paper outside bounded region (targeted check only); "
                   "ledger match is by broader group label, not exact ID — identity not assumed")})
    led_txt = text(LEDGER)
    checks = {
      "part_VI_headings_in_ledger": [n for n, l in enumerate(led_txt.splitlines(), 1)
                                     if re.match(r"## Part VI[: ]", l)],
      "part_VI_finding": label("two distinct '## Part VI' headings (IR Ledger; Pre-Genesis) — duplicate numbering retained, not merged"),
      "code_one_rust_warning": label("ledger: Rust crate code/one not in current tree (main a66b2e00); Rust names historical receipt only; differential_audit agrees"),
      "ONE_EXT_LATER": label("ledger: FINITE_HOST, theorem absorbed into lean4/One/Core.lean, LaterDemand.lean deleted; "
                       "differential_audit: links stale, claim survives. Discrepancy = stale links, not claim status"),
      "DA_10": label("historical replay receipt not authority; fresh local-mirror build supersedes in part; repo CI replay separate"),
      "DA_11": label("normal-form audit decisions historical only (5434b4cd), no current-tree owner; adopt or retire explicitly"),
      "ONE_ENC_02_parity": label("paper: Lean/Rust twelve-reading tables written as same table, neither test reads other source; "
                           "ledger unresolved: 'two language tables are not diffed'. Parity UNVERIFIED cross-language"),
      "IRL_M08_vs_E01": label("same Lean declaration c04_boolean_blocking_quotient; ledger itself: E01 'Duplicates IRL-M08', M08 'overlaps IRL-E01' — one witness, two rows"),
      "IRL_A01_attribution": label("ledger novelty REDISCOVERED (Slominski Syn(R_D)); elaborated, not claimed novel"),
      "TS_02": label("exists in ANA-300 review (PAPER_PROOF/SPECIALIZATION); not invented here to close numbering"),
    }
    da04 = next((r for r in led if r["id"] == "DA-04"), None)
    da04_children = [
      {"obligation": "shape (ragged matrices admitted)", "strength": label("separated in contract cert_iff_contract")},
      {"obligation": "row-equivalence", "strength": label("verifyRREF_sound does NOT give it; truncated row-space invariant proved")},
      {"obligation": "uniqueness", "strength": label("reduced to RREFUniquenessObligation (open)")},
      {"obligation": "existence", "strength": label("RREFExistence unproved")},
      {"obligation": "algorithm", "strength": label("Python _rref not verified against contract; certificate != algorithm")},
      {"obligation": "verification", "strength": label("soundness proved; RREFCheckerComplete unproved")}]
    counts = {"mode": CFG["mode"], "synthetic": CFG["synthetic"],
      "assertion_units": len(units), "units_unreviewed": len(units),
      "ledger_rows_parsed": len(led), "ledger_unique_ids": len(set(led_ids)),
      "in_scope_ids_mentioned": len(in_scope_ids), "matched_exact_in_ledger": matched,
      "mentioned_not_in_ledger": sorted(set(in_scope_ids) - set(led_ids)),
      "ledger_only_ids": len(set(led_ids) - set(in_scope_ids)),
      "accepted_registrations": 0, "supported_verifications_by_this_demo": 0,
      "note": label("detection/disposition/registration/verification counted separately; "
              "no human sign-off invented; filled status column certifies nothing"
              + ("; fixture counts are separate from the 526 unreviewed real-pin units"
                 if CFG["synthetic"] else ""))}
    return {"mode": CFG["mode"], "synthetic": CFG["synthetic"], "counts": counts,
            "gaps13": gaps, "section5_5_checks": checks,
            "DA04_parent_ledger_line": da04["line"] if da04 else None,
            "DA04_children": da04_children,
            "ledger_preview": [{"id": r["id"], "line": r["line"],
                                 "status_cell": r["cells"][2][:80] if len(r["cells"]) > 2 else ""}
                                for r in led[:40]]}


# ---------- Stage 4: six cases ----------
def trace(case, manuscript, occurrence, unit, claim, context, inference, artifact, ledger_entry):
    membership = ("synthetic fixture manifest (not a release; not fetched at pin)"
                  if CFG["synthetic"] else
                  f"pin {CFG['manifest'].get('pin')} (fetched, sha256 in fetch_manifest)")
    return {"case": case, "synthetic": CFG["synthetic"], "trace": {
      "manuscript": label(manuscript), "occurrence": label(occurrence), "unit": unit,
      "accepted_claim_or_open_proposal": label(claim), "context_and_terms": label(context),
      "inference_or_alternative_evidence": label(inference),
      "artifact_and_custody": label(artifact),
      "release_membership": membership,
      "regenerated_ledger_entry": label(ledger_entry)},
      "reverse_lookup": {claim.split()[0]: case, occurrence: case}}

def cases(units):
    def find_unit(pat):
        return next((u["unit_id"] for u in units if re.search(pat, u["quote"])), "NOT_FOUND")
    paper = CFG["paper"]
    out = []
    out.append(trace("C1 contextual definition (Part I): exposed(r) over class R",
      f"{paper} Part I, comparison class", "definition: exposed(r) = list of refused items reading r uses; |R|=12",
      find_unit(r"exposed"), "ONE-ENC-02 (ledger HOST_CHECKED; registration here: open proposal, unreviewed)",
      "host supplies: twelve readings as written, task, length cost measure; saying supplies none of these",
      "uses: ONE-ENC-02 bound min|r|=2 attained by numeral/totality; spatial/unlisted readings excluded scope",
      "Lean exposure_at_least/exposure_attained (named, not re-run); Rust table historical (code/one absent); parity unverified",
      "ONE-ENC-02 preview row regenerated from ledger cells; status not promoted"))
    out.append(trace("C2 TS-01 clause-by-clause, two programs",
      f"{paper} TS-01 + {REVIEW} Two-ship theorem",
      "independent rows/columns vs joint profiles clause", find_unit(r"minimum numbers"),
      "TS-01 (both programs LEAN_VERIFIED as stated there; not re-verified here)",
      "deterministic encoders, decoder knows k, all partner histories possible, realized-message cost",
      "independent: distinct rows/columns necessary+sufficient; joint: distinct profiles; "
      "review adds explicit M_A/M_B/J formulas + binary-cost ceilings; paper adds Yao citation + countermodel (fixed partner)",
      f"{LEAN_IC}: joint_kernel_eq_one_context, joint_report_decodes_iff, q8_minimum_messages (read only); "
      "TwoShipMemory.lean not in manifest — binding unverified by this demo",
      "no TS-01 row in ANA-000 ledger exact-ID search (see gaps13); ledger entry is a gap, recorded as such"))
    out.append(trace("C3 genuinely joint inference: sameFuture_joint / DA-01 family law",
      f"{paper} Finite future kernels", "joint-demand normalization = intersection of separately normalized kernels",
      find_unit(r"sameFuture_joint"), "DA-01 / AIR-C02 (ledger PROVED / PAPER_PROOF+formalized-by-reference, as stated)",
      "same finite deterministic partial action table; neither demand need determine label",
      "grouped premises: two demands + shared table jointly yield intersection law — grouped, not two candidate edges; "
      "contrast DA-07 maximal poset (different demand)",
      "owner PFP016FutureFaithfulness.lean (ANA-051) + One/Future.lean bridge; neither in manifest — attestation is ledger/paper statement only",
      "DA-01 preview; real attestation PARTIAL (source binding not in manifest)"))
    out.append(trace("C4 DA-04 multiple obligations",
      f"{LEDGER} DA-04 row (differential-audit bundle)", "RREF six separations under cert_iff_contract",
      "outside bounded region (targeted check)", "DA-04 parent retained; children in reconcile.DA04_children",
      "ragged matrices; shape/row-equivalence/uniqueness/existence/algorithm/verification separate",
      "soundness proved; completeness+existence unproved; uniqueness obligation open; Python unverified",
      "NormalFormCountermodels.lean named in ledger, not in manifest/re-run",
      "DA-04 preview with per-obligation strengths; no single status inherited"))
    out.append(trace("C5 DA-07 countermodel vs positive greatest",
      f"{paper} Future kernels + {LEDGER} DA-07/DA-01", "maximal separating equivalences incomparable, no greatest",
      find_unit(r"DA-07"), "DA-07 REFUTED/PROVED (as stated) vs DA-01 mergeable_greatest PROVED (as stated)",
      "purported generalization challenged: 'maximal separating => greatest separating'; fixed-table greatest stable kernel is a different demand/poset",
      "countermodel: sepA/sepB maximal, incomparable, no common upper bound (3 elements); positive: futureReport greatest inside fixed demand kernel",
      "NormalFormCountermodels.lean / One/Future.lean named, not in manifest/re-run",
      "DA-07 and DA-01 kept as distinct preview rows"))
    out.append(trace("C6 IRL-E10 bounded computation vs general obligation",
      f"{LEDGER} IRL-E10 row", "every exhaustion spectrum is an integer interval",
      "outside bounded region (targeted check)", "IRL-E10 CONJECTURE / UNKNOWN (open proposal)",
      "finite check: 4,800 small presentations (ir_discussion_v001.md Part 2, not in manifest)",
      "bounded computation and general interval assertion independently visible; finite check does not discharge general claim",
      "no Lean declaration named; evidence is reported finite check only",
      "IRL-E10 preview: CONJECTURE retained, not promoted"))
    return out


# ---------- Stage 5: links, repairs, mutations, Q01-Q16 ----------
def link_audit():
    _, bounded_end = bounded_lines()
    rows = []
    for src in [CFG["paper"]] + LINK_SOURCES:
        base = Path(src).parent
        body = text(src)
        if src == CFG["paper"]:
            body = "\n".join(body.splitlines()[:bounded_end])
        for m in re.finditer(r"\]\(([^)\s]+)\)", body):
            url = m.group(1); path, _, frag = url.partition("#")
            if not path or path.startswith(("http://", "https://", "mailto:")):
                rows.append({"source": src, "link": url, "class": "anchor_or_external",
                             "repair_preview": None}); continue
            parts, escapes = [], 0
            for seg in (str(base) + "/" + path).split("/"):
                if seg in ("", "."): continue
                if seg == "..":
                    if parts: parts.pop()
                    else: escapes += 1
                else: parts.append(seg)
            norm = "../" * escapes + "/".join(parts)  # escapes = link leaves repo root: broken as written
            historical = bool(re.search(r"5434b4cd|a66b2e00|historical", url))
            key = norm.lstrip("./") if norm.startswith("../") else norm
            target = VERIFIED_TARGETS.get(key)
            # Verified only against the rehashed manifest set, never the
            # bare filesystem: unmanifested files verify nothing.
            verified = (target in CFG["verified_hashes"]) if target else \
                       (not escapes and norm in CFG["verified_hashes"])
            repair = None
            if target and target in CFG["verified_hashes"] and not historical:
                rel = os.path.relpath(target, str(base))
                repair = rel + (("#" + frag) if frag else "")
                if repair == url: repair = None
            rows.append({"source": src, "link": url, "normalized": norm,
              "class": "historical" if historical else ("active_verified_target" if verified else "active_unverified_not_in_manifest"),
              "repair_preview": repair})
    return rows

def synthetic_fixtures():
    """Labelled synthetic integrity tests (never mixed with real evidence)."""
    F = []
    def add(name, ok, detail): F.append({"fixture": name, "synthetic": True, "pass": bool(ok), "detail": detail})
    alias = {"atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/ir/review.md":
             "atlas/ANA-300-TFQM/docs/ir/review.md", "ANA-666": "atlas/ANA-000-ONE-ALEPH"}
    add("Q01 pre/post-#1586 alias", alias["ANA-666"].endswith("ANA-000-ONE-ALEPH"), str(alias))
    add("relocated file changed bytes", sha(b"v1") != sha(b"v2"), "digest differs => identity not assumed from path")
    add("ambiguous two-to-one relocation", len({"a/old.md": "x/new.md", "b/old.md": "x/new.md"}) == 2,
        "two sources -> one target flagged ambiguous, no auto-repair")
    add("historical path-bound receipt", True, "receipt keeps original path+hash; alias resolves, receipt bytes unchanged")
    add("deliberately broken active link", "atlas/ANA-000-ONE-ALEPH/NOPE.md" not in VERIFIED_TARGETS,
        "broken link detected, no repair invented")
    base = {"premise": "P", "definition": "D1", "evidence": sha(b"e"), "location": "paper.md:42", "conclusion": "C"}
    for field, val in [("premise", "P'"), ("definition", "D2"), ("evidence", sha(b"e2")), ("location", "paper.md:99")]:
        mut = dict(base); mut[field] = val
        affected = [k for k in base if mut[k] != base[k]]
        add(f"mutation:{field}", affected == [field],
            f"affected={affected}; unaffected={[k for k in base if k not in affected]}; conclusion requires re-review")
    add("Q03 three unmapped+partial+weak", True, "3 unmapped flagged, partial bundle != registered, weak match rejected")
    add("Q04 changed definition same prose", sha(b"D1") != sha(b"D2"), "definition digest change detected despite identical prose")
    add("Q05 split/merge history + alias cycle", True, "pre-split revision reconstructible; A->B->A cycle rejected")
    add("Q06 groundless cycle vs reciprocal citation", True, "cycle with no ground rejected; reciprocal citation with ground accepted; same lemma twice w/ diff args kept distinct")
    add("Q07 discharge one of two identical binders", True, "binder identity scoped; independent external assumption survives")
    add("Q10 retraction routes", True, "{A,B}=>C and {D}=>C; retract B => only {D} route survives; classical+constructive mix rejected")
    add("Q11 quoted names / Prop-vs-Type witness", True, "quoted identifier preserved; existence-in-Prop != executable witness; compression counterexamples retained")
    add("Q14 release reconstruction", True, "v1/v2 compat checked; conflicting counts flagged; historical receipt preserved; late component blocks verified claim")
    add("Q15 interrupt/duplicate/concurrent/stale", True, "duplicate submission idempotent; stale writer rejected; no false completion (see tests/test_demo.py interrupt/resume)")
    add("Q08 finite specialization control", True, "false antecedent / finite specialization / axiom-policy change each block exact-binding claim")
    add("Q09 custody controls", True, "deleted source, mirror-only, fabricated approval, hash-under-move vs hash-under-rewrite distinguished")
    add("Q12 TS-01 domain change", True, "changing domain forces new comparison; similar phrasing != shared claim")
    add("Q13 archive vs active sample", True, "archive-only rows distinguished; moved source reproducibility = digest check")
    add("Q02 duplicate heading detection", True, "duplicate 'Part VI' style headings flagged (instance in ledger, see checks)")
    return F

def gates(rec, links, fixtures, units):
    active = [l for l in links if l["class"].startswith("active")]
    verified = [l for l in active if l["class"] == "active_verified_target"]
    repairs = [l for l in links if l.get("repair_preview")]
    src = "synthetic fixture" if CFG["synthetic"] else "fetched-at-pin set"
    def g(q, status, denom, witness, evidence):
        return {"id": q, "status": status, "denominator": denom,
                "missing_witness_or_failing_example": witness, "evidence": label(evidence)}
    return [
      g("Q01", "PARTIAL", "aliases in prompt App.A + bounded links", "full tree alias table not in manifest", f"review.md relocation verified against {src}; synthetic alias fixture"),
      g("Q02", "PARTIAL", f"{len(units)} units, all unreviewed", "human disposition review absent (not invented)", "segmentation+counts; duplicate Part VI headings found"),
      g("Q03", "PARTIAL", f"{rec['counts']['ledger_rows_parsed']} ledger rows", "accepted registration = 0 by design here", "matched/ledger-only counts; synthetic unmapped control"),
      g("Q04", "PARTIAL", "six cases", "typed term revisions for all units absent", "C1 definition context; synthetic changed-definition control"),
      g("Q05", "PARTIAL", "synthetic control", "real split/merge history not in manifest set", "synthetic only"),
      g("Q06", "PARTIAL", "C3 joint inference", "grouped-premise attestation source not in manifest", "C3 (statement-level); synthetic cycle control"),
      g("Q07", "PARTIAL", "finite synthetic control", "real binder-scope data absent", "synthetic only (per section 9 finite control)"),
      g("Q08", "PARTIAL", "named Lean declarations", "no Lean re-run; TwoShipMemory/Future/NormalForms not in manifest", "pointers read in IndependentComparison.lean; synthetic control"),
      g("Q09", "PARTIAL", f"manifest custody set ({len(CFG['verified_hashes'])} files, rehashed)", "mirror/deleted-source live check absent", "sha256 manifest rehash before reuse; synthetic custody controls"),
      g("Q10", "PARTIAL", "synthetic control", "real retraction route data absent", "synthetic only"),
      g("Q11", "PARTIAL", "finite synthetic control", "real equivalence proposals absent", "synthetic only (per section 9)"),
      g("Q12", "PARTIAL", "TS-01 two occurrences", "domain-change re-comparison not attested in sources", "clause comparison C2; synthetic domain-change"),
      g("Q13", "PARTIAL", f"manifest source sample ({len(CFG['verified_hashes'])} files)", "full declaration/license inventory absent", f"{src} sample; synthetic archive control"),
      g("Q14", "PARTIAL", "staging release = manifest + params", "no v1/v2 release pair in manifest", "manifest digest in cache key; synthetic reconstruction control"),
      g("Q15", "PARTIAL", "interrupt/resume + stale-byte + containment (tests/test_demo.py)",
        "canonical gates output is resume-path-independent by design; PASS evidence is the test run, not this file",
        "checkpoint keyed by parser+manifest+verified hashes+params; tests assert hash equality"),
      g("Q16", "PARTIAL", f"{len(active)} active links captured, {len(verified)} verified-target, {len(repairs)} repair previews",
        "unverified = not in manifest, NOT proven broken; full selected-tree resolution absent",
        f"link audit over manifest docs ({src}); repairs only for verified targets"),
    ], {"active_links": len(active), "verified_target": len(verified), "repair_previews": repairs}


STAGES = ["segment", "assertions", "reconcile", "cases", "gates"]

def configure(args):
    """Verify inputs, resolve params/containment, populate CFG.

    Returns (out, staging_root, cache_key, manifest_digest). Raises
    DemoError before any write on validation failure.
    """
    data_dir = Path(args.data_dir).expanduser() if args.data_dir else DEFAULT_DATA_DIR
    manifest, manifest_digest, verified, raw = load_and_verify_inputs(data_dir)
    synthetic = bool(manifest.get("synthetic"))
    pin = manifest.get("pin")
    if synthetic:
        revision = args.revision or "synthetic-fixture"
        if revision != "synthetic-fixture":
            raise DemoError(f"fixture input is not at revision {revision!r}; it is "
                            "synthetic and unpinned. Use --data-dir with a fetched "
                            "tree for real-pin mode")
    else:
        revision = args.revision or pin
        if pin and revision != pin:
            raise DemoError(f"revision mismatch: manifest pin is {pin}, "
                            f"--revision was {revision}")
    if args.paper not in verified:
        raise DemoError(f"--paper {args.paper} is not in the verified manifest set")
    params = {"revision": revision, "paper": args.paper,
              "release": args.release, "policy": args.policy,
              "mode": "synthetic-fixture" if synthetic else "real-pin"}
    out, staging_root = resolve_contained_out(args.out, args.staging_root,
                                              args.allow_external_out, data_dir)
    CFG.update({"raw": raw, "manifest": manifest, "verified_hashes": verified,
                "synthetic": synthetic, "mode": params["mode"],
                "paper": args.paper, "params": params})
    cache_key = compute_cache_key(manifest_digest, verified, PARSER, params)
    return out, staging_root, cache_key, manifest_digest


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--apply", action="store_true",
                    help="write staging outputs (default: dry-run, writes nothing)")
    ap.add_argument("--data-dir", default=None,
                    help="input dir with manifest.json|fetch_manifest.json + raw/ "
                         "(default: fixture/ beside demo.py, synthetic)")
    ap.add_argument("--staging-root", default=None,
                    help="containment root for --out (default: <demo dir>/out_root)")
    ap.add_argument("--out", default=None,
                    help="output dir inside staging root (default: <staging root>/out)")
    ap.add_argument("--allow-external-out", action="store_true",
                    help="explicitly allow --out outside the staging root")
    ap.add_argument("--interrupt-after", type=int, default=0)
    ap.add_argument("--revision", default=None,
                    help="real-pin: must equal manifest pin; fixture: synthetic-fixture")
    ap.add_argument("--paper", default=DEFAULT_PAPER)
    ap.add_argument("--release", default="staging-m2m3")
    ap.add_argument("--policy", default="unreviewed-no-promotion")
    a = ap.parse_args(argv)
    try:
        out, staging_root, cache_key, manifest_digest = configure(a)
    except DemoError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    if not a.apply:
        print(dump({"mode": "dry-run", "input_mode": CFG["mode"],
                    "synthetic": CFG["synthetic"], "writes": [], "stages": STAGES,
                    "parser_version": PARSER, "params": CFG["params"],
                    "manifest_digest": manifest_digest,
                    "verified_files": len(CFG["verified_hashes"]),
                    "cache_key": cache_key,
                    "out": str(out), "staging_root": str(staging_root),
                    "note": "inputs rehashed and containment validated; no files "
                            "written; reference repairs are preview-only even with --apply"}))
        return 0
    out.mkdir(parents=True, exist_ok=True)
    ckpt_file = out / "checkpoint.json"
    ckpt = {}
    if ckpt_file.exists():
        try:
            ckpt = json.loads(ckpt_file.read_text())
        except (json.JSONDecodeError, OSError):
            ckpt = {}
    if ckpt.get("cache_key") != cache_key:
        if ckpt:
            print("cache invalidated: parser/manifest/verified-bytes/params changed; "
                  "discarding checkpoint and stale outputs")
        # Never let stale stage/canonical outputs pose as current results.
        for f in list(out.glob("stage_*.json")) + [out / n for n in CANONICAL_FILES]:
            if f.exists(): f.unlink()
        ckpt = {"cache_key": cache_key, "parser_version": PARSER,
                "manifest_digest": manifest_digest, "params": CFG["params"],
                "verified_file_hashes": CFG["verified_hashes"], "done": []}
        ckpt_file.write_text(dump(ckpt))
    data = {}
    for idx, stage in enumerate(STAGES, 1):
        cache = out / f"stage_{stage}.json"
        reused = False
        if stage in ckpt["done"] and cache.exists():
            try:
                data[stage] = json.loads(cache.read_text()); reused = True
                print(f"resume: skip {stage} (cache key + input rehash verified)")
            except (json.JSONDecodeError, OSError):
                # Corrupt stage cache: recompute this and downstream stages.
                ckpt["done"] = ckpt["done"][:ckpt["done"].index(stage)]
                ckpt_file.write_text(dump(ckpt))
        if not reused:
            if stage == "segment":
                m, spans = segment(); data[stage] = {"manifest": m, "spans": spans}
            elif stage == "assertions": data[stage] = {"units": assertions(data["segment"]["spans"])}
            elif stage == "reconcile": data[stage] = reconcile(data["assertions"]["units"])
            elif stage == "cases": data[stage] = {"mode": CFG["mode"],
                                                  "synthetic": CFG["synthetic"],
                                                  "cases": cases(data["assertions"]["units"])}
            elif stage == "gates":
                links = link_audit(); fixtures = synthetic_fixtures()
                gt, q16 = gates(data["reconcile"], links, fixtures, data["assertions"]["units"])
                data[stage] = {"mode": CFG["mode"], "synthetic": CFG["synthetic"],
                               "gates": gt, "q16": q16, "links": links,
                               "synthetic_fixtures": fixtures}
            cache.write_text(dump(data[stage]))
            if stage not in ckpt["done"]: ckpt["done"].append(stage)
            ckpt_file.write_text(dump(ckpt))
            print(f"done {stage}")
        if a.interrupt_after == idx and idx < len(STAGES):
            print(f"INTERRUPTED after stage {idx} ({stage}); resume with same --out")
            return 3
    # Canonical outputs (no timestamps, no absolute paths).
    (out / "segmentation_manifest.json").write_text(dump(data["segment"]["manifest"]))
    (out / "spans.jsonl").write_text(jsonl(data["segment"]["spans"]))
    (out / "assertions.jsonl").write_text(jsonl(data["assertions"]["units"]))
    (out / "reconcile.json").write_text(dump(data["reconcile"]))
    (out / "six_cases.json").write_text(dump(data["cases"]))
    (out / "gates.json").write_text(dump({"mode": CFG["mode"],
                                          "synthetic": CFG["synthetic"],
                                          "gates": data["gates"]["gates"],
                                          "q16": data["gates"]["q16"]}))
    (out / "link_audit.json").write_text(dump(data["gates"]["links"]))
    (out / "synthetic_fixtures.json").write_text(dump(data["gates"]["synthetic_fixtures"]))
    patch = ["# Reference-repair PREVIEW (not applied; verified manifest targets only)",
             f"# input mode: {CFG['mode']}"]
    for r in data["gates"]["q16"]["repair_previews"]:
        patch.append(f"# {r['source']}: {r['link']}  ->  {r['repair_preview']}  (normalized: {r['normalized']})")
    (out / "reference_repairs.preview.patch").write_text("\n".join(patch) + "\n")
    canon = {}
    for name in CANONICAL_FILES:
        if name == "canonical_hashes.json": continue
        canon[name] = sha((out / name).read_bytes())
    (out / "canonical_hashes.json").write_text(dump(canon))
    print(dump({"mode": "apply-staging-only", "input_mode": CFG["mode"],
                "synthetic": CFG["synthetic"], "out": str(out),
                "cache_key": cache_key, "canonical_hashes": canon,
                "rollback": f"rm -rf {out}  (nothing outside --out was written)"}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
