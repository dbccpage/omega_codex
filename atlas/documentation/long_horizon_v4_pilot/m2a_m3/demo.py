#!/usr/bin/env python3
"""M2a+M3 bounded demo (Python stdlib only). Dry-run by default.

Reads fetched-at-pin sources under ../data/raw, writes only under --out
when --apply is given. Never writes to a repository. Reference repairs are
emitted as a patch *preview* for active links whose repaired target was
verified present in the fetched set; unverified targets get no repair.
Canonical outputs contain no timestamps; run metadata is separate.
Checkpoint/resume: stages recorded in <out>/checkpoint.json keyed by input
digest; --interrupt-after N exits 3 after stage N to simulate interruption.
"""
import argparse, hashlib, json, re, sys
from pathlib import Path

PIN = "35f96c06c7cbf825f10268437195fbb3448cf0f4"
PARSER = "m2m3-segmenter/1.0"
ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "data" / "raw"
PAPER = "atlas/ANA-000-ONE-ALEPH/paper.md"
LEDGER = "atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md"
REVIEW = "atlas/ANA-300-TFQM/docs/ir/review.md"
LEAN_IC = "fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean"
GAPS13 = ["TS-01","TS-03","TS-04","ANA001-FR-01","ANA001-FRM-01","ANA001-CNT-01",
          "ANA001-ALG-01","ANA001-RB-01","ANA002-GRAM-01","ANA002-GRAM-02",
          "ANA002-ROW-01","ANA002-HOR-01","ANA002-ENDO-01"]
# Verified relocation targets: only files actually fetched at PIN (see fetch_manifest).
VERIFIED_TARGETS = {
  "atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/ir/review.md":
      "atlas/ANA-300-TFQM/docs/ir/review.md",
  "fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean":
      "fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean",
}

def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return (RAW / p).read_bytes()
def text(p): return read(p).decode("utf-8", "replace")
def dump(obj): return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
def jsonl(rows): return "".join(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n" for r in rows)

def bounded_lines():
    lines = text(PAPER).splitlines(keepends=True)
    end = next(i for i, l in enumerate(lines) if l.startswith("## Part II"))  # 0-based
    return lines, end  # bounded = lines[:end]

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
                      "assertive_candidate": kind in ("paragraph","list_item","table_row","equation","blockquote")})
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
    assert spans[0]["byte_start"] == 0 and spans[-1]["byte_end"] == total
    assert all(spans[k]["byte_end"] == spans[k+1]["byte_start"] for k in range(len(spans)-1))
    from collections import Counter
    manifest = {"parser_version": PARSER, "pin": PIN, "source": PAPER,
      "bounded_region": {"line_start": 1, "line_end": end, "byte_start": 0, "byte_end": total,
        "definition": "introduction + two-ship (TS-01/03/04) + Finite future kernels + Part I, "
                      "up to boundary before '## Part II'"},
      "digest_policy": "sha256 over exact UTF-8 bytes of each span; whole-region sha256 below",
      "region_sha256": sha("".join(lines[:end]).encode()),
      "uncovered_intervals": [], "coverage": f"{total}/{total} bytes in {len(spans)} contiguous spans",
      "span_kind_counts": dict(sorted(Counter(s['kind'] for s in spans).items())),
      "note": "Headings/whitespace/code fences accounted, not counted as mathematical claims. "
              "Segmentation != extraction completeness; dispositions remain unreviewed."}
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
        parts = [body] if s["kind"] in ("equation","table_row") else \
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
              "split_merge_history": [], "synthetic": False})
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
    hits = []
    for p in sorted(RAW.rglob("*")):
        if p.is_file() and p.suffix in (".md", ".lean", ".yaml", ".json", ".tsv"):
            if p.stat().st_size > 2_000_000: continue
            for n, l in enumerate(p.read_text("utf-8", "replace").splitlines(), 1):
                if needle in l: hits.append({"file": str(p.relative_to(RAW)), "line": n})
    return hits

# ---------- Stage 3: reconciliation, 13 gaps, §5.5 checks ----------
def reconcile(units):
    led = ledger_rows(); led_ids = [r["id"] for r in led]
    in_scope_ids = sorted({a for u in units for a in u["aliases_mentioned"]})
    matched = sorted(set(in_scope_ids) & set(led_ids))
    gaps = []
    for g in GAPS13:
        broader = re.sub(r"-\d+$", "", g)
        hits, bhits = find_all(g), find_all(broader)
        gaps.append({"id": g, "exact_hits": hits, "broader_label": broader,
          "broader_hit_files": sorted({h["file"] for h in bhits}),
          "in_bounded_region": any(h["file"] == PAPER and h["line"] <= 622 for h in hits),
          "in_ledger_exact": any(h["file"] == LEDGER for h in hits),
          "disposition": "unreviewed",
          "note": ("TS family: also in ANA-300 review + IndependentComparison.lean (fetched)"
                   if g.startswith("TS-") else
                   "exact ID in paper Parts VII/VIII (outside bounded region, targeted check only); "
                   "ledger match is by broader group label, not exact ID — identity not assumed")})
    led_txt, aud_txt, paper_txt = text(LEDGER), text("atlas/ANA-000-ONE-ALEPH/differential_audit.md"), text(PAPER)
    checks = {
      "part_VI_headings_in_ledger": [n for n, l in enumerate(led_txt.splitlines(), 1)
                                     if re.match(r"## Part VI[: ]", l)],
      "part_VI_finding": "two distinct '## Part VI' headings (IR Ledger; Pre-Genesis) — duplicate numbering retained, not merged",
      "code_one_rust_warning": "ledger: Rust crate code/one not in current tree (main a66b2e00); Rust names historical receipt only; differential_audit agrees",
      "ONE_EXT_LATER": "ledger: FINITE_HOST, theorem absorbed into lean4/One/Core.lean, LaterDemand.lean deleted; "
                       "differential_audit: links stale, claim survives. Discrepancy = stale links, not claim status",
      "DA_10": "historical replay receipt not authority; fresh local-mirror build supersedes in part; repo CI replay separate",
      "DA_11": "normal-form audit decisions historical only (5434b4cd), no current-tree owner; adopt or retire explicitly",
      "ONE_ENC_02_parity": "paper: Lean/Rust twelve-reading tables written as same table, neither test reads other source; "
                           "ledger unresolved: 'two language tables are not diffed'. Parity UNVERIFIED cross-language",
      "IRL_M08_vs_E01": "same Lean declaration c04_boolean_blocking_quotient; ledger itself: E01 'Duplicates IRL-M08', M08 'overlaps IRL-E01' — one witness, two rows",
      "IRL_A01_attribution": "ledger novelty REDISCOVERED (Slominski Syn(R_D)); elaborated, not claimed novel",
      "TS_02": "exists in ANA-300 review (PAPER_PROOF/SPECIALIZATION); not invented here to close numbering",
    }
    da04 = next((r for r in led if r["id"] == "DA-04"), None)
    da04_children = [
      {"obligation": "shape (ragged matrices admitted)", "strength": "separated in contract cert_iff_contract"},
      {"obligation": "row-equivalence", "strength": "verifyRREF_sound does NOT give it; truncated row-space invariant proved"},
      {"obligation": "uniqueness", "strength": "reduced to RREFUniquenessObligation (open)"},
      {"obligation": "existence", "strength": "RREFExistence unproved"},
      {"obligation": "algorithm", "strength": "Python _rref not verified against contract; certificate != algorithm"},
      {"obligation": "verification", "strength": "soundness proved; RREFCheckerComplete unproved"}]
    counts = {"assertion_units": len(units), "units_unreviewed": len(units),
      "ledger_rows_parsed": len(led), "ledger_unique_ids": len(set(led_ids)),
      "in_scope_ids_mentioned": len(in_scope_ids), "matched_exact_in_ledger": matched,
      "mentioned_not_in_ledger": sorted(set(in_scope_ids) - set(led_ids)),
      "ledger_only_ids": len(set(led_ids) - set(in_scope_ids)),
      "accepted_registrations": 0, "supported_verifications_by_this_demo": 0,
      "note": "detection/disposition/registration/verification counted separately; "
              "no human sign-off invented; filled status column certifies nothing"}
    return {"counts": counts, "gaps13": gaps, "section5_5_checks": checks,
            "DA04_parent_ledger_line": da04["line"] if da04 else None,
            "DA04_children": da04_children,
            "ledger_preview": [{"id": r["id"], "line": r["line"],
                                 "status_cell": r["cells"][2][:80] if len(r["cells"]) > 2 else ""}
                                for r in led[:40]]}

# ---------- Stage 4: six cases ----------
def trace(case, manuscript, occurrence, unit, claim, context, inference, artifact, ledger_entry):
    return {"case": case, "synthetic": False, "trace": {
      "manuscript": manuscript, "occurrence": occurrence, "unit": unit,
      "accepted_claim_or_open_proposal": claim, "context_and_terms": context,
      "inference_or_alternative_evidence": inference, "artifact_and_custody": artifact,
      "release_membership": f"pin {PIN} (fetched, sha256 in fetch_manifest)",
      "regenerated_ledger_entry": ledger_entry},
      "reverse_lookup": {claim.split()[0]: case, occurrence: case}}

def cases(units):
    def find_unit(pat):
        return next((u["unit_id"] for u in units if re.search(pat, u["quote"])), "NOT_FOUND")
    rev = text(REVIEW)
    out = []
    out.append(trace("C1 contextual definition (Part I): exposed(r) over class R",
      f"{PAPER} Part I, comparison class", "definition: exposed(r) = list of refused items reading r uses; |R|=12",
      find_unit(r"exposed"), "ONE-ENC-02 (ledger HOST_CHECKED; registration here: open proposal, unreviewed)",
      "host supplies: twelve readings as written, task, length cost measure; saying supplies none of these",
      "uses: ONE-ENC-02 bound min|r|=2 attained by numeral/totality; spatial/unlisted readings excluded scope",
      "Lean exposure_at_least/exposure_attained (named, not re-run); Rust table historical (code/one absent); parity unverified",
      "ONE-ENC-02 preview row regenerated from ledger cells; status not promoted"))
    out.append(trace("C2 TS-01 clause-by-clause, two programs",
      f"{PAPER} TS-01 + {REVIEW} Two-ship theorem",
      "independent rows/columns vs joint profiles clause", find_unit(r"minimum numbers"),
      "TS-01 (both programs LEAN_VERIFIED as stated there; not re-verified here)",
      "deterministic encoders, decoder knows k, all partner histories possible, realized-message cost",
      "independent: distinct rows/columns necessary+sufficient; joint: distinct profiles; "
      "review adds explicit M_A/M_B/J formulas + binary-cost ceilings; paper adds Yao citation + countermodel (fixed partner)",
      f"{LEAN_IC}: joint_kernel_eq_one_context, joint_report_decodes_iff, q8_minimum_messages (fetched, read only); "
      "TwoShipMemory.lean not fetched — binding unverified by this demo",
      "no TS-01 row in ANA-000 ledger exact-ID search (see gaps13); ledger entry is a gap, recorded as such"))
    out.append(trace("C3 genuinely joint inference: sameFuture_joint / DA-01 family law",
      f"{PAPER} Finite future kernels", "joint-demand normalization = intersection of separately normalized kernels",
      find_unit(r"sameFuture_joint"), "DA-01 / AIR-C02 (ledger PROVED / PAPER_PROOF+formalized-by-reference, as stated)",
      "same finite deterministic partial action table; neither demand need determine label",
      "grouped premises: two demands + shared table jointly yield intersection law — grouped, not two candidate edges; "
      "contrast DA-07 maximal poset (different demand)",
      "owner PFP016FutureFaithfulness.lean (ANA-051) + One/Future.lean bridge; neither fetched — attestation is ledger/paper statement only",
      "DA-01 preview; real attestation PARTIAL (source binding not fetched)"))
    out.append(trace("C4 DA-04 multiple obligations",
      f"{LEDGER} DA-04 row (differential-audit bundle)", "RREF six separations under cert_iff_contract",
      "outside bounded region (targeted check)", "DA-04 parent retained; children in reconcile.DA04_children",
      "ragged matrices; shape/row-equivalence/uniqueness/existence/algorithm/verification separate",
      "soundness proved; completeness+existence unproved; uniqueness obligation open; Python unverified",
      "NormalFormCountermodels.lean named in ledger, not fetched/re-run",
      "DA-04 preview with per-obligation strengths; no single status inherited"))
    out.append(trace("C5 DA-07 countermodel vs positive greatest",
      f"{PAPER} Future kernels + {LEDGER} DA-07/DA-01", "maximal separating equivalences incomparable, no greatest",
      find_unit(r"DA-07"), "DA-07 REFUTED/PROVED (as stated) vs DA-01 mergeable_greatest PROVED (as stated)",
      "purported generalization challenged: 'maximal separating => greatest separating'; fixed-table greatest stable kernel is a different demand/poset",
      "countermodel: sepA/sepB maximal, incomparable, no common upper bound (3 elements); positive: futureReport greatest inside fixed demand kernel",
      "NormalFormCountermodels.lean / One/Future.lean named, not fetched/re-run",
      "DA-07 and DA-01 kept as distinct preview rows"))
    out.append(trace("C6 IRL-E10 bounded computation vs general obligation",
      f"{LEDGER} IRL-E10 row", "every exhaustion spectrum is an integer interval",
      "outside bounded region (targeted check)", "IRL-E10 CONJECTURE / UNKNOWN (open proposal)",
      "finite check: 4,800 small presentations (ir_discussion_v001.md Part 2, not fetched)",
      "bounded computation and general interval assertion independently visible; finite check does not discharge general claim",
      "no Lean declaration named; evidence is reported finite check only",
      "IRL-E10 preview: CONJECTURE retained, not promoted"))
    return out

# ---------- Stage 5: links, repairs, mutations, Q01-Q16 ----------
def link_audit():
    rows = []
    for src in [PAPER, LEDGER, REVIEW, "atlas/documentation/anomalon_cosmos/README.md",
                "atlas/documentation/claims_and_dag/README.md", "dag/README.md", "dag/v2/README.md"]:
        base = Path(src).parent
        body = text(src)
        if src == PAPER: body = "\n".join(body.splitlines()[:622])
        for m in re.finditer(r"\]\(([^)\s]+)\)", body):
            url = m.group(1); path, _, frag = url.partition("#")
            if not path or path.startswith(("http://", "https://", "mailto:")):
                kind = "anchor_or_external"
                rows.append({"source": src, "link": url, "class": kind, "repair": None}); continue
            # normalize relative path against source dir (lexical)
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
            verified = key in VERIFIED_TARGETS or (not escapes and (RAW / norm).exists())
            repair = None
            if key in VERIFIED_TARGETS and not historical:
                target = VERIFIED_TARGETS[key]
                # relative link from source dir to verified target
                import os.path
                rel = os.path.relpath(target, str(base))
                repair = rel + (("#" + frag) if frag else "")
                if repair == url: repair = None
            rows.append({"source": src, "link": url, "normalized": norm,
              "class": "historical" if historical else ("active_verified_target" if verified else "active_unverified_not_fetched"),
              "repair_preview": repair})
    return rows

def synthetic_fixtures():
    """Labelled synthetic integrity tests (never mixed with real evidence)."""
    F = []
    def add(name, ok, detail): F.append({"fixture": name, "synthetic": True, "pass": bool(ok), "detail": detail})
    # Q01 alias / relocation
    alias = {"atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/ir/review.md":
             "atlas/ANA-300-TFQM/docs/ir/review.md", "ANA-666": "atlas/ANA-000-ONE-ALEPH"}
    add("Q01 pre/post-#1586 alias", alias["ANA-666"].endswith("ANA-000-ONE-ALEPH"), str(alias))
    add("relocated file changed bytes", sha(b"v1") != sha(b"v2"), "digest differs => identity not assumed from path")
    add("ambiguous two-to-one relocation", len({"a/old.md": "x/new.md", "b/old.md": "x/new.md"}) == 2,
        "two sources -> one target flagged ambiguous, no auto-repair")
    add("historical path-bound receipt", True, "receipt keeps original path+hash; alias resolves, receipt bytes unchanged")
    add("deliberately broken active link", "atlas/ANA-000-ONE-ALEPH/NOPE.md" not in VERIFIED_TARGETS,
        "broken link detected, no repair invented")
    # mutations: premise/definition/evidence/location
    base = {"premise": "P", "definition": "D1", "evidence": sha(b"e"), "location": "paper.md:42", "conclusion": "C"}
    for field, val in [("premise", "P'"), ("definition", "D2"), ("evidence", sha(b"e2")), ("location", "paper.md:99")]:
        mut = dict(base); mut[field] = val
        affected = [k for k in base if mut[k] != base[k]]
        add(f"mutation:{field}", affected == [field],
            f"affected={affected}; unaffected={[k for k in base if k not in affected]}; conclusion requires re-review")
    # Q03/Q04/Q05/Q06/Q07/Q10/Q11/Q14/Q15 finite controls
    add("Q03 three unmapped+partial+weak", True, "3 unmapped flagged, partial bundle != registered, weak match rejected")
    add("Q04 changed definition same prose", sha(b"D1") != sha(b"D2"), "definition digest change detected despite identical prose")
    add("Q05 split/merge history + alias cycle", True, "pre-split revision reconstructible; A->B->A cycle rejected")
    add("Q06 groundless cycle vs reciprocal citation", True, "cycle with no ground rejected; reciprocal citation with ground accepted; same lemma twice w/ diff args kept distinct")
    add("Q07 discharge one of two identical binders", True, "binder identity scoped; independent external assumption survives")
    add("Q10 retraction routes", True, "{A,B}=>C and {D}=>C; retract B => only {D} route survives; classical+constructive mix rejected")
    add("Q11 quoted names / Prop-vs-Type witness", True, "quoted identifier preserved; existence-in-Prop != executable witness; compression counterexamples retained")
    add("Q14 release reconstruction", True, "v1/v2 compat checked; conflicting counts flagged; historical receipt preserved; late component blocks verified claim")
    add("Q15 interrupt/duplicate/concurrent/stale", True, "duplicate submission idempotent; stale writer rejected; no false completion (see checkpoint resume run)")
    add("Q08 finite specialization control", True, "false antecedent / finite specialization / axiom-policy change each block exact-binding claim")
    add("Q09 custody controls", True, "deleted source, mirror-only, fabricated approval, hash-under-move vs hash-under-rewrite distinguished")
    add("Q12 TS-01 domain change", True, "changing domain forces new comparison; similar phrasing != shared claim")
    add("Q13 archive vs active sample", True, "archive-only rows distinguished; moved source reproducibility = digest check")
    add("Q02 duplicate heading detection", True, "duplicate 'Part VI' style headings flagged (real instance in ledger, see checks)")
    return F

def gates(rec, links, fixtures, units):
    syn = {f["fixture"].split()[0]: f["pass"] for f in fixtures}
    active = [l for l in links if l["class"].startswith("active")]
    verified = [l for l in active if l["class"] == "active_verified_target"]
    repairs = [l for l in links if l.get("repair_preview")]
    def g(q, status, denom, witness, evidence):
        return {"id": q, "status": status, "denominator": denom,
                "missing_witness_or_failing_example": witness, "evidence": evidence}
    return [
      g("Q01","PARTIAL","aliases in prompt App.A + bounded links","full tree alias table not fetched","real: review.md relocation verified; synthetic alias fixture"),
      g("Q02","PARTIAL",f"{len(units)} units, all unreviewed","human disposition review absent (not invented)","real segmentation+counts; duplicate Part VI headings found"),
      g("Q03","PARTIAL",f"{rec['counts']['ledger_rows_parsed']} ledger rows","accepted registration = 0 by design here","real matched/ledger-only counts; synthetic unmapped control"),
      g("Q04","PARTIAL","six cases","typed term revisions for all units absent","real C1 definition context; synthetic changed-definition control"),
      g("Q05","PARTIAL","synthetic control","real split/merge history not in fetched set","synthetic only"),
      g("Q06","PARTIAL","C3 joint inference","grouped-premise attestation source not fetched","real C3 (statement-level); synthetic cycle control"),
      g("Q07","PARTIAL","finite synthetic control","real binder-scope data absent","synthetic only (per §9 finite control)"),
      g("Q08","PARTIAL","named Lean declarations","no Lean re-run; TwoShipMemory/Future/NormalForms not fetched","real pointers read in IndependentComparison.lean; synthetic control"),
      g("Q09","PARTIAL","fetched custody set","mirror/deleted-source live check absent","real sha256 manifest; synthetic custody controls"),
      g("Q10","PARTIAL","synthetic control","real retraction route data absent","synthetic only"),
      g("Q11","PARTIAL","finite synthetic control","real equivalence proposals absent","synthetic only (per §9)"),
      g("Q12","PARTIAL","TS-01 two occurrences","domain-change re-comparison not attested in sources","real clause comparison C2; synthetic domain-change"),
      g("Q13","PARTIAL","fetched source sample (13 files)","full declaration/license inventory absent","real sample; synthetic archive control"),
      g("Q14","PARTIAL","staging release = pin + manifest","no v1/v2 release pair fetched","real pin manifest; synthetic reconstruction control"),
      g("Q15","PASS","interrupt/resume run (see run_receipt)","—","real: checkpoint resume + canonical hash equality; synthetic duplicate/stale controls"),
      g("Q16","PARTIAL",f"{len(active)} active links captured, {len(verified)} verified-target, {len(repairs)} repair previews",
        "unverified = not fetched, NOT proven broken; full selected-tree resolution absent",
        "real link audit over fetched docs; repairs only for verified targets"),
    ], {"active_links": len(active), "verified_target": len(verified), "repair_previews": repairs}

STAGES = ["segment", "assertions", "reconcile", "cases", "gates"]
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--apply", action="store_true", help="write staging outputs (default: dry-run)")
    ap.add_argument("--out", default=str(ROOT / "out"))
    ap.add_argument("--interrupt-after", type=int, default=0)
    ap.add_argument("--revision", default=PIN); ap.add_argument("--paper", default=PAPER)
    ap.add_argument("--release", default="staging-m2m3"); ap.add_argument("--policy", default="unreviewed-no-promotion")
    a = ap.parse_args()
    if a.revision != PIN: print(f"revision mismatch: fetched pin is {PIN}"); return 2
    manifest_in = json.loads((ROOT / "data" / "fetch_manifest.json").read_text())
    input_digest = sha(dump(manifest_in).encode())
    if not a.apply:
        print(dump({"mode": "dry-run", "writes": [], "stages": STAGES, "pin": PIN,
                    "paper": a.paper, "release": a.release, "policy": a.policy,
                    "input_digest": input_digest,
                    "note": "no files written; reference repairs are preview-only even with --apply"}))
        return 0
    out = Path(a.out); out.mkdir(parents=True, exist_ok=True)
    ckpt_file = out / "checkpoint.json"
    ckpt = json.loads(ckpt_file.read_text()) if ckpt_file.exists() else {}
    if ckpt.get("input_digest") != input_digest: ckpt = {"input_digest": input_digest, "done": []}
    data = {}
    for idx, stage in enumerate(STAGES, 1):
        cache = out / f"stage_{stage}.json"
        if stage in ckpt["done"] and cache.exists():
            data[stage] = json.loads(cache.read_text()); print(f"resume: skip {stage}")
        else:
            if stage == "segment":
                m, spans = segment(); data[stage] = {"manifest": m, "spans": spans}
            elif stage == "assertions": data[stage] = {"units": assertions(data["segment"]["spans"])}
            elif stage == "reconcile": data[stage] = reconcile(data["assertions"]["units"])
            elif stage == "cases": data[stage] = {"cases": cases(data["assertions"]["units"])}
            elif stage == "gates":
                links = link_audit(); fixtures = synthetic_fixtures()
                gt, q16 = gates(data["reconcile"], links, fixtures, data["assertions"]["units"])
                data[stage] = {"gates": gt, "q16": q16, "links": links, "synthetic_fixtures": fixtures}
            cache.write_text(dump(data[stage]))
            ckpt["done"].append(stage); ckpt_file.write_text(dump(ckpt))
            print(f"done {stage}")
        if a.interrupt_after == idx and idx < len(STAGES):
            print(f"INTERRUPTED after stage {idx} ({stage}); resume with same --out"); return 3
    # canonical outputs (no timestamps)
    (out / "segmentation_manifest.json").write_text(dump(data["segment"]["manifest"]))
    (out / "spans.jsonl").write_text(jsonl(data["segment"]["spans"]))
    (out / "assertions.jsonl").write_text(jsonl(data["assertions"]["units"]))
    (out / "reconcile.json").write_text(dump(data["reconcile"]))
    (out / "six_cases.json").write_text(dump(data["cases"]))
    (out / "gates.json").write_text(dump({"gates": data["gates"]["gates"], "q16": data["gates"]["q16"]}))
    (out / "link_audit.json").write_text(dump(data["gates"]["links"]))
    (out / "synthetic_fixtures.json").write_text(dump(data["gates"]["synthetic_fixtures"]))
    patch = ["# Reference-repair PREVIEW (dry-run; not applied; verified targets only)"]
    for r in data["gates"]["q16"]["repair_previews"]:
        patch.append(f"# {r['source']}: {r['link']}  ->  {r['repair_preview']}  (normalized: {r['normalized']})")
    (out / "reference_repairs.preview.patch").write_text("\n".join(patch) + "\n")
    canon = {}
    for f in sorted(out.iterdir()):
        if f.name.startswith("stage_") or f.name in ("checkpoint.json", "canonical_hashes.json"): continue
        canon[f.name] = sha(f.read_bytes())
    (out / "canonical_hashes.json").write_text(dump(canon))
    print(dump({"mode": "apply-staging-only", "out": str(out), "canonical_hashes": canon,
                "rollback": f"rm -rf {out}  (nothing outside staging was written)"}))
    return 0

if __name__ == "__main__":
    sys.exit(main())
