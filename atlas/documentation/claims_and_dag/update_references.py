#!/usr/bin/env python3
"""Reference repair for three omega_codex trees. Dry-run by default.

Scope (only these trees are ever written):
  atlas/documentation/claims_and_dag
  atlas/documentation/anomalon_cosmos
  dag

Classification per reference occurrence:
  RESOLVES              target exists as cited; untouched
  MOVED_UPDATED         proven move, reference rewritten (see proof rules)
  HISTORICAL_RETAINED   provenance/changelog/historical-column/pinned-SHA
                        reference; never rewritten
  EXTERNAL_UNCHECKED    non-omega_codex URL; never rewritten, not verified
  GENERATED_RETAINED    in a generated file; fix belongs in its generator
  UNRESOLVABLE          no proven current target; ledgered, content kept
                        (unique-basename candidates are listed, not applied)

Evidence classes for MOVED (a basename match alone is never proof, and
only EXACT_RENAME is individually witnessed; the rest are inference and
must never be reported as proven relocation):
  EXACT_RENAME              git exact-rename history (--diff-filter=R
                            --find-renames=100%) maps this old path to an
                            existing new path. Similarity renames with
                            edits are not claimed.
  INFERRED_DIR_PREFIX       directory-prefix rename derived from a file
                            rename under that prefix; result exists.
  INFERRED_DIR_VOTE         >=3 exact renames under a prefix, >=90%
                            agreeing on the new prefix, result exists.
                            A 90% directory agreement does not establish
                            that this file is in the agreeing majority.
  INFERRED_ANCESTOR_REBASE  relative reference resolving uniquely from
                            exactly one ancestor directory; rewritten
                            relative to the citing file's directory.
  CONTENT_MATCH             not produced by this tool; reserved for
                            independently established content identity
                            (e.g. a recorded SHA-256 matching the
                            destination, which validates relocation of
                            that source only, not fresh verification).
Historical execution records, evidence directories, logs, verification
receipts and SHA-256-bound artifacts are HISTORICAL_RETAINED and never
rewritten: rewriting them changes what the historical execution
reported. Current relocated paths belong in a separate audit ledger.

Never changes claim text/statuses: only the reference token itself is
replaced, in place, preserving anchor/query suffixes.

Refuses: dirty working tree, HEAD != --base (re-pin and re-run instead),
non-git directory. Writes only under the three trees, only with --apply.
Ledger + summary are written to --out (default ./reference_update_out),
outside the repo trees unless you point it inside one.
"""
import argparse, bisect, csv, json, os, posixpath, re, subprocess, sys
from collections import Counter, defaultdict

TREES = ["atlas/documentation/claims_and_dag",
         "atlas/documentation/anomalon_cosmos", "dag"]
BINARY_EXT = {".pdf", ".png", ".jpg", ".jpeg", ".gif", ".zip", ".olean",
              ".exe", ".dll", ".so", ".pyc", ".ico", ".woff", ".woff2"}
HIST_FILE = re.compile(r"(change_?log|provenance|receipt|history|historical|execution|evidence|verification|verified_results|manifest|sha256|\.log$)", re.I)
HIST_DIR = re.compile(r"(^|/)(legacy[^/]*|archive|[^/]*\d{4}-\d{2}-\d{2}[^/]*)(/|$)")
RELOCATION_FILE = re.compile(r"(relocation|placement)", re.I)
GENERATED_FILES = re.compile(
    r"(^dag/taxonomy/[^/]+\.(tsv|json)$|tripartite_correspondence_audit\.|"
    r"test_gap_catalog\.|derivation_files\.|reconstruction_[^/]*\.(tsv|html|svg|json)$|"
    r"atlas_claim_(ledger|map)\.|evidence_map\.json$|source_graphs[^/]*\.json$|"
    r"(tfqm|atlas)/derivation_dag\.json$|derivations_ir\.yaml$|"
    r"derivation_layout\.tsv$|derivations_layout\.(json|md)$|codex_spine\.json$|"
    r"build_dag_inputs\.json$)")
HIST_LINE = re.compile(r"\b(formerly|previously|moved from|renamed from|"
                       r"originally at|historical|removed on|"
                       r"was at|old path|earlier path)\b", re.I)
HIST_COL = re.compile(r"(historical|former|original|provenance|previous|old_)", re.I)
RELOC_HIST_COL = re.compile(r"^(source|path|old.*|former.*|original.*|historical.*)$", re.I)
GENERATED = re.compile(r"(generated (by|file|at)|do not edit|auto-?generated|"
                       r"regenerate (via|with)|\"generated_at\")", re.I)
MD_LINK = re.compile(r"\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
URL = re.compile(r"https?://[^\s)\"'<>`]+")
# bare path-like token: at least one slash, plausible path chars, optional :line
BARE = re.compile(r"(?<![\w/.:-])((?:\.{1,2}/)?[A-Za-z0-9_][A-Za-z0-9_.\-]*(?:/[A-Za-z0-9_.\-]+)+/?)"
                  r"(?::(\d+)(?:-\d+)?)?(?![\w/-])")
GH_OMEGA = re.compile(r"^https://github\.com/dbccpage/omega_codex/(blob|tree)/([^/]+)/(.+)$")

def git(repo, *args):
    r = subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"git {' '.join(args)} failed: {r.stderr.strip()[:400]}")
    return r.stdout

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--base", required=True, help="expected HEAD SHA (full)")
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--allow-dirty", action="store_true", help="second-pass/verification on an already-applied tree")
    ap.add_argument("--include-generated", action="store_true",
                    help="also rewrite generated files (default: ledger only)")
    ap.add_argument("--out", default="reference_update_out")
    a = ap.parse_args()
    repo = os.path.abspath(a.repo)
    head = git(repo, "rev-parse", "HEAD").strip()
    if head != a.base:
        raise SystemExit(f"REFUSE wrong base: HEAD={head} expected={a.base}. "
                         "Re-pin, re-inventory, re-run.")
    if not a.allow_dirty and git(repo, "status", "--porcelain").strip():
        raise SystemExit("REFUSE dirty working tree.")

    all_paths = [p for p in git(repo, "ls-files").splitlines() if p]
    path_set = set(all_paths)
    dir_set = set()
    for p in all_paths:
        d = posixpath.dirname(p)
        while d:
            dir_set.add(d); d = posixpath.dirname(d)
    exists = lambda p: p in path_set or p.rstrip("/") in dir_set
    top_dirs = {p.split("/")[0] for p in all_paths}
    by_basename = defaultdict(list)
    for p in all_paths:
        by_basename[posixpath.basename(p)].append(p)

    # rename map from history: old -> newest new (walk newest first, keep first)
    renames = {}
    out = git(repo, "log", "--all", "--diff-filter=R", "--name-status",
              "--format=%H", "--find-renames=100%")
    for line in out.splitlines():
        parts = line.split("\t")
        if len(parts) == 3 and parts[0].startswith("R"):
            old, new = parts[1], parts[2]
            renames.setdefault(old, new)
    dir_renames = {}
    for o, n in renames.items():
        od, nd = posixpath.dirname(o), posixpath.dirname(n)
        if od and nd and od != nd:
            dir_renames.setdefault(od, nd)
    _sorted_renames = sorted(renames.items())
    _olds = [o for o, _ in _sorted_renames]
    _dir_vote_cache = {}
    def dir_vote_target(old):
        # Directory moved, file edited: >=3 exact renames under old's ancestor
        # prefix D preserving suffix, >=90% agreeing on new prefix, result exists.
        parts = old.split("/")
        for i in range(len(parts), 0, -1):
            D = "/".join(parts[:i]); suffix = "/".join(parts[i:])
            if D in _dir_vote_cache:
                nd = _dir_vote_cache[D]
            else:
                lo = bisect.bisect_left(_olds, D + "/")
                hi = bisect.bisect_left(_olds, D + "0")
                votes = Counter()
                for o, n in _sorted_renames[lo:hi]:
                    suf = o[len(D) + 1:]
                    if n.endswith("/" + suf):
                        votes[n[:-(len(suf) + 1)]] += 1
                nd = None
                if votes:
                    top, cnt = votes.most_common(1)[0]
                    if cnt >= 3 and cnt >= 0.9 * sum(votes.values()):
                        nd = top
                _dir_vote_cache[D] = nd
            if nd:
                cand = nd + ("/" + suffix if suffix else "")
                if exists(cand):
                    return cand
        return None
    # follow chains to a currently-existing target
    def rename_target(old):
        """Return (target, evidence_class) or (None, None)."""
        seen, cur = set(), old
        while cur in renames and cur not in seen:
            seen.add(cur); cur = renames[cur]
            if exists(cur):
                return cur, "EXACT_RENAME"
        # directory-prefix rename derived from file renames (inference)
        parts = old.split("/")
        for i in range(len(parts) - 1, 0, -1):
            od = "/".join(parts[:i])
            if od in dir_renames:
                cand = dir_renames[od] + old[len(od):]
                if exists(cand):
                    return cand, "INFERRED_DIR_PREFIX"
        t = dir_vote_target(old)
        return (t, "INFERRED_DIR_VOTE") if t else (None, None)

    _cache = {}
    def classify(citing, raw, line_text, hist_col):
        _k = (posixpath.dirname(citing), raw, hist_col,
              bool(HIST_FILE.search(citing) or HIST_DIR.search(citing)),
              bool(HIST_LINE.search(line_text.replace(raw, ''))))
        if _k in _cache: return _cache[_k]
        r = _classify(citing, raw, line_text, hist_col)
        _cache[_k] = r; return r
    def _classify(citing, raw, line_text, hist_col):
        """Return (class, new_token_or_None, note). raw excludes anchor."""
        if raw.startswith(("http://", "https://")):
            m = GH_OMEGA.match(raw)
            if not m:
                return "EXTERNAL_UNCHECKED", None, ""
            ref, path = m.group(2), m.group(3).rstrip("/")
            if re.fullmatch(r"[0-9a-f]{7,40}", ref):
                return "HISTORICAL_RETAINED", None, "pinned-SHA URL"
            if exists(path):
                return "RESOLVES", None, ""
            t, ev = rename_target(path)
            if t:
                return "MOVED_UPDATED", raw.replace("/" + path, "/" + t), ev
            return "UNRESOLVABLE", None, cand_note(path)
        if raw.startswith(("#", "mailto:", "data:")):
            return "RESOLVES", None, "anchor/mail"
        path = raw.split("#")[0].split("?")[0]
        if not path:
            return "RESOLVES", None, "anchor only"
        hist = hist_col or HIST_FILE.search(citing) or HIST_DIR.search(citing) or HIST_LINE.search(line_text.replace(raw, ''))
        citing_dir = posixpath.dirname(citing)
        is_rel = path.startswith((".", "..")) or \
            path.split("/")[0] not in top_dirs
        # resolution attempts
        if path.startswith("/"):
            cand = path.lstrip("/")
            if exists(cand):
                return "RESOLVES", None, ""
        elif path.startswith(("./", "../")) or is_rel:
            joined = posixpath.normpath(posixpath.join(citing_dir, path))
            if exists(joined):
                return "RESOLVES", None, ""
            # ancestor rebase (proof rule 2): unique ancestor that resolves
            hits, anc = [], citing_dir
            while True:
                anc = posixpath.dirname(anc)
                j = posixpath.normpath(posixpath.join(anc, path)) if anc \
                    else posixpath.normpath(path)
                if exists(j):
                    hits.append(j)
                if not anc:
                    break
            hits = sorted(set(hits))
            if len(hits) == 1:
                if hist:
                    return "HISTORICAL_RETAINED", None, "would rebase to " + hits[0]
                new_rel = posixpath.relpath(hits[0], citing_dir or ".")
                if path.endswith("/") and not new_rel.endswith("/"):
                    new_rel += "/"
                return "MOVED_UPDATED", new_rel, "INFERRED_ANCESTOR_REBASE -> " + hits[0]
            if len(hits) > 1:
                return "UNRESOLVABLE", None, "ambiguous ancestors: " + ";".join(hits)
            t, ev = rename_target(joined)
            if not t:
                t, ev = rename_target(path)
            if not t:
                anc = citing_dir
                while anc and not t:
                    anc = posixpath.dirname(anc)
                    t, ev = rename_target(posixpath.normpath(
                        posixpath.join(anc, path)) if anc else path)
            if t:
                if hist:
                    return "HISTORICAL_RETAINED", None, ev + " to " + t
                return "MOVED_UPDATED", posixpath.relpath(t, citing_dir or "."), \
                    ev + " -> " + t
            return ("HISTORICAL_RETAINED" if hist else "UNRESOLVABLE"), None, \
                cand_note(joined)
        else:  # root-relative path token
            if exists(path.rstrip("/")):
                return "RESOLVES", None, ""
            t, ev = rename_target(path.rstrip("/"))
            if t:
                if hist:
                    return "HISTORICAL_RETAINED", None, ev + " to " + t
                return "MOVED_UPDATED", t + ("/" if path.endswith("/") else ""), ev
            return ("HISTORICAL_RETAINED" if hist else "UNRESOLVABLE"), None, \
                cand_note(path)

    def cand_note(path):
        c = by_basename.get(posixpath.basename(path.rstrip("/")), [])
        return ("unique-basename candidate (not proof): " + c[0]) if len(c) == 1 \
            else (f"{len(c)} basename matches" if c else "no basename match")

    rows, counts, changed = [], Counter(), {}
    tree_of = lambda p: next(t for t in TREES if p == t or p.startswith(t + "/"))
    for citing in sorted(p for p in all_paths
                         if any(p.startswith(t + "/") for t in TREES)):
        if posixpath.splitext(citing)[1].lower() in BINARY_EXT:
            counts[(tree_of(citing), "BINARY_UNCHECKED")] += 1
            continue
        full = os.path.join(repo, citing)
        try:
            text = open(full, encoding="utf-8").read()
        except (UnicodeDecodeError, OSError) as e:
            counts[(tree_of(citing), "UNREADABLE")] += 1
            rows.append([citing, 0, "", "UNREADABLE", "", str(e)[:120]])
            continue
        generated = bool(GENERATED.search(text[:4000]) or GENERATED_FILES.search(citing))
        # hash-bound verification receipts and this tool's own fixture are
        # historical records regardless of filename
        hash_bound = '"source_sha256"' in text or citing.endswith(
            ("update_references.py", "test_fixture.sh"))
        lines = text.split("\n")
        # TSV/CSV historical columns (by header)
        hist_cols = set()
        if citing.endswith((".tsv", ".csv")) and lines:
            sep = "\t" if citing.endswith(".tsv") else ","
            for i, h in enumerate(lines[0].split(sep)):
                if HIST_COL.search(h) or (RELOCATION_FILE.search(citing)
                                          and RELOC_HIST_COL.search(h.strip())):
                    hist_cols.add(i)
        edits = []  # (line_idx, old_token, new_token)
        in_tfqm = False
        seen_spans = defaultdict(list)
        for li, line in enumerate(lines):
            if "TFQM integrated edition begins" in line: in_tfqm = True
            line_hist = in_tfqm or hash_bound or bool(re.search(r'sha256', line, re.I))
            if "TFQM integrated edition ends" in line: in_tfqm = False
            found = []  # (start, end, raw)
            for m in MD_LINK.finditer(line):
                found.append((m.start(1), m.end(1), m.group(1)))
            for m in URL.finditer(line):
                if not any(s <= m.start() < e for s, e, _ in found):
                    found.append((m.start(), m.end(), m.group(0).rstrip(".,;")))
            for m in BARE.finditer(line):
                tok = m.group(1)
                if "/" not in tok or tok.startswith(("http", "www.")):
                    continue
                if any(s <= m.start(1) < e for s, e, _ in found):
                    continue
                # require a known top-level dir, ./ ../, or a file extension
                top = tok.lstrip("./").split("/")[0]
                if not (tok.startswith(("./", "../")) or
                        top in top_dirs or
                        re.search(r"\.[A-Za-z0-9]{1,8}/?$", tok)):
                    continue
                found.append((m.start(1), m.end(1), tok))
            for s, e, raw in sorted(found):
                hist_col = line_hist
                if hist_cols:
                    sep = "\t" if citing.endswith(".tsv") else ","
                    col = line[:s].count(sep)
                    hist_col = hist_col or col in hist_cols
                if citing.endswith(".json") and re.search(
                        r'"(historical|former|original|provenance)[^"]*"\s*:\s*"?[^"]*$',
                        line[:s]):
                    hist_col = True
                anchor = ""
                core = raw
                if not raw.startswith("http") and "#" in raw:
                    core, anchor = raw.split("#", 1); anchor = "#" + anchor
                cls, new, note = classify(citing, core, line, hist_col)
                if cls == "MOVED_UPDATED" and generated:
                    if a.include_generated:
                        cls = "MOVED_UPDATED_GENERATED"
                        note = "generated artifact, direct edit (generator fenced); " + note
                    else:
                        cls, note = "GENERATED_RETAINED", "fix in generator; would -> " + str(new)
                        new = None
                counts[(tree_of(citing), cls)] += 1
                if cls != "RESOLVES":
                    rows.append([citing, li + 1, raw, cls,
                                 (new + anchor) if new else "", note])
                if new:
                    edits.append((li, s, e, raw, new + anchor))
        if edits:
            for li, s, e, raw, new in sorted(edits, reverse=True):
                assert lines[li][s:e] == raw, (citing, li, raw)
                lines[li] = lines[li][:s] + new + lines[li][e:]
            changed[citing] = "\n".join(lines)

    os.makedirs(a.out, exist_ok=True)
    with open(os.path.join(a.out, "reference_ledger.tsv"), "w", newline="") as f:
        w = csv.writer(f, delimiter="\t")
        w.writerow(["citing_file", "line", "reference", "class",
                    "replacement", "note"])
        w.writerows(rows)
    summary = {"base": a.base, "apply": a.apply,
               "counts": {f"{t}|{c}": n for (t, c), n in sorted(counts.items())},
               "files_changed": sorted(changed),
               "rename_records": len(renames)}
    json.dump(summary, open(os.path.join(a.out, "summary.json"), "w"), indent=1)
    print(json.dumps(summary, indent=1))
    if a.apply:
        for path, text in changed.items():
            assert any(path.startswith(t + "/") for t in TREES), path
            open(os.path.join(repo, path), "w", encoding="utf-8").write(text)
        print(f"APPLIED {len(changed)} files. Review git diff before committing.")
    else:
        print(f"DRY-RUN: {len(changed)} files would change. Re-run with --apply.")

if __name__ == "__main__":
    main()
