"""Score a pilot file. Usage: python analyse_pilot.py results.jsonl [...] [--items items.tsv]

Reports AUROC for each measure and paired bootstrap intervals for the state
against the ordinary-probability measures. Failed items are counted, not hidden.
With --items, question length is scored too: short questions are more often
marked ambiguous in CLAMBER, so a measure must beat length to be of use.
"""

import json
import random
import sys

MEASURES = ["state_bits", "diagonal_bits", "cluster_bits", "direct_rating"]
LENGTH = "fewer_words"
TERMS = ["sampler", "feature_map", "judge"]  # rows from earlier runners lack these


def add_length(rows, items):
    """Attach minus the word count of each question, read from the items file."""
    words = {}
    for line in items:
        index, _, _, question, *_ = line.rstrip("\n").split("\t")
        words[int(index)] = len(question.split())
    missing = [r["index"] for r in rows if int(r["index"]) not in words]
    if missing:
        raise SystemExit(f"items file lacks {missing}")
    return [{**r, LENGTH: -words[int(r["index"])]} for r in rows]


def auroc(scores, labels):
    pos = [s for s, y in zip(scores, labels) if y]
    neg = [s for s, y in zip(scores, labels) if not y]
    if not pos or not neg:
        return float("nan")
    wins = sum((p > n) + 0.5 * (p == n) for p in pos for n in neg)
    return wins / (len(pos) * len(neg))


def bootstrap(rows, a, b, draws=2000, seed=1):
    """95% interval for AUROC(a) - AUROC(b), resampling within each label."""
    rng = random.Random(seed)
    groups = [[r for r in rows if r["label"] == y] for y in (0, 1)]
    out = []
    for _ in range(draws):
        s = [rng.choice(g) for g in groups for _ in g]
        y = [r["label"] for r in s]
        out.append(auroc([r[a] for r in s], y) - auroc([r[b] for r in s], y))
    out.sort()
    return out[int(0.025 * draws)], out[int(0.975 * draws)]


def check(rows):
    """One row per item, all made on the same terms. Otherwise refuse to score."""
    seen = set()
    for r in rows:
        if r["index"] in seen:
            raise SystemExit(f"item {r['index']} has more than one row; keep one run per item")
        seen.add(r["index"])
    terms = {(r["model"], r["k"], r.get("reasoning_off", "none"), *(r.get(t) for t in TERMS)) for r in rows}
    if len(terms) > 1:
        raise SystemExit("rows differ in model, number of readings, reasoning setting, sampler, feature map or judge")


def report(rows):
    check(rows)
    good = [r for r in rows if "error" not in r]
    lines = [f"items {len(rows)}, measured {len(good)}, failed {len(rows) - len(good)}"]
    if any(t not in r for r in rows for t in TERMS):
        lines.append("warning: these rows do not record sampler, feature map or judge, so their terms are unchecked")
    for r in rows:
        if "error" in r:
            lines.append(f"  failed {r['index']}: {r['error'][:100]}")
    for y, name in ((1, "ambiguous"), (0, "clear")):
        lines.append(f"  failed among {name}: {sum(r['label'] == y and 'error' in r for r in rows)}")
    if not good:
        return lines
    labels = [r["label"] for r in good]
    lines.append(f"ambiguous {sum(labels)}, clear {len(labels) - sum(labels)}")
    one = sum(r["groups"] == 1 for r in good)
    lines.append(f"all readings in one group: {one} of {len(good)}; identical wording: {sum(r['distinct_texts'] == 1 for r in good)}")
    measures = MEASURES + ([LENGTH] if LENGTH in good[0] else [])
    for m in measures:
        lines.append(f"AUROC {m}: {auroc([r[m] for r in good], labels):.3f}")
    for b in measures[1:]:
        lo, hi = bootstrap(good, "state_bits", b)
        lines.append(f"state minus {b}: 95% interval {lo:+.3f} to {hi:+.3f}")
    return lines


if __name__ == "__main__":
    paths, items = sys.argv[1:], None
    if "--items" in paths:
        at = paths.index("--items")
        items = paths[at + 1]
        del paths[at:at + 2]
    data = [json.loads(line) for path in paths for line in open(path, encoding="utf-8")]
    if items:
        data = add_length(data, open(items, encoding="utf-8"))
    print("\n".join(report(data)))
