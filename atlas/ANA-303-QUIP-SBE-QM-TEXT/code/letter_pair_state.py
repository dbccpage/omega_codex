"""Rebuild the archived SBE state (28 or 364 dimensions) and test what it sees.

Usage: python letter_pair_state.py REPO_ROOT [clamber_benchmark.jsonl]

Needs numpy. The hash was recovered by fitting the saved runs in
experiments/omega_engine/.intelligence/.narratives; the original Rust source
of the 364-dimensional version was not found.
"""

import glob
import json
import os
import re
import sys

import numpy as np


def bin_of(c, dim):
    if c.isascii() and c.isalpha():
        return ord(c.lower()) - 97
    if c == " ":
        return 26
    return 27 if dim == 28 else 28 + ord(c) * 2654435761 % (dim - 28)


def state(text, dim=364):
    """Letter-pair counts F, then M = (F+F')/2 + i(F-F')/2, then M*M / trace."""
    b = [bin_of(c, dim) for c in text]
    pairs = np.zeros((dim, dim))
    np.add.at(pairs, (b[:-1], b[1:]), 1)
    m = (pairs + pairs.T) / 2 + 1j * (pairs - pairs.T) / 2
    g = m.conj().T @ m
    return g / np.trace(g).real


def purity(r):
    return float((np.abs(r) ** 2).sum())


def coherence(r):
    return float(np.abs(r).sum() - np.trace(r).real)


def entropy(r):
    used = np.flatnonzero(np.abs(r).sum(0))
    w = np.linalg.eigvalsh(r[np.ix_(used, used)])
    w = w[w > 1e-14]
    return float(-(w * np.log2(w)).sum())


def distance(a, b):
    return float(np.abs(np.linalg.eigvalsh(state(a) - state(b))).sum() / 2)


def auroc(scores, labels):
    x, y = np.round(np.asarray(scores, float), 10), np.asarray(labels)
    _, inv, n = np.unique(x, return_inverse=True, return_counts=True)
    ranks = (np.cumsum(n) - (n - 1) / 2)[inv]
    pos = int(y.sum())
    return float((ranks[y == 1].sum() - pos * (pos + 1) / 2) / (pos * (len(y) - pos)))


def saved_runs(root):
    """Distinct saved prompts shorter than the 2,000-character display cut."""
    seen = {}
    folder = os.path.join(root, "experiments/omega_engine/.intelligence/.narratives/*.md")
    head = r"\*\*Dimension:\*\* 364×364 \| \*\*Purity:\*\* ([\d.]+) \| \*\*Entropy:\*\* ([\d.]+) bits \| \*\*L1 Coherence:\*\* ([\d.]+)"
    for path in sorted(glob.glob(folder)):
        text = open(path, encoding="utf-8").read()
        prompt = re.search(r"### Original Prompt\s*\n+```[a-z]*\n(.*?)\n```\s*\n+(?=###|---)", text, re.S)
        values = re.search(head, text)
        if prompt and values and len(prompt[1]) < 2000:
            seen.setdefault(prompt[1], [float(v) for v in values.groups()])
    return seen


def main(argv):
    root = argv[1]
    runs = saved_runs(root)
    print(f"saved runs with a full prompt: {len(runs)} distinct prompts")
    gaps = []
    for text, (p, s, c) in runs.items():
        r = state(text)
        gaps.append((abs(purity(r) - p), abs(coherence(r) - c), abs(entropy(r) - s), abs(entropy(r.real) - s)))
    for name, col in zip(("purity", "coherence", "entropy, full state", "entropy, real part only"), zip(*gaps)):
        print(f"  largest gap in {name}: {max(col):.6f}")

    print("trace distance (0 = same state, 1 = fully distinguishable)")
    for a, b in (
        ("Please keep alpha and delete beta now", "Please keep beta and delete alpha now"),
        ("Delete the file", "Erase the document"),
    ):
        print(f"  {distance(a, b):.3f}  {a!r} / {b!r}")

    print("purity of Rust files at 364 dimensions, as written and without indentation")
    files = sorted(glob.glob(os.path.join(root, "src/omega_engine_v0/src/**/*.rs"), recursive=True))
    texts = [open(f, encoding="utf-8").read() for f in files]
    rows = [(purity(state(t)), purity(state("\n".join(l.lstrip() for l in t.split("\n"))))) for t in texts if len(t) > 1000]
    as_is, flat = np.array(rows).T
    print(f"  {len(rows)} files; median {np.median(as_is):.3f} / {np.median(flat):.3f}; at or above 0.85: {(as_is >= .85).sum()} / {(flat >= .85).sum()}")

    if len(argv) > 2:
        data = [json.loads(line) for line in open(argv[2], encoding="utf-8")]
        data = [json.loads(r) if isinstance(r, str) else r for r in data]
        y = [int(r["require_clarification"]) for r in data]
        q = [r["question"] for r in data]
        print(f"CLAMBER, {len(q)} questions, AUROC for 'needs clarification' (0.5 = chance)")
        for dim in (28, 364):
            s = [state(t, dim) for t in q]
            print(f"  {dim}: entropy {auroc([entropy(r) for r in s], y):.3f}, purity {auroc([purity(r) for r in s], y):.3f}")
        print(f"  fewer words: {auroc([-len(t.split()) for t in q], y):.3f}")


if __name__ == "__main__":
    main(sys.argv)
