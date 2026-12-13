"""Checkpoint 4 reproducible command.

Outer mode (default): clean-checkout simulation. Copies the cp4 sources to a
fresh temp directory, runs the inner mode there twice, and asserts:
  * both replays produce byte-identical receipt.json (sha256 equal),
  * the receipt's internal digest verifies and its partition passes the
    independent checker,
  * flipping the probe P invalidates the old receipt (digest mismatch) and
    yields a different partition.
It also renders the short argument (ONE_PAGE.md, declaration names hidden)
and the check receipt.

Inner mode (--inner [--flip-probe]): builds the deterministic JSON receipt
in the current directory. No timestamps, sorted keys: same input, same bytes.

Run: python3 run.py
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

CHECKER_VERSION = "checker-1"


def build_receipt(flip_probe=False):
    from core import (System, canonical_partition, check_partition,
                      coarsest_partition, distinguishing_word)

    # Main fixture: a,b genuinely redundant (merged); c distinct.
    # Flipping P on b must split the block -- P is load-bearing.
    states = ["a", "b", "c"]
    delta = {("a", "x"): "c", ("b", "x"): "c", ("c", "x"): "c",
             ("a", "y"): "a", ("b", "y"): "b", ("c", "y"): "c"}
    readout = {"a": 0, "b": 0, "c": 1}
    probe = {"a": False, "b": bool(flip_probe), "c": False}
    system = System(states, ["x", "y"], delta, readout, probe)
    partition = coarsest_partition(system)
    ok, reasons = check_partition(system, partition, claim_coarsest=True)
    assert ok, reasons

    # Witness fixture for [7]/[8]/[9]: s,t agree now, 'a' separates them.
    wstates = ["s", "t", "s1", "t1"]
    wdelta = {("s", "a"): "s1", ("t", "a"): "t1", ("s1", "a"): "s1", ("t1", "a"): "t1",
              ("s", "b"): "s", ("t", "b"): "t", ("s1", "b"): "s1", ("t1", "b"): "t1"}
    wsystem = System(wstates, ["a", "b"], wdelta,
                     {"s": 0, "t": 0, "s1": 1, "t1": 0},
                     {x: False for x in wstates})
    witness = distinguishing_word(wsystem, "s", "t")
    assert witness == ("a",), witness

    receipt = {
        "checker": CHECKER_VERSION,
        "system": system.spec(),
        "system_digest": system.digest(),
        "partition": canonical_partition(partition),
        "witness_fixture": {
            "pair": ["s", "t"],
            "claim_7_forall_words_agree": False,
            "claim_8_exists_word_agrees": True,
            "claim_9_counterexample_word": list(witness),
        },
    }
    payload = json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode()
    receipt["receipt_digest"] = hashlib.sha256(payload).hexdigest()
    return receipt


def receipt_bytes(receipt):
    return (json.dumps(receipt, sort_keys=True, separators=(",", ":")) + "\n").encode()


def verify_receipt(receipt):
    """Recompute digest; re-run the independent checker on the receipt's own
    spec. Returns (ok, reasons)."""
    from core import System, check_partition

    stored = receipt["receipt_digest"]
    body = {k: v for k, v in receipt.items() if k != "receipt_digest"}
    payload = json.dumps(body, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(payload).hexdigest() != stored:
        return False, ["receipt digest mismatch"]
    spec = receipt["system"]
    delta = {}
    for key, target in spec["delta"].items():
        s, a = key.rsplit("|", 1)
        delta[(s, a)] = target
    system = System(spec["states"], spec["alphabet"], delta,
                    {s: int(v) for s, v in spec["readout"].items()},  # repr of int
                    dict(spec["probe"]))
    if system.digest() != receipt["system_digest"]:
        return False, ["system digest mismatch (receipt invalidated)"]
    partition = tuple(tuple(b) for b in receipt["partition"])
    return check_partition(system, partition, claim_coarsest=True)


def inner(flip_probe):
    receipt = build_receipt(flip_probe=flip_probe)
    with open("receipt.json", "wb") as f:
        f.write(receipt_bytes(receipt))
    ok, reasons = verify_receipt(receipt)
    assert ok, reasons
    print(f"inner: partition={receipt['partition']} "
          f"receipt_digest={receipt['receipt_digest']}")
    return 0


def outer():
    here = os.path.dirname(os.path.abspath(__file__))
    sources = [f for f in sorted(os.listdir(here)) if f.endswith((".py", ".md"))]
    with tempfile.TemporaryDirectory(prefix="cp4-clean-") as tmp:
        for f in sources:
            shutil.copy(os.path.join(here, f), os.path.join(tmp, f))
        print(f"clean-checkout simulation: copied {sources} to temp dir")

        receipts = []
        for i in (1, 2):
            work = os.path.join(tmp, f"replay{i}")
            os.makedirs(work)
            for f in sources:
                shutil.copy(os.path.join(tmp, f), os.path.join(work, f))
            out = subprocess.run([sys.executable, "run.py", "--inner"],
                                 cwd=work, capture_output=True, text=True)
            assert out.returncode == 0, out.stderr
            print(f"replay {i}: {out.stdout.strip()}")
            with open(os.path.join(work, "receipt.json"), "rb") as fh:
                receipts.append(fh.read())
        assert receipts[0] == receipts[1], "replays not byte-identical"
        digest = hashlib.sha256(receipts[0]).hexdigest()
        print(f"replay twice: byte-identical receipt.json "
              f"({len(receipts[0])} bytes, sha256={digest})")

        # Change P: old receipt must be invalidated, partition must differ.
        work = os.path.join(tmp, "flipped")
        os.makedirs(work)
        for f in sources:
            shutil.copy(os.path.join(tmp, f), os.path.join(work, f))
        out = subprocess.run([sys.executable, "run.py", "--inner", "--flip-probe"],
                             cwd=work, capture_output=True, text=True)
        assert out.returncode == 0, out.stderr
        print(f"flip P: {out.stdout.strip()}")
        with open(os.path.join(work, "receipt.json"), "rb") as fh:
            flipped = json.loads(fh.read())
        original = json.loads(receipts[0])
        assert flipped["receipt_digest"] != original["receipt_digest"]
        assert flipped["system_digest"] != original["system_digest"]
        assert flipped["partition"] != original["partition"], \
            (flipped["partition"], original["partition"])
        # The old receipt, checked against the flipped system, is invalid:
        # its system digest no longer matches the system it would describe.
        print(f"change P: invalidation digest mismatch "
              f"({original['system_digest'][:12]}... != {flipped['system_digest'][:12]}...) "
              f"and partition changed {original['partition']} -> {flipped['partition']}")

        # Render the short argument and the check receipt.
        print("\n--- short argument (ONE_PAGE.md) ---")
        with open(os.path.join(tmp, "ONE_PAGE.md")) as fh:
            print(fh.read().strip())
        print("\n--- check receipt ---")
        ok, reasons = verify_receipt(original)
        assert ok, reasons
        print(json.dumps(original, sort_keys=True, indent=2))
        print(f"receipt check: OK (digest verifies, partition passes independent "
              f"checker, sha256={digest})")
    print("run: all assertions passed")
    return 0


if __name__ == "__main__":
    if "--inner" in sys.argv:
        sys.exit(inner(flip_probe="--flip-probe" in sys.argv))
    sys.exit(outer())
