# SPDX-License-Identifier: Apache-2.0
"""Recompute the 370 Gershgorin ratios using Erlwein's June exact field checker."""
from contextlib import contextmanager, redirect_stdout
import gzip
import hashlib
import importlib.util
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

Q = "global-wall-certificate-Q-exact.json"
PSD = "global-wall-certificate-psd-witness.json"
DIGESTS = {
    Q: "c6badfeb788871465aad04dbcea99e2f91ee6bac4e9e8a9f094550ed5a49f0b7",
    Q+".gz": "116f8e63a0c1686f9be732f10ba45317e011030a7fc27cb5a700f77ec9a16725",
    PSD: "7c39bc0cecc7682c301f54f16be3339f05523ca5e24eff9af25a48525b5fdcd1",
    "v1.zip": "e5f90a3af5b504e7bd13fb7588c038b5d8b78487f2ae07c6c83c9eddfd49f75f",
    "v13.zip": "57fe9a425ce49ac5519b7f460a0dbfd533e40d50541ec15561bfc3e38d177e63",
}


def verify_stream(source, name, destination=None):
    digest = hashlib.sha256()
    for chunk in iter(lambda: source.read(1024*1024), b""):
        digest.update(chunk)
        if destination is not None:
            destination.write(chunk)
    if digest.hexdigest() != DIGESTS[name]:
        raise ValueError(f"wrong SHA-256 for {name}")


def extract_verified(archive, suffix, destination, name):
    members = [n for n in archive.namelist() if n == suffix or n.endswith("/"+suffix)]
    if len(members) != 1:
        raise ValueError(f"expected one {suffix} member")
    with archive.open(members[0]) as reader, destination.open("wb") as writer:
        verify_stream(reader, name, writer)


@contextmanager
def evidence(path, archive_mode):
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        if archive_mode:
            inner = folder/"v1.zip"
            with path.open("rb") as stream:
                verify_stream(stream, "v13.zip")
                stream.seek(0)
                with ZipFile(stream) as archive:
                    extract_verified(archive, "baseline/mub6-wall-artifacts-v1.zip", inner, inner.name)
            with ZipFile(inner) as archive:
                for name in (Q+".gz", PSD):
                    extract_verified(archive, name, folder/name, name)
        else:
            q_name = Q if (path/Q).is_file() else Q+".gz"
            for name in (q_name, PSD):
                try:
                    with (path/name).open("rb") as reader, (folder/name).open("wb") as writer:
                        verify_stream(reader, name, writer)
                except FileNotFoundError as e:
                    raise ValueError(f"missing {name}") from e
        if (folder/(Q+".gz")).exists():
            with gzip.open(folder/(Q+".gz"), "rb") as reader, (folder/Q).open("wb") as writer:
                verify_stream(reader, Q, writer)
        yield folder


def load_checker():
    script = Path(__file__).resolve().parents[2]/"kits/isolated-wall/verify_global_certificate.py"
    spec = importlib.util.spec_from_file_location("mub_june_global", script)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    return checker


def report(arguments):
    if not __debug__:
        raise ValueError("the June checker requires Python assertions")
    if len(arguments) == 2 and arguments[0] == "--v13-zip" and not arguments[1].startswith("--"):
        path, archive_mode = Path(arguments[1]), True
    elif len(arguments) == 1 and not arguments[0].startswith("--"):
        path = Path(arguments[0])
        archive_mode = path.suffix == ".zip"
    else:
        raise ValueError("expected an evidence directory or --v13-zip PATH")

    checker = load_checker()
    with evidence(path, archive_mode) as folder:
        q = checker.load_q_artifact(str(folder/Q))
        pw = checker.load_psd_witness(str(folder/PSD))
    width = q["max_comp_bits"] + 2*max(pw["w_bits"], pw["k_bits"]) + 2*9 + 8
    rows = checker.build_packed_q(q, width)
    with open(os.devnull, "w") as quiet, redirect_stdout(quiet):
        # The checker asserts symmetry, positive diagonals and strict dominance
        # on every row. It locates the minimum ratio by exact cross-products.
        margin, diagonal, row = checker.compute_s_and_gershgorin(rows, pw["W"], width)["worst"]

    def above(num, den):
        return checker.f4_sign([den*m-num*d for m, d in zip(margin, diagonal)])

    if row != 23 or above(99999, 100000) <= 0 or above(9999985, 10**7) <= 0 or above(9999987, 10**7) >= 0:
        raise ValueError("wrong published minimum ratio or row")
    return dict(authority_effect="None", rows_checked=len(pw["W"][0]), symmetric=True,
                all_diagonals_positive=True, all_rows_sdd=True, all_rows_above_99999_percent=True,
                worst_row=row, strictly_above_bracket_lo=True, strictly_below_bracket_hi=True,
                bracket_holds=True, accepted=True)
