"""Quarantine notes must keep formulas intact and carry an in-file fence.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

NOTES = Path(__file__).resolve().parents[3] / "docs" / "mssn_tower_arithmetic_research"

NOTE_FILES = (
    "03_mssn_and_arithmetic.md",
    "mss_n_tower_and_arithmetic_shadows.md",
    "infinite_symsys_mssn_towers_riemann_shadow.md",
    "mssn_infinity_and_riemann_shadow.md",
)

# Exact remnants of GitHub-flavored markdown turning |x| math into table rows.
MANGLED_FRAGMENTS = (
    r"| \   | x-d_{0,n}\alpha\ |",
    r"| S(n)= | G_{\le n} |",
    r"| {   | \operatorname{Aut}",
    r"| The sequence of $ | \Sigma_n |",
    r"z^{ | p   | }",
    r"t^{ | p   | }",
    r"| \inf_{\partial F=\gamma} | F   |",
    r"| $$ S(\infty) = | \mathsf P_0 |",
    r"| u   | =1",
    r"| \mathcal S | =2",
    r"| \sigma - \log | u   |",
    r"| $$ \ | h\  | \_{1,2}",
)


def _notes() -> list[Path]:
    return [NOTES / name for name in NOTE_FILES]


def test_quarantine_notes_exist() -> None:
    assert NOTES.is_dir()
    for path in _notes():
        assert path.is_file(), path.name
    assert (NOTES / "README.md").is_file()


def test_each_note_carries_in_file_quarantine_fence() -> None:
    for path in _notes():
        head = "\n".join(path.read_text(encoding="utf-8").splitlines()[:12])
        assert "AuthorityEffect: None" in head, path.name
        assert "Not CLAIM-RH" in head, path.name
        assert "README.md" in head, path.name


def test_pipe_math_is_not_table_mangled() -> None:
    joined = ""
    for path in _notes():
        joined += path.read_text(encoding="utf-8")
    missing_ok = []
    for frag in MANGLED_FRAGMENTS:
        if frag in joined:
            missing_ok.append(frag)
    assert not missing_ok, f"table-mangled math remnants: {missing_ok}"


def test_restored_formulas_are_present() -> None:
    inf = (NOTES / "infinite_symsys_mssn_towers_riemann_shadow.md").read_text(
        encoding="utf-8"
    )
    shadows = (NOTES / "mss_n_tower_and_arithmetic_shadows.md").read_text(
        encoding="utf-8"
    )
    assert r"\|x-d_{0,n}\alpha\|_{1,\omega_n}" in inf or r"\lVert x-d_{0,n}\alpha\rVert_{1,\omega_n}" in inf
    assert r"\lvert\operatorname{Aut}(\mathcal M_{\le N})\rvert" in inf or r"|\operatorname{Aut}(\mathcal M_{\le N})|" in inf
    assert r"$|\Sigma_n|$" in shadows or r"\lvert\Sigma_n\rvert" in shadows
    assert r"z^{|p|}" in shadows
    assert r"t^{|p|}" in shadows
    assert r"\lvert E_\mathcal M(T)\rvert" in inf or r"|E_\mathcal M(T)|" in inf
