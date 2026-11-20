"""Runs the six exact countermodel checks beside this file.

1. cm01_l1_plane_pr_box: l1 plane reaches CHSH = 4; basis parallelogram defect +4.
2. cm02_linfty_plane_pr_box: l_infty plane reaches CHSH = 4; basis defect -2.
3. cm03_lp_continuous_family: l_p planes for p in (1, infinity), p != 2.
4. cm04_hypothesis_deletions: six examples, each breaking one requirement.
5. cm05_scalar_obstruction_2adic: sqrt(2) is not in Q(i), by 2-adic valuation.
7. cm07_galois_conjugate_qsqrt2_readout: the conjugate rule sigma(c)^2 keeps Hadamard
   weight conservation and normalization but gives different weights from c^2.
"""

from __future__ import annotations

import cm01_l1_plane_pr_box as cm01
import cm02_linfty_plane_pr_box as cm02
import cm03_lp_continuous_family as cm03
import cm04_hypothesis_deletions as cm04
import cm05_scalar_obstruction_2adic as cm05
import cm07_galois_conjugate_qsqrt2_readout as cm07


def test_cm01_l1_pr_box() -> None:
    cm01.test_l1_plane_pr_box()


def test_cm02_linfty_pr_box() -> None:
    cm02.test_linfty_plane_pr_box()


def test_cm03_lp_continuous_family() -> None:
    cm03.test_lp_continuous_family()


def test_cm04_hypothesis_deletions() -> None:
    cm04.test_all_hypothesis_deletions()


def test_cm05_scalar_obstruction_2adic() -> None:
    cm05.test_scalar_obstruction_2adic()


def test_cm07_galois_conjugate_qsqrt2_readout() -> None:
    cm07.test_galois_conjugate_qsqrt2_readout()
