"""Quarantined high-energy physics claims and explicit falsification receipts.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List


@dataclass(frozen=True)
class FalsificationReceipt:
    """Receipt detailing the kill-test of a speculative high-energy claim."""

    claim_name: str
    target_observable: str
    speculative_ansatz: str
    obstruction_type: str
    verdict: str
    mathematical_proof_of_failure: str
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, FalsificationReceipt):
            return False
        return (
            self.claim_name,
            self.target_observable,
            self.speculative_ansatz,
            self.obstruction_type,
            self.verdict,
            self.mathematical_proof_of_failure,
            self.authority_effect,
        ) == (
            other.claim_name,
            other.target_observable,
            other.speculative_ansatz,
            other.obstruction_type,
            other.verdict,
            other.mathematical_proof_of_failure,
            other.authority_effect,
        )


class HighEnergyQuarantineRegister:
    """Registry of quarantined high-energy claims."""

    @staticmethod
    def get_all_receipts() -> List[FalsificationReceipt]:
        return [
            falsify_gauge_group_uniqueness(),
            falsify_higgs_vev_derivation(),
            falsify_susy_saturation_scale(),
            falsify_alpha_fine_structure_wall(),
            falsify_dark_sector_analogy(),
        ]


def falsify_gauge_group_uniqueness() -> FalsificationReceipt:
    """Receipt falsifying claim that simplicial 3-2-1 hierarchy forces SU(3)xSU(2)xU(1)."""
    return FalsificationReceipt(
        claim_name="Simplicial Gauge Group Uniqueness",
        target_observable="SU(3) x SU(2) x U(1) Standard Model gauge group",
        speculative_ansatz=(
            "Associating 2-simplex with SU(3), 1-simplex with SU(2), 0-simplex with U(1)"
        ),
        obstruction_type="Category error / Unconstrained representation choice",
        verdict="QUARANTINED_FALSIFIED",
        mathematical_proof_of_failure=(
            "Simplicial boundaries d_k: C_k -> C_{k-1} are abelian group homomorphisms "
            "over Z or R. They do not encode Lie brackets, non-abelian structure constants, "
            "or representation theory. Any Lie group (e.g. SO(N), Sp(N), E8) can be assigned "
            "to simplices with equal formal validity. The 3-2-1 matching is mnemonic, not derived."
        ),
    )


def falsify_higgs_vev_derivation() -> FalsificationReceipt:
    """Receipt falsifying claim that cochain defect derives electroweak VEV v_EW = 246 GeV."""
    return FalsificationReceipt(
        claim_name="Discrete Higgs VEV Derivation",
        target_observable="Electroweak symmetry breaking VEV v = 246.22 GeV",
        speculative_ansatz="V(Phi) = -mu^2 |Phi|^2 + lambda |Phi|^4 with v = sqrt(mu^2 / lambda)",
        obstruction_type="Injected scale / Parameter tuning",
        verdict="QUARANTINED_FALSIFIED",
        mathematical_proof_of_failure=(
            "The potential V(Phi) is not derived from discrete constraint closure; it is "
            "injected by hand. The value v = 246 GeV is supplied as an empirical boundary datum, "
            "not a consequence of primitive difference or L1 cochain geometry."
        ),
    )


def falsify_susy_saturation_scale() -> FalsificationReceipt:
    """Receipt falsifying claim that E_sat = v_EW * 360 deg = 85.6 - 88.56 TeV is a SUSY scale."""
    return FalsificationReceipt(
        claim_name="Topological SUSY Saturation Scale",
        target_observable="MSSM sparticle mass threshold at 85.6 TeV",
        speculative_ansatz="E_sat = v_EW * 360 deg",
        obstruction_type="Dimensional inconsistency / Numerology",
        verdict="QUARANTINED_FALSIFIED",
        mathematical_proof_of_failure=(
            "The degree is an arbitrary unit of angle (1/360 of a circle). Multiplying an energy "
            "(v_EW = 246 GeV) by the dimensionless integer 360 has no gauge-invariant physical "
            "meaning. In radians, v_EW * 2*pi approx 1.55 TeV, which differs by a factor of 57. "
            "No superspace, supersymmetry algebra {Q, Qbar} = 2 sigma.P, or supermultiplet "
            "is constructed."
        ),
    )


def falsify_alpha_fine_structure_wall() -> FalsificationReceipt:
    """Receipt blocking claim that hexagonal Regge wall derives alpha^-1 = 137.036."""
    return FalsificationReceipt(
        claim_name="Regge Hexagonal Wall Fine Structure Constant",
        target_observable="QED coupling alpha^-1 = 137.035999...",
        speculative_ansatz="4*pi^3 + pi^2 + pi approx 137.036304 or 4*pi / D approx 142.62",
        obstruction_type="Underdetermined numerical coincidence / Missing gauge coupling flow",
        verdict="QUARANTINED_FALSIFIED",
        mathematical_proof_of_failure=(
            "Under the manuscript's boundary turning convention tau_h = pi - sum theta, the total "
            "boundary turning of a flat hexagonal disk of any radius R is identically 2*pi by "
            "discrete Gauss-Bonnet, independent of radius. The earlier claim of a diverging "
            "boundary sum (2*pi + 6*pi*R) was an arithmetic artifact of evaluating boundary "
            "vertices with interior reference 2*pi. The expression 4*pi^3 + pi^2 + pi is "
            "selected post-hoc."
        ),
    )


def falsify_dark_sector_analogy() -> FalsificationReceipt:
    """Receipt blocking claim that isolated cochain edges represent cold dark matter."""
    return FalsificationReceipt(
        claim_name="Isolated Cochain Edge Dark Matter",
        target_observable="Cosmological cold dark matter density Omega_c",
        speculative_ansatz="Isolated 1-simplex with raw Phi = 2 represents dark matter",
        obstruction_type=(
            "Missing dynamical stress-energy tensor / Conflation with unminimised norm"
        ),
        verdict="QUARANTINED_FALSIFIED",
        mathematical_proof_of_failure=(
            "On an isolated 1-simplex, the unrestricted quotient distance Phi_{d_0}(omega) is "
            "zero, as any 1-cochain is an exact coboundary under unconstrained vertex potential "
            "shifts. An isolated topological edge carries no stress-energy tensor or clustering "
            "dynamics."
        ),
    )


__all__ = [
    "FalsificationReceipt",
    "HighEnergyQuarantineRegister",
    "falsify_alpha_fine_structure_wall",
    "falsify_dark_sector_analogy",
    "falsify_gauge_group_uniqueness",
    "falsify_higgs_vev_derivation",
    "falsify_susy_saturation_scale",
]
