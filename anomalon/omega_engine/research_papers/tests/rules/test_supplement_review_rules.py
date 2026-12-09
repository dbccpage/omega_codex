"""Tests for supplement republication review gate rules with mutation injection and recovery."""

from anomalon.omega_engine.research_papers.domain.rules import ALL_RULES
from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.infrastructure.rules.filesystem_package_reader import (
    FilesystemPackageReader,
)
from anomalon.omega_engine.research_papers.domain.rules.supplement_review_rules import (
    SUPPLEMENT_REVIEW_RULES,
    BoundPremiseSingleSourceRule,
    CalibrationFieldCompletenessRule,
    CertificateSubcheckConjunctionRule,
    CoreWitnessReplayRule,
    ExactMatrixCoordinateValidationRule,
    ExactScalarWhitelistRule,
    LowerBoundNotPromotedToEnclosureRule,
    LowestSupportedDependencyRule,
    ModelBoundComparativeBenchmarkRule,
    QuantumCarrierAdmissionRule,
    StrictZipInDynamicsRule,
    ObserverWitnessIntegrityRule,
    FiniteFamilyContractRule,
    CapabilityInvariantPreservationRule,
    DerivativeNormAdmissionRule,
    ArtifactOutputSeparationRule,
    DualCaseFactorizationRule,
)


def _make_valid_deposit_context() -> PaperContext:
    return PaperContext.from_dict({
        "pyproject.toml": """
[project]
name = "projection-obstruction"
version = "6.9.18"
dependencies = [
    "numpy>=2.0.0",
    "scipy>=1.14.0",
]
""",
        "code/open_system_jets.py": """
def evaluate_open_system_defect_jet(t, g_v, G_v):
    # Proved curvature formula: 6 * Lambda_*^2 = 24 * (g_v + G_v)**2
    curvature = 24 * (g_v + G_v)**2 * t**2
    return curvature

def lindblad_action(jumps, rates):
    for j, r in zip(jumps, rates, strict=True):
        pass

def propagate_parameter_uncertainties(base_bound, uncertainties):
    max_val = 2.0
    return base_bound, max_val
""",
        "code/verify_certificate.py": """
def verify_certificate(receipt):
    witness = receipt.get("witness", {})
    if not witness:
        return {"status": "FAIL", "errors": ["empty witness"]}
    raw_I = witness.get("raw_I", 0)
    if raw_I < 0:
        return {"status": "FAIL", "errors": ["negative raw_I"]}
    return {"status": "PASS", "errors": []}
""",
        "code/exact_graph_state_separation.py": """
def certify_universal_product_lower_bound(interval_ok, sub_root_ok):
    universal_ok = True
    status = "pass" if (interval_ok and universal_ok and sub_root_ok) else "fail"
    return {"status": status, "is_interval_verified": interval_ok}

def generate_minimax_certificate(proof):
    universal_proved = proof.get("is_interval_verified", False) and proof.get("status") == "pass"
    return {"universal_lower_bound_proved": universal_proved}

def verify_state_validity(state):
    import numpy as np
    return bool(np.all(np.isfinite(state)))
""",
        "code/observation_tradeoffs.py": """
def evaluate_difference_set_conditioning(delta_rho):
    trace_norm = 1.5
    is_valid = bool(trace_norm <= 2.0)
    return is_valid

def comparative_benchmark(H, rho0):
    cancellation = (H @ rho0 == 0)
    return {"exact_commutator_cancels": cancellation}
""",
        "code/calibration_quotient.py": """
from fractions import Fraction
import numpy as np

def _to_fraction(val):
    if isinstance(val, (float, np.floating)):
        raise TypeError("Cannot coerce float")
    return Fraction(val)

class CalibrationQuotientCertificate:
    def verify(self):
        expected_mean = sum(self.cochain) / len(self.cochain)
        if self.mean_circulation != expected_mean:
            return False
        if self.authority_effect != "None":
            return False
        return True
""",
        "code/exactsym.py": """
class Matrix:
    def __init__(self, rows, cols):
        self.rows = rows
        self.cols = cols
        self.elements = [0] * (rows * cols)

    def __setitem__(self, key, value):
        r, c = key
        if r < 0 or r >= self.rows or c < 0 or c >= self.cols:
            raise IndexError("Out of bounds")
        self.elements[r * self.cols + c] = value
""",
        "code/observer_carriers.py": """
class PassivityCertificate:
    def verify(self):
        for row in self.rows:
            if not (row.observed_J <= row.watched_raw_tally and row.watched_raw_tally <= row.raw_I):
                return False
        return True

class ObserverTallies:
    def verify(self):
        if self.I < 0 or self.Lambda < 0 or any(v < 0 for v in self.J.values()):
            return False
        return True

class JointInjectivityCertificate:
    def verify(self):
        if any(r < 0 for r in self.edgewise_combined_rank.values()):
            return False
        return True
""",
        "code/family_bound.py": """
class FiniteFamilyMember:
    def __init__(self, system_id, site_count, edge_count):
        if not isinstance(site_count, int) or site_count <= 0:
            raise ValueError()

class UniformFamilyBoundCertificate:
    def verify(self):
        if self.accepted and not self.member_bounds:
            return False
        return True
""",
        "code/cochain_presentation.py": """
class AdmittedComplexV1:
    def __init__(self, d0, d1):
        if d1 * d0 != 0:
            raise ValueError("d1 * d0 != 0")

def induce(chain, capability):
    if not isinstance(capability, AdmittedComplexV1):
        raise TypeError()
""",
        "code/short_time_defect_numerical_certificate.py": """
import math

class SecondDerivativeBoundCertificate:
    def evaluate_assembly(self, m1, m2, m3, m4, m5, atol=1e-8):
        if any(math.isnan(x) or not math.isfinite(x) for x in (m1, m2, m3, m4, m5, atol)):
            raise ValueError()
""",
        "code/artifact_bundle.py": """
def write_artifact_bundle(cert_path, manifest_path):
    if cert_path.resolve() == manifest_path.resolve():
        raise ValueError("cert_path == manifest_path collision")
""",
        "code/authorization_boundary.py": """
def no_report_decision(elements, report_fn, valid_fn):
    fiber_splits = False
    if not fiber_splits:
        return BoundaryResult(True, "decider exists")
    return BoundaryResult(False, "splits")
""",
    })


def test_supplement_rules_registration() -> None:
    assert len(SUPPLEMENT_REVIEW_RULES) == 17
    assert set(SUPPLEMENT_REVIEW_RULES) <= set(ALL_RULES)



def test_C01_bound_premise_single_source() -> None:
    rule = BoundPremiseSingleSourceRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate to weakened curvature formula 2*(g_v+G_v)**2*t**2
    mutated = ctx.with_mutation(
        "code/open_system_jets.py",
        "def bad_jet(t, g_v, G_v): return 2 * (g_v + G_v)**2 * t**2\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Unproved weakened curvature term" in f.message for f in res.findings)


def test_C02_core_witness_replay() -> None:
    rule = CoreWitnessReplayRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate to allow empty witness dict without validation
    mutated = ctx.with_mutation(
        "code/verify_certificate.py",
        "def verify_cert(receipt):\n    witness = receipt.get('witness')\n    if isinstance(witness, dict): return {'status': 'PASS'}\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("does not check for empty witness dictionaries" in f.message for f in res.findings)


def test_C03_certificate_subcheck_conjunction() -> None:
    rule = CertificateSubcheckConjunctionRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate to unconditional pass
    mutated = ctx.with_mutation(
        "code/exact_graph_state_separation.py",
        "def generate_minimax_certificate():\n    return {'universal_lower_bound_proved': True}\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Unconditional 'universal_lower_bound_proved: True'" in f.message for f in res.findings)


def test_C04_model_bound_benchmark() -> None:
    rule = ModelBoundComparativeBenchmarkRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate to hardcoded commutator cancel
    mutated = ctx.with_mutation(
        "code/observation_tradeoffs.py",
        "def benchmark(): return {'exact_commutator_cancels': True}\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Hardcoded 'exact_commutator_cancels = True'" in f.message for f in res.findings)


def test_C05_strict_zip_dynamics() -> None:
    rule = StrictZipInDynamicsRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate to non-strict zip
    mutated = ctx.with_mutation(
        "code/open_system_jets.py",
        "def lindblad_action(jumps, rates):\n    for j, r in zip(jumps, rates):\n        pass\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Non-strict zip across jump operators and rates" in f.message for f in res.findings)


def test_C06_lower_bound_not_promoted_to_enclosure() -> None:
    rule = LowerBoundNotPromotedToEnclosureRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate to center upper bound on base_bound
    mutated = ctx.with_mutation(
        "code/open_system_jets.py",
        "def propagate_parameter_uncertainties(base_bound, u):\n    upper = base_bound + 0\n    return base_bound, upper\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("centers upper bound on base_bound" in f.message for f in res.findings)


def test_C07_quantum_carrier_admission() -> None:
    rule = QuantumCarrierAdmissionRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate state validity without isfinite
    mutated = ctx.with_mutation(
        "code/exact_graph_state_separation.py",
        "def verify_state_validity(state):\n    return True\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("does not check np.isfinite" in f.message for f in res.findings)


def test_C08_calibration_field_completeness() -> None:
    rule = CalibrationFieldCompletenessRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate checker without recomputing mean
    mutated = ctx.with_mutation(
        "code/calibration_quotient.py",
        "class CalibrationQuotientCertificate:\n    def verify(self):\n        if self.mean_circulation > 0: return True\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("recomputing mean_circulation" in f.message for f in res.findings)


def test_C09_exact_matrix_bounds() -> None:
    rule = ExactMatrixCoordinateValidationRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate matrix setter to flatten without check
    mutated = ctx.with_mutation(
        "code/exactsym.py",
        "class Matrix:\n    def __setitem__(self, key, value):\n        r, c = key\n        self.elements[r * self.cols + c] = value\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("flattens coordinates" in f.message for f in res.findings)


def test_C10_lowest_supported_dependency() -> None:
    rule = LowestSupportedDependencyRule()
    # When pyproject declares numpy >= 1.24 and code calls np.trapezoid directly
    ctx = PaperContext.from_dict({
        "pyproject.toml": 'dependencies = ["numpy>=1.24.0"]\n',
        "code/observable_duhamel.py": "def calc(x): return np.trapezoid(x)\n",
    })
    res = rule.evaluate(ctx)
    assert not res.passed
    assert any("Direct call to 'np.trapezoid'" in f.message for f in res.findings)

    # When fallback is used, it passes
    ctx_fixed = PaperContext.from_dict({
        "pyproject.toml": 'dependencies = ["numpy>=1.24.0"]\n',
        "code/observable_duhamel.py": "def calc(x): return getattr(np, 'trapezoid', getattr(np, 'trapz', None))(x)\n",
    })
    assert rule.evaluate(ctx_fixed).passed


def test_C11_exact_scalar_whitelist() -> None:
    rule = ExactScalarWhitelistRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate _to_fraction to omit np.floating rejection
    mutated = ctx.with_mutation(
        "code/calibration_quotient.py",
        "def _to_fraction(val):\n    return Fraction(str(val))\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("does not explicitly reject NumPy floating types" in f.message for f in res.findings)


def test_C12_observer_witness_integrity() -> None:
    rule = ObserverWitnessIntegrityRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate PassivityCertificate to omit inequality rechecks
    mutated = ctx.with_mutation(
        "code/observer_carriers.py",
        "class PassivityCertificate:\n    def verify(self):\n        return True\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("does not mathematically verify" in f.message for f in res.findings)


def test_C13_finite_family_contract() -> None:
    rule = FiniteFamilyContractRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate FiniteFamilyMember to drop integer check
    mutated = ctx.with_mutation(
        "code/family_bound.py",
        "class FiniteFamilyMember:\n    def __init__(self, system_id, site_count, edge_count):\n        pass\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("does not enforce integer type for site_count" in f.message for f in res.findings)


def test_C14_capability_invariant_preservation() -> None:
    rule = CapabilityInvariantPreservationRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate induce to accept arbitrary capabilities
    mutated = ctx.with_mutation(
        "code/cochain_presentation.py",
        "class AdmittedComplexV1:\n    def __init__(self, d0, d1):\n        if d1 * d0 != 0: raise ValueError()\n\ndef induce(chain, capability):\n    return chain\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("accepts arbitrary capability objects" in f.message for f in res.findings)


def test_C15_derivative_norm_admission() -> None:
    rule = DerivativeNormAdmissionRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate SecondDerivativeBoundCertificate to omit nan check
    mutated = ctx.with_mutation(
        "code/short_time_defect_numerical_certificate.py",
        "class SecondDerivativeBoundCertificate:\n    def evaluate_assembly(self, m1, m2, m3, m4, m5, atol=1e-8):\n        return True\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("does not check for NaNs" in f.message for f in res.findings)


def test_C16_artifact_output_separation() -> None:
    rule = ArtifactOutputSeparationRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate write_artifact_bundle to omit path check
    mutated = ctx.with_mutation(
        "code/artifact_bundle.py",
        "def write_artifact_bundle(cert_path, manifest_path):\n    pass\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("does not check for certificate and manifest path aliasing" in f.message for f in res.findings)


def test_C17_dual_case_factorization() -> None:
    rule = DualCaseFactorizationRule()
    ctx = _make_valid_deposit_context()
    assert rule.evaluate(ctx).passed

    # Mutate no_report_decision to always return factors=False
    mutated = ctx.with_mutation(
        "code/authorization_boundary.py",
        "def no_report_decision(elements, report_fn, valid_fn):\n    return BoundaryResult(factors=False, reason='none')\n",
    )
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("does not return factors=True" in f.message for f in res.findings)


def test_000_projection_obstruction_passes_all_supplement_rules() -> None:
    from pathlib import Path
    paper_dir = Path("omega_engine_atlas/000_projection_obstruction")
    if not paper_dir.exists():
        return
    ctx = PaperContext.from_dir(paper_dir, FilesystemPackageReader())
    for rule_cls in SUPPLEMENT_REVIEW_RULES:
        rule = rule_cls()
        res = rule.evaluate(ctx)
        assert res.passed, f"Rule {rule.rule_id} failed on 000_projection_obstruction: {[f.message for f in res.findings]}"


