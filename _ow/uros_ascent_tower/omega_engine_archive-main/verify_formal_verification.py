"""
--- yaml
title: verify_formal_verification
file_name: verify_formal_verification.py
file_location: ~/anomalon/anomalon_kernel/scripts/verify_formal_verification.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Verify Formal Verification Components (Path 7).
Checks DimensionalAnalyzer and strict equation checking integration.
"""
import sys
import os
import logging
from typing import Any

# Add repo root to path
sys.path.append(os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))

from anomalon_kernel.domain.verification.dimensional_analysis import DimensionalAnalyzer
from anomalon_kernel.domain.verification.limiting_case_checker import LimitingCaseChecker
from anomalon_kernel.domain.primitives.morphism import Morph, lambda_kernel

logging.basicConfig(level=logging.INFO)
logger = logging.getLogger("verify_formal")

def test_dimensional_analyzer():
    print("\n--- Testing Dimensional Analyzer ---")
    analyzer = DimensionalAnalyzer()
    
    # 1. Standard E=mc^2
    res = analyzer.check_homogeneity("E = m * c**2")
    print(f"E = m c^2: {res.is_consistent} ({res.details})")
    assert res.is_consistent, "E=mc^2 should be consistent"

    # 2. Invalid E=mc
    res = analyzer.check_homogeneity("E = m * c")
    print(f"E = m c:   {res.is_consistent} ({res.details})")
    assert not res.is_consistent, "E=mc should be inconsistent"

    # 3. Newton F=ma
    res = analyzer.check_homogeneity("F = m * a")
    print(f"F = m a:   {res.is_consistent} ({res.details})")
    assert res.is_consistent, "F=ma should be consistent"

def test_limiting_case_checker():
    print("\n--- Testing Limiting Case Checker Integration ---")
    checker = LimitingCaseChecker()
    
    # Code with correct dim directive
    code_valid = """
def energy(m, c):
    # dim: E = m * c**2
    return m * c**2
"""
    res = checker.check(code_valid)
    print(f"Valid Code Check: {res['dimensional_check']}")
    assert res["dimensional_check"].is_consistent, "Valid code should pass"

    # Code with invalid dim directive
    code_invalid = """
def energy_wrong(m, c):
    # dim: E = m * c
    return m * c
"""
    res = checker.check(code_invalid)
    print(f"Invalid Code Check: {res['dimensional_check']}")
    assert not res["dimensional_check"].is_consistent, "Invalid code should fail"
    assert not res["in_distribution"], "Invalid code should be marked out-of-distribution"

def test_morphism_verify():
    print("\n--- Testing Morphism.verify() ---")
    
    @lambda_kernel(uid="test_energy", label="Energy Morphism", tier=1)
    def energy_fn(m: float, c: float) -> float:
        return m * c**2
        
    # Verify with equation string
    valid = energy_fn.verify("E = m * c**2")
    print(f"Verify(E=mc^2): {valid}")
    assert valid, "Morphism should verify correct equation"
    
    invalid = energy_fn.verify("E = m * c")
    print(f"Verify(E=mc):   {invalid}")
    assert not invalid, "Morphism should reject incorrect equation"

    # Verify generic spec (True)
    assert energy_fn.verify(True), "Generic spec should pass"

if __name__ == "__main__":
    try:
        test_dimensional_analyzer()
        test_limiting_case_checker()
        test_morphism_verify()
        print("\nAll Tests Passed!")
    except Exception as e:
        print(f"\nTEST FAILED: {e}")
        import traceback
        traceback.print_exc()
        sys.exit(1)
