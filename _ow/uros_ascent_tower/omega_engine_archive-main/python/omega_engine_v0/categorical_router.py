"""
--- yaml
title: categorical_router
file_name: categorical_router.py
file_location: ~/anomalon/anomalon_kernel/omega_py/categorical_router.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  CATEGORICAL ROUTER (The Switchboard).
  Defines the primitives for mapping semantic intent to categorical operations.
  Integral part of the Omega Layer. Source: Omega-053 (Topos Classifier).
---
"""

from dataclasses import asdict, dataclass, field
from enum import Enum
from typing import Any, List


class CategoricalDomain(str, Enum):
    """Domains of knowledge/physics."""
    LOGIC_CATEGORICAL = "logic_categorical"
    PHYSICS_CLASSICAL = "physics_classical"
    PHYSICS_QUANTUM = "physics_quantum"
    INFORMATION_THEORY = "information_theory"
    SOFTWARE_ENGINEERING = "software_engineering"

class CategoricalOp(str, Enum):
    """Primitive operations in the Categorical DSL."""
    SHEAF = "sheaf"                 # Glue local data (M5)
    KAN_EXTENSION = "kan_extension" # Extend across functors
    DECOHERENCE = "decoherence"     # Measure classical limit
    ADJUNCTION = "adjunction"       # Detect free/forgetful pairs
    PRESHEAF = "presheaf"           # Functor C^op -> Set
    LIMIT = "limit"                 # Universal cone (K1)
    COLIMIT = "colimit"             # Universal cocone (K15)
    YONEDA = "yoneda"               # Embedding (K7)

class Tier(Enum):
    """Tier of complexity."""
    ZERO = 0
    ONE = 1
    TWO = 2
    THREE = 3

@dataclass
class OmegaGeometry:
    """The topological properties of a problem space."""
    morphism_type: str      # e.g. "compute", "verify", "synthesize"
    prompt_class: str       # e.g. "assertion", "exploration", "refinement"
    entropy: float          # 0.0 (Order) to 1.0 (Chaos)
    coherence: float        # 0.0 (Fragmented) to 1.0 (Unified)
    decidability: float     # 0.0 (Undecidable) to 1.0 (Decidable)
    cost: float             # Relative compute cost (0.0 to 1.0)
    novelty: float          # 0.0 (Known pattern) to 1.0 (New territory)
    intent_clarity: float   # 0.0 (Ambiguous) to 1.0 (Clear)
    hostility: float        # 0.0 (Benign) to 1.0 (Adversarial)

    def is_well_posed(self) -> bool:
        return self.decidability > 0.7 and self.intent_clarity > 0.8

    def is_high_quality(self) -> bool:
        return self.coherence > 0.8 and self.entropy < 0.4

    def to_dict(self) -> dict:
        return asdict(self)

@dataclass
class CategoricalSignature:
    """The algebraic signature of a problem."""
    required_ops: List[CategoricalOp]
    domains: List[CategoricalDomain]
    keywords: List[str]
    confidence: float
    kernel_refs: List[str] = field(default_factory=list)
    min_tier: Any = Tier.ZERO
    is_cross_domain: bool = False

    def to_dict(self) -> dict:
        data = asdict(self)
        data['required_ops'] = [op.value for op in self.required_ops]
        return data

# -------------------------------------------------------------------------
# REGISTRY: Mapping Ops to Lambdas
# -------------------------------------------------------------------------

KERNEL_LAMBDA_REGISTRY = {
    CategoricalOp.LIMIT: {
        "lambda_id": "KERNEL-1",
        "module": "anomalon_kernel.machinery.lambdas.k1_invariant",
        "description": "Invariant Extraction (Noether Engine)"
    },
    CategoricalOp.YONEDA: {
        "lambda_id": "KERNEL-7",
        "module": "anomalon_kernel.machinery.lambdas.k7_representation",
        "description": "Representation Functor"
    },
    CategoricalOp.COLIMIT: {
        "lambda_id": "KERNEL-15",
        "module": "anomalon_kernel.domain.rules.k15_fusion",
        "description": "Fusion Colimit (Synthesis)"
    },
    CategoricalOp.SHEAF: {
        "lambda_id": "M5",
        "module": "anomalon_kernel.domain.rules.m5_coherence",
        "description": "Universal Coherence (Gluing)"
    },
}

OP_DOMAIN_MAP = {
    CategoricalOp.SHEAF: CategoricalDomain.LOGIC_CATEGORICAL,
    CategoricalOp.LIMIT: CategoricalDomain.LOGIC_CATEGORICAL,
    CategoricalOp.COLIMIT: CategoricalDomain.LOGIC_CATEGORICAL,
    CategoricalOp.YONEDA: CategoricalDomain.LOGIC_CATEGORICAL,
}

# -------------------------------------------------------------------------
# ROUTER STUB
# -------------------------------------------------------------------------



class Result:
    def __init__(self, val=None, err=None):
        self.val = val
        self.err = err
    @property
    def is_err(self): return self.err is not None
    @property
    def is_ok(self): return self.err is None
    def unwrap(self): return self.val

class KernelRouter:
    @staticmethod
    def get_kernel_anchors(sig: CategoricalSignature) -> Result:
        """
        Resolves the Lambdas needed for a signature.
        """
        anchors = {
            "modules": [],
            "lambda_ids": [],
            "primitives": [],
            "functions": []
        }

        for op in sig.required_ops:
            if op in KERNEL_LAMBDA_REGISTRY:
                entry = KERNEL_LAMBDA_REGISTRY[op]
                if entry["module"] not in anchors["modules"]:
                    anchors["modules"].append(entry["module"])
                    anchors["lambda_ids"].append(entry["lambda_id"])

        return Result(val=anchors)

# -------------------------------------------------------------------------
# CLASSIFIER BRIDGE
# -------------------------------------------------------------------------

class CategoricalClassifier:
    """
    Bridges the Omega Layer to the Machinery Layer.
    Uses the real CategoricalRouter to classify text.
    """
    @staticmethod
    def classify(problem: str) -> Result:
        try:
            # Lazy import to avoid circular dependency if structure changes
            from anomalon_kernel.infrastructure.router.categorical_router import get_router

            router = get_router()
            signature = router.route(problem)

            if not signature:
                # Fallback / Default
                return Result(val=CategoricalSignature(
                    required_ops=[CategoricalOp.SHEAF],
                    domains=[CategoricalDomain.SOFTWARE_ENGINEERING],
                    keywords=[],
                    confidence=0.1
                ))

            # Map Machinery Signature to Omega Signature
            # Heuristic mapping based on signature name

            required_ops = [CategoricalOp.SHEAF] # Default
            if "Morphism" in signature.theoretic_equivalent:
                required_ops = [CategoricalOp.YONEDA, CategoricalOp.KAN_EXTENSION]
            elif "Commutative" in signature.theoretic_equivalent:
                required_ops = [CategoricalOp.LIMIT, CategoricalOp.COLIMIT]
            elif "Minimize" in signature.theoretic_equivalent:
                required_ops = [CategoricalOp.ADJUNCTION]
            elif "Cohomology" in signature.theoretic_equivalent:
                required_ops = [CategoricalOp.SHEAF, CategoricalOp.DECOHERENCE]

            return Result(val=CategoricalSignature(
                required_ops=required_ops,
                domains=[CategoricalDomain.LOGIC_CATEGORICAL],
                keywords=signature.source_concept.split(),
                confidence=signature.score
            ))

        except Exception as e:
            # Fallback for reliability
            return Result(err=str(e))

