"""Legacy pipeline engines - DEPRECATED.

DEPRECATION NOTICE (Phase 4 Kernel Crystallization):
    These engines use the OLD service_lib.service_base.Engine base class.
    New engines should extend backend.engines.service_base.Engine (ADR-034-001).

Migration status:
    - ClaimsEngine: MIGRATED -> backend.engines.claims.ClaimsEngine
    - EmbeddingEngine: MIGRATED -> backend.engines.embedding.EmbeddingEngine
    - DevelopmentEngine: Use backend.sdlc.development.engine.DevelopmentEngine
    - Others: Pending migration or deletion
"""

# Migrated engines: re-export from new locations
try:
    from anomalon_kernel.application.services.claims import ClaimsEngine
except ImportError:
    from anomalon_kernel.application.services.service_lib.components.claims_engine import ClaimsEngine

try:
    from anomalon_kernel.application.services.embedding import EmbeddingEngine, EmbeddingResult
except ImportError:
    from anomalon_kernel.application.services.service_lib.components.embedding_engine import EmbeddingEngine, EmbeddingResult

# Legacy engines: still here but deprecated

# Legacy engines: still here but deprecated
# from anomalon_kernel.application.services.service_lib.components.development_engine import (
#     DevelopmentEngine,
#     WorkflowResult,
# )
# from anomalon_kernel.application.services.service_lib.components.maintenance_engine import (
#     MaintenanceEngine,
#     PipelineHealth,
#     RequeueResult,
#     TableConfig,
# )
from anomalon_kernel.application.services.service_lib.components.quotes_engine import QuotesEngine
# from anomalon_kernel.application.services.service_lib.components.scraper_engine import ScraperEngine
# from anomalon_kernel.application.services.service_lib.components.seeder_engine import SeederEngine, URLEntry
# from anomalon_kernel.application.services.service_lib.components.text_extractor_engine import TextExtractorEngine


__all__ = [
    # Migrated (re-exported from new locations)
    "ClaimsEngine",
    "EmbeddingEngine",
    "EmbeddingResult",
    # Legacy (pending migration)
    "QuotesEngine",
]
