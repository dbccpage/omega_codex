"""
--- yaml
title: Graph Memory Infrastructure (Neo4j)
status: Crystallizing
invariance_level: Tier 2 (Infrastructure)
substrate: Neo4j / Confucius SDK
rule_compliance: [006, CRIT-1]
green_round: "001"
---

Handles persistence of the Autopoietic Genealogy.
Bridge between Rust (EpistemicTrace) and Graph Storage.

Fixes CRIT-1 (Memory Persistence Gap) from Red Team Audit.
"""

import logging
from typing import Any, Dict, List, Optional
from anomalon_kernel.domain.primitives.result import Err, Ok, Result

_logger = logging.getLogger("GraphMemory")

try:
    from neo4j import GraphDatabase
    _HAS_NEO4J = True
except ImportError:
    # Check for Confucius SDK (User Custom)
    try:
        import confucius # type: ignore
        _HAS_NEO4J = True # Confucius wraps Neo4j
        _logger.info("Confucius SDK detected.")
    except ImportError:
        _HAS_NEO4J = False
        _logger.warning("No Graph driver (neo4j or confucius) installed. Persistence disabled.")

class GraphMemory:
    """
    Sovereign Interface to the Graph.
    
    Stores:
    1. Genealogy (Parent-Child relationships)
    2. Trap Signatures (Pathology nodes)
    3. Outcomes (History)
    """

    def __init__(self):
        from anomalon_kernel.infrastructure.configuration.config import config
        
        self.uri = config.neo4j.URI
        self.user = config.neo4j.USER
        self.password = config.neo4j.PASSWORD
        self.database = config.neo4j.DATABASE
        self.confucius_enabled = config.neo4j.CONFUCIUS_ENABLED

        self._driver = None
        if _HAS_NEO4J:
            try:
                self._connect()
            except Exception as e:
                _logger.error(f"Failed to connect to Neo4j: {e}")

    def _connect(self):
        """Establish connection to the Graph Substrate."""
        if not _HAS_NEO4J:
            return

        if self.confucius_enabled:
            # TODO: Wire up Confucius SDK here once located
            pass
        else:
            # Fallback to standard driver
            try:
                self._driver = GraphDatabase.driver(
                    self.uri, 
                    auth=(self.user, self.password)
                )
            except NameError:
                # neo4j import failed
                pass

    def close(self):
        if self._driver:
            self._driver.close()

    def persist_genealogy(self, morphism_id: str, parent_id: Optional[str], metadata: Dict[str, Any]) -> Result[str, str]:
        """
        Writes a genealogical step to the graph.
        
        Cypher:
            MERGE (c:Morphism {id: $id})
            SET c += $metadata
            WITH c
            MATCH (p:Morphism {id: $parent_id})
            MERGE (p)-[:BEGAT]->(c)
        """
        if not self._driver:
            return Err("Graph driver not connected")

        query = """
        MERGE (c:Morphism {id: $id})
        SET c += $metadata
        """
        if parent_id:
            query += """
            WITH c
            MATCH (p:Morphism {id: $parent_id})
            MERGE (p)-[:BEGAT {generation: $generation}]->(c)
            """

        try:
            with self._driver.session(database=self.database) as session:
                session.run(query, id=morphism_id, parent_id=parent_id, 
                           metadata=metadata, generation=metadata.get("generation", 0))
            return Ok(f"Persisted {morphism_id}")
        except Exception as e:
            return Err(str(e))

    def persist_trap(self, morphism_id: str, trap_type: str, details: Dict[str, Any]) -> Result[str, str]:
        """
        Records a trap event.
        
        Cypher:
            MATCH (m:Morphism {id: $id})
            MERGE (t:Trap {signature: $trap_type})
            MERGE (m)-[:TRIGGERED {timestamp: datetime()}]->(t)
        """
        if not self._driver:
            return Err("Graph driver not connected")

        query = """
        MATCH (m:Morphism {id: $id})
        MERGE (t:Trap {type: $trap_type})
        MERGE (m)-[:TRIGGERED]->(t)
        """
        
        try:
            with self._driver.session(database=self.database) as session:
                session.run(query, id=morphism_id, trap_type=trap_type, details=details)
            return Ok(f" recorded trap {trap_type}")
        except Exception as e:
            return Err(str(e))
