-- =============================================================================
-- SOVEREIGN IN-ENGINE SQL CONTRACT SPECIFICATION (V1)
-- AuthorityEffect: None.
--
-- Replaces external documentation files with declarative database constraints.
-- Enforced fail-closed directly by SQLite / PostgreSQL engines.
-- =============================================================================

-- 1. Domain Constraints (PostgreSQL) / Type Constraints
-- In PostgreSQL: CREATE DOMAIN non_empty_str AS TEXT CHECK (length(trim(VALUE)) > 0);
-- In SQLite: Enforced via CHECK constraints on table columns.

-- 2. Declarative Table Contracts
CREATE TABLE IF NOT EXISTS in_code_contract_receipts (
    receipt_id TEXT PRIMARY KEY,
    contract_id TEXT NOT NULL CHECK (length(contract_id) >= 5 AND contract_id LIKE 'urn:omega:%'),
    runtime_language TEXT NOT NULL CHECK (runtime_language IN ('rust', 'python', 'sql', 'lean4')),
    verdict TEXT NOT NULL CHECK (verdict IN ('PASS', 'FAIL', 'REFUSED')),
    payload_sha256 TEXT NOT NULL CHECK (length(payload_sha256) = 64),
    cycle_index INTEGER NOT NULL CHECK (cycle_index >= 0),
    created_at TIMESTAMP WITH TIME ZONE DEFAULT CURRENT_TIMESTAMP NOT NULL
);

-- 3. State Transition Flow Contract
CREATE TABLE IF NOT EXISTS in_code_contract_transitions (
    transition_id TEXT PRIMARY KEY,
    receipt_id TEXT NOT NULL REFERENCES in_code_contract_receipts(receipt_id) ON DELETE RESTRICT,
    from_state TEXT NOT NULL CHECK (from_state IN ('UNVERIFIED', 'VERIFIED')),
    to_state TEXT NOT NULL CHECK (to_state IN ('VERIFIED', 'ADMITTED')),
    transition_hash TEXT NOT NULL CHECK (length(transition_hash) = 64),
    -- Contract Invariant: from_state and to_state must represent valid forward progress
    CONSTRAINT valid_forward_transition CHECK (
        (from_state = 'UNVERIFIED' AND to_state = 'VERIFIED') OR
        (from_state = 'VERIFIED' AND to_state = 'ADMITTED')
    )
);

-- 4. Audit Index Fences
CREATE INDEX IF NOT EXISTS idx_contract_receipts_lookup
    ON in_code_contract_receipts (contract_id, runtime_language, verdict);
