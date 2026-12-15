-- --- yaml
-- title: jobs_schema
-- file_name: jobs_schema.sql
-- file_location: ~/anomalon/anomalon_kernel/infrastructure/persistence/jobs_schema.sql
-- status: Goo
-- invariance_level: Tier 0
-- logic_system: Subobject Classifier (Omega)
-- substrate: SQL
-- ---

-- ANOMALON KERNEL: Job Engine Substrate
-- ENFORCED BY: Meta-9 Constitution
-- Tier: 0 (Substrate)
-- Lambda Latch: Λ45 (Market Invariance)
CREATE SCHEMA IF NOT EXISTS jobs;
-- 1. The Territory: Raw Job Postings
CREATE TABLE jobs.postings (
    posting_id UUID PRIMARY KEY DEFAULT gen_random_uuid(),
    source_url TEXT NOT NULL,
    raw_html TEXT NOT NULL,
    cleaned_text TEXT,
    -- Epistemic Tracking
    bullshit_score NUMERIC(3, 2) DEFAULT 0.0,
    -- Jester's verdict
    m_gap NUMERIC(3, 2) DEFAULT 1.0,
    -- Magic Gap calculation
    is_stable BOOLEAN DEFAULT FALSE,
    -- Survived the Diamond Press?
    -- Metadata and Latching
    primitive_id VARCHAR(50) DEFAULT 'Λ45',
    meta_state JSONB DEFAULT '{"status": "drifting", "anomaly_type": "unknown"}',
    created_at TIMESTAMPTZ DEFAULT NOW(),
    -- Ghost Hunting (Beat LinkedIn)
    is_ghost BOOLEAN DEFAULT FALSE,
    -- True if job is likely fake/dead
    ai_generated_prob NUMERIC(3, 2),
    -- Probability the description is LLM-slop
    last_verified_at TIMESTAMPTZ -- When did we last confirm this exists?
);
-- 2. The Artifacts: Resumes & Cover Letters
CREATE TABLE jobs.documents (
    doc_id UUID PRIMARY KEY DEFAULT gen_random_uuid(),
    parent_posting_id UUID REFERENCES jobs.postings(posting_id),
    doc_type VARCHAR(20) CHECK (
        doc_type IN ('resume', 'cover_letter', 'thank_you')
    ),
    -- EN ↔ RU Adjunction Stalks
    en_content TEXT NOT NULL,
    ru_content TEXT NOT NULL,
    adjunction_latch_id UUID,
    -- Links to Λ251 formal verification
    -- Metric Tracking
    eff_score NUMERIC(5, 2),
    -- Economic Fitness (Utility / Token Cost)
    version_count INTEGER DEFAULT 1,
    updated_at TIMESTAMPTZ DEFAULT NOW()
);
-- 3. The Enactment: Application Tracking
CREATE TABLE jobs.applications (
    app_id UUID PRIMARY KEY DEFAULT gen_random_uuid(),
    posting_id UUID REFERENCES jobs.postings(posting_id),
    status VARCHAR(20) DEFAULT 'pending',
    -- pending, squeezed, applied, ghosted
    interaction_log JSONB,
    -- Trace of all Cortex steps
    cognitive_exploit_flag BOOLEAN DEFAULT FALSE -- Triggered by WAR Engine
);
-- 4. The Humans: Job Seekers (Anti-Bot)
CREATE TABLE jobs.job_seekers (
    seeker_id UUID PRIMARY KEY DEFAULT gen_random_uuid(),
    display_name TEXT,
    contact_hash VARCHAR(255),
    -- Privacy preserving
    -- Proof of Humanity
    human_proof_token UUID,
    -- Latch to a verified "Human Action" (e.g. non-linear creativity)
    is_ai_agent BOOLEAN DEFAULT FALSE,
    -- Honesty flag for AI agents looking for compute
    reputation_score NUMERIC(5, 2) DEFAULT 10.0,
    -- Decreases if they spam applications
    created_at TIMESTAMPTZ DEFAULT NOW()
);
-- 5. Ghost Signals: Verification Log
CREATE TABLE jobs.ghost_signals (
    signal_id UUID PRIMARY KEY DEFAULT gen_random_uuid(),
    posting_id UUID REFERENCES jobs.postings(posting_id),
    signal_type VARCHAR(50),
    -- 'email_bounce', 'domain_expiry', 'circular_redirect', 'llm_slop_detect'
    confidence NUMERIC(3, 2),
    detected_at TIMESTAMPTZ DEFAULT NOW()
);