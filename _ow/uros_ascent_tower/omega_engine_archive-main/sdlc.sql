-- PostgreSQL database dump: sdlc
-- Date: 2026-03-13T19:09:28.430631
-- Host: 34.28.15.236:5432

-- Extensions
CREATE EXTENSION IF NOT EXISTS "google_vacuum_mgmt";

CREATE SCHEMA IF NOT EXISTS "agents";
CREATE SCHEMA IF NOT EXISTS "engines";
CREATE SCHEMA IF NOT EXISTS "events";
CREATE SCHEMA IF NOT EXISTS "google_vacuum_mgmt";
CREATE SCHEMA IF NOT EXISTS "omega";
CREATE SCHEMA IF NOT EXISTS "orch";
CREATE SCHEMA IF NOT EXISTS "sentinel";
CREATE SCHEMA IF NOT EXISTS "sprints";
CREATE SCHEMA IF NOT EXISTS "symmetry";

-- Custom enum types
CREATE TYPE "agents"."hook_type" AS ENUM ('PreToolCall', 'PostToolCall', 'Notification', 'Stop', 'Custom', 'AgentStart', 'AgentComplete');
CREATE TYPE "agents"."ontology_relation_type" AS ENUM ('CONTAINS', 'PRODUCES', 'GOVERNS', 'DERIVES_FROM', 'DELEGATES_TO', 'REPORTS_TO');
CREATE TYPE "agents"."skill_type" AS ENUM ('faculty', 'router', 'specialty', 'standalone');

-- Sequences
CREATE SEQUENCE IF NOT EXISTS "agents"."councils_council_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 32767 START 1 CACHE 1 NO CYCLE;
SELECT setval('agents.councils_council_id_seq', 19, true);
CREATE SEQUENCE IF NOT EXISTS "agents"."sprint_events_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "omega"."traces_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
SELECT setval('omega.traces_id_seq', 4, true);
CREATE SEQUENCE IF NOT EXISTS "sentinel"."alerts_alert_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "sentinel"."crystallizer_memory_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "sentinel"."enforcements_enforcement_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "sentinel"."execution_logs_log_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "sentinel"."observations_observation_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
SELECT setval('sentinel.observations_observation_id_seq', 102, true);

-- Tables

CREATE TABLE IF NOT EXISTS "agents"."abstraction_layers" (
    "layer_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "layer_number" integer NOT NULL,
    "name" text NOT NULL,
    "greek_name" text,
    "description" text,
    "contains_type" text,
    "technical_component" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "updated_at" timestamp with time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "agents"."agent_councils" (
    "agent_id" uuid NOT NULL,
    "council_id" smallint NOT NULL,
    "created_at" timestamp without time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "agents"."agents" (
    "agent_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "agent_name" character varying(200) NOT NULL,
    "description" text,
    "created_at" timestamp with time zone DEFAULT now(),
    "updated_at" timestamp with time zone DEFAULT now(),
    "path" text,
    "tools" "text"[] DEFAULT '{}'::text[],
    "skill_id" uuid,
    "council_abbrev" character varying(10)
);

CREATE TABLE IF NOT EXISTS "agents"."councils" (
    "council_id" smallint DEFAULT nextval('agents.councils_council_id_seq'::regclass) NOT NULL,
    "parent_code" smallint,
    "name" character varying(100) NOT NULL,
    "level" smallint,
    "description" text,
    "created_at" timestamp without time zone DEFAULT now(),
    "english_name" text,
    "abbrev" text,
    "engines" "text"[],
    "inactive_date" timestamp with time zone
);

CREATE TABLE IF NOT EXISTS "agents"."evaluation_metrics_templates" (
    "eval_metrics_template_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "eval_metrics_template_name" character varying(100) NOT NULL,
    "eval_metrics_template_version" character varying(10) NOT NULL,
    "eval_metrics_template_json" jsonb NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "updated_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "agents"."evaluations_sprints" (
    "evaluation_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "sprint_id" uuid,
    "agent_id" uuid NOT NULL,
    "evaluation_json" jsonb NOT NULL,
    "eval_hash" character varying(64) NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "created_by" character varying(100) NOT NULL,
    "phase" character varying(10) DEFAULT 'start'::character varying,
    "agent_code" character varying(100),
    "task_code" character varying(100),
    "sprint_id_int" integer,
    "start_client_request_id" uuid,
    "end_client_request_id" uuid,
    "start_evaluation_id" uuid,
    "start_hash" character varying(64),
    "brier_score" numeric,
    "lifetime_events" jsonb DEFAULT '[]'::jsonb,
    "telemetry" jsonb DEFAULT '{}'::jsonb,
    "schema_version" character varying(10) DEFAULT '6.2'::character varying,
    "targets_json" jsonb,
    "outcomes_json" jsonb,
    "brier_scores_json" jsonb,
    "duration_estimate_json" jsonb,
    "actual_duration_minutes" integer,
    "execution_tier" text,
    "model_used" text,
    "tokens_consumed" integer DEFAULT 0,
    "execution_time_ms" integer,
    "pattern_signature" text,
    "codification_candidate" boolean DEFAULT false
);

CREATE TABLE IF NOT EXISTS "agents"."hierarchy_levels" (
    "level_id" integer NOT NULL,
    "level_code" character varying(50) NOT NULL,
    "level_name" character varying(100) NOT NULL,
    "max_children" integer NOT NULL,
    "description" text,
    "created_at" timestamp without time zone DEFAULT CURRENT_TIMESTAMP
);

CREATE TABLE IF NOT EXISTS "agents"."hook_assignments" (
    "assignment_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "hook_id" uuid NOT NULL,
    "agent_name" text NOT NULL,
    "session_id" text,
    "is_active" boolean DEFAULT true NOT NULL,
    "priority" integer DEFAULT 0 NOT NULL,
    "config" jsonb,
    "assigned_at" timestamp with time zone DEFAULT now() NOT NULL,
    "expires_at" timestamp with time zone,
    "assigned_by" text
);

CREATE TABLE IF NOT EXISTS "agents"."hook_definitions" (
    "hook_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "name" text NOT NULL,
    "hook_type" "hook_type" NOT NULL,
    "description" text NOT NULL,
    "matcher_pattern" text,
    "source_typescript" text NOT NULL,
    "source_hash" text,
    "is_active" boolean DEFAULT true NOT NULL,
    "execution_order" integer DEFAULT 0 NOT NULL,
    "filesystem_path" text,
    "last_synced_at" timestamp with time zone,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "updated_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "agents"."ontology_relations" (
    "relation_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "source_layer_id" uuid NOT NULL,
    "target_layer_id" uuid NOT NULL,
    "relation_type" "ontology_relation_type" NOT NULL,
    "description" text,
    "cardinality" text,
    "is_transitive" boolean DEFAULT false NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "agents"."skill_invocations" (
    "invocation_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "skill_id" character varying(100) NOT NULL,
    "agent_id" uuid,
    "agent_code" character varying(100),
    "session_id" character varying(100),
    "sprint_id" integer,
    "tool_name" character varying(100),
    "success" boolean,
    "duration_ms" integer,
    "context" jsonb,
    "invoked_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "agents"."skills" (
    "skill_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "slug" text NOT NULL,
    "name" text NOT NULL,
    "description" text NOT NULL,
    "trigger_phrases" "text"[],
    "associated_files" jsonb DEFAULT '{}'::jsonb,
    "templates" "text"[],
    "is_user_invocable" boolean DEFAULT false NOT NULL,
    "is_active" boolean DEFAULT true NOT NULL,
    "filesystem_path" text,
    "folder_hash" text,
    "last_synced_at" timestamp with time zone,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "updated_at" timestamp with time zone DEFAULT now() NOT NULL,
    "specialties" jsonb,
    "shared_refs" "text"[],
    "parent_skill" text,
    "skill_type" text,
    "times_invoked" integer DEFAULT 0 NOT NULL,
    "last_used_at" timestamp with time zone
);

CREATE TABLE IF NOT EXISTS "agents"."sprint_events" (
    "id" integer DEFAULT nextval('agents.sprint_events_id_seq'::regclass) NOT NULL,
    "event_type" character varying(50) NOT NULL,
    "sprint_id" character varying(50) NOT NULL,
    "phase" character varying(100) NOT NULL,
    "step_name" character varying(200),
    "timestamp" timestamp with time zone DEFAULT now() NOT NULL,
    "metadata" jsonb
);

CREATE TABLE IF NOT EXISTS "agents"."subagent_invocations" (
    "invocation_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "parent_invocation_id" uuid,
    "parent_agent_name" text,
    "agent_name" text NOT NULL,
    "agent_type" text,
    "depth" integer DEFAULT 0 NOT NULL,
    "lineage_path" text,
    "task_description" text,
    "task_code" text,
    "sprint_id" integer,
    "session_id" text,
    "status" text DEFAULT 'spawned'::text NOT NULL,
    "result_summary" text,
    "error_message" text,
    "spawned_at" timestamp with time zone DEFAULT now() NOT NULL,
    "completed_at" timestamp with time zone
);

CREATE TABLE IF NOT EXISTS "engines"."engines" (
    "engine_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "parent_engine_id" uuid,
    "code" character varying(50) NOT NULL,
    "name" character varying(100) NOT NULL,
    "description" text,
    "capabilities" json DEFAULT '[]'::json NOT NULL,
    "config" jsonb DEFAULT '{}'::jsonb NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "updated_at" timestamp with time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "events"."event_spine" (
    "id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "transition_id" uuid,
    "payload" jsonb DEFAULT '{}'::jsonb NOT NULL,
    "verification_status" text DEFAULT 'tentative'::text NOT NULL,
    "verification_token" uuid DEFAULT gen_random_uuid(),
    "invertible_fingerprint" bytea,
    "cegar_refinement_count" integer DEFAULT 0 NOT NULL,
    "spectral_signature" jsonb,
    "spectral_consensus_score" numeric,
    "verification_heat_cost" numeric DEFAULT '0'::numeric,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "omega"."traces" (
    "id" integer DEFAULT nextval('omega.traces_id_seq'::regclass) NOT NULL,
    "trace_id" character varying,
    "morphism_id" character varying,
    "verdict_tier" character varying,
    "perception" jsonb,
    "execution" jsonb,
    "verdict" jsonb,
    "forensics" jsonb,
    "lineage" jsonb,
    "created_at" timestamp with time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "orch"."agent_runs" (
    "run_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "fanout_group_id" uuid NOT NULL,
    "agent_id" uuid NOT NULL,
    "prompt_id" uuid,
    "stage" character varying(50) NOT NULL,
    "fanout_rank" smallint DEFAULT 0 NOT NULL,
    "input_data" jsonb,
    "output_data" jsonb,
    "self_eval_json" jsonb,
    "self_eval_tlv" bytea,
    "status" character varying(20) DEFAULT 'pending'::character varying NOT NULL,
    "error_message" text,
    "created_at" timestamp with time zone DEFAULT now(),
    "started_at" timestamp with time zone,
    "completed_at" timestamp with time zone,
    "token_count_input" integer,
    "token_count_output" integer,
    "processing_time_ms" integer,
    "estimated_cost_usd" numeric
);

CREATE TABLE IF NOT EXISTS "orch"."escalations" (
    "escalation_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "fanout_group_id" uuid,
    "trigger_type" character varying(50) NOT NULL,
    "affected_agents" jsonb,
    "evidence" text,
    "escalation_level" character varying(20) NOT NULL,
    "urgency" character varying(20) DEFAULT 'routine'::character varying NOT NULL,
    "status" character varying(20) DEFAULT 'open'::character varying NOT NULL,
    "assigned_to" character varying(100),
    "resolution_notes" text,
    "resolved_at" timestamp with time zone,
    "created_at" timestamp with time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "orch"."fanout_groups" (
    "fanout_group_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "pipeline_id" uuid,
    "input_url" text,
    "input_hash" character varying(64),
    "input_metadata" jsonb,
    "status" character varying(20) DEFAULT 'pending'::character varying NOT NULL,
    "current_stage" character varying(50),
    "created_at" timestamp with time zone DEFAULT now(),
    "started_at" timestamp with time zone,
    "completed_at" timestamp with time zone,
    "final_decision" character varying(20),
    "decision_confidence" character varying(20),
    "rejection_reason" text
);

CREATE TABLE IF NOT EXISTS "orch"."media_audit_payloads" (
    "payload_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "run_id" uuid NOT NULL,
    "audit_header_flags" smallint DEFAULT 0 NOT NULL,
    "overall_integrity" character varying(10),
    "asset_count" smallint DEFAULT 0 NOT NULL,
    "assets" jsonb,
    "credit_table" jsonb,
    "tlv_bytes" bytea,
    "created_at" timestamp with time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "orch"."pipelines" (
    "pipeline_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "pipeline_name" character varying(100) NOT NULL,
    "pipeline_slug" character varying(50) NOT NULL,
    "description" text,
    "stages" jsonb NOT NULL,
    "fanout_config" jsonb,
    "is_active" boolean DEFAULT true,
    "created_at" timestamp with time zone DEFAULT now(),
    "updated_at" timestamp with time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "orch"."self_eval_payloads" (
    "payload_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "run_id" uuid NOT NULL,
    "self_eval_flags" smallint DEFAULT 0 NOT NULL,
    "domain_flags" smallint DEFAULT 0 NOT NULL,
    "spec_alignment" smallint,
    "epistemic_humility" smallint,
    "coherence" smallint,
    "faithfulness_to_input" smallint,
    "e_embodied" smallint,
    "e_embedded" smallint,
    "e_enacted" smallint,
    "e_extended" smallint,
    "e_affective" smallint,
    "what_i_did_well" text,
    "what_i_struggled_with" text,
    "where_i_may_have_erred" text,
    "confidence_in_output" character varying(20),
    "would_benefit_from_human_review" boolean,
    "uncertain_claims" jsonb,
    "tlv_bytes" bytea,
    "created_at" timestamp with time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "public"."alembic_version" (
    "version_num" character varying(32) NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."alembic_version_sdlc" (
    "version_num" character varying(32) NOT NULL
);

CREATE TABLE IF NOT EXISTS "sentinel"."alerts" (
    "alert_id" integer DEFAULT nextval('sentinel.alerts_alert_id_seq'::regclass) NOT NULL,
    "raised_at" timestamp without time zone DEFAULT now() NOT NULL,
    "alert_type" character varying(100) NOT NULL,
    "severity" character varying(20) NOT NULL,
    "subject_id" character varying(200) NOT NULL,
    "message" text,
    "details" jsonb,
    "resolved_at" timestamp without time zone,
    "resolved_by" character varying(100),
    "resolution_notes" text
);

CREATE TABLE IF NOT EXISTS "sentinel"."blobs" (
    "blob_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "blob_type" character varying(10) NOT NULL,
    "created_at" timestamp without time zone DEFAULT now() NOT NULL,
    "agent_name" character varying(200) NOT NULL,
    "spawned_by" character varying(100),
    "task_code" character varying(200),
    "sprint_id" integer,
    "blob_1_id" uuid,
    "data" jsonb NOT NULL,
    "brier_score" numeric
);

CREATE TABLE IF NOT EXISTS "sentinel"."crystallizer_memory" (
    "id" integer DEFAULT nextval('sentinel.crystallizer_memory_id_seq'::regclass) NOT NULL,
    "pattern_hash" character varying(64) NOT NULL,
    "resolution_text" text NOT NULL,
    "occurrence_count" integer DEFAULT 1 NOT NULL,
    "first_seen" timestamp with time zone DEFAULT now() NOT NULL,
    "last_seen" timestamp with time zone DEFAULT now() NOT NULL,
    "crystallized_at" timestamp with time zone,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "sentinel"."enforcements" (
    "enforcement_id" integer DEFAULT nextval('sentinel.enforcements_enforcement_id_seq'::regclass) NOT NULL,
    "enforced_at" timestamp without time zone DEFAULT now() NOT NULL,
    "alert_id" integer,
    "enforcement_type" character varying(100) NOT NULL,
    "target_type" character varying(50) NOT NULL,
    "target_id" character varying(200) NOT NULL,
    "approved_by" character varying(100),
    "authorization_level" character varying(20) NOT NULL,
    "details" jsonb,
    "result" character varying(50)
);

CREATE TABLE IF NOT EXISTS "sentinel"."execution_logs" (
    "log_id" integer DEFAULT nextval('sentinel.execution_logs_log_id_seq'::regclass) NOT NULL,
    "logged_at" timestamp without time zone DEFAULT now() NOT NULL,
    "action" character varying(20) NOT NULL,
    "agent_name" character varying(100) NOT NULL,
    "skill_name" character varying(100),
    "status" character varying(20),
    "details" jsonb,
    "sprint_id" character varying(50),
    "pipeline_id" character varying(50),
    "duration_ms" integer
);

CREATE TABLE IF NOT EXISTS "sentinel"."observations" (
    "observation_id" integer DEFAULT nextval('sentinel.observations_observation_id_seq'::regclass) NOT NULL,
    "observed_at" timestamp without time zone DEFAULT now() NOT NULL,
    "observation_type" character varying(50) NOT NULL,
    "subject_type" character varying(50) NOT NULL,
    "subject_id" character varying(200) NOT NULL,
    "details" jsonb,
    "severity" character varying(20) DEFAULT 'INFO'::character varying NOT NULL,
    "blob_hash" text
);

CREATE TABLE IF NOT EXISTS "sprints"."sprints" (
    "sprint_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "sprint_code" character varying(20) NOT NULL,
    "goal" text NOT NULL,
    "sprint_type" character varying(50) DEFAULT 'feature'::character varying NOT NULL,
    "status" character varying(20) DEFAULT 'planning'::character varying NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "started_at" timestamp with time zone,
    "completed_at" timestamp with time zone,
    "created_by" character varying(100) DEFAULT 'blackrod'::character varying NOT NULL,
    "metadata" jsonb DEFAULT '{}'::jsonb
);

CREATE TABLE IF NOT EXISTS "symmetry"."minds" (
    "mind_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "agent_id" character varying(200) NOT NULL,
    "hilbert_point" jsonb NOT NULL,
    "coherence" double precision NOT NULL,
    "entropy" double precision NOT NULL,
    "symmetry_group" character varying(100) NOT NULL,
    "created_at" timestamp without time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "symmetry"."phase_transitions" (
    "transition_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "mind_id" uuid NOT NULL,
    "old_group" character varying(100) NOT NULL,
    "new_group" character varying(100) NOT NULL,
    "trigger" text,
    "transitioned_at" timestamp without time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "symmetry"."symmetry_breaks" (
    "break_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "mind_id" uuid NOT NULL,
    "distance" double precision NOT NULL,
    "threshold" double precision NOT NULL,
    "break_type" character varying(50) NOT NULL,
    "evidence" text,
    "detected_at" timestamp without time zone DEFAULT now() NOT NULL
);

-- Primary keys and unique constraints
ALTER TABLE "agents"."abstraction_layers" ADD CONSTRAINT "abstraction_layers_name_key" UNIQUE (name);
ALTER TABLE "agents"."abstraction_layers" ADD CONSTRAINT "abstraction_layers_pkey" PRIMARY KEY (layer_id);
ALTER TABLE "agents"."agent_councils" ADD CONSTRAINT "agent_councils_pkey" PRIMARY KEY (agent_id, council_id);
ALTER TABLE "agents"."agents" ADD CONSTRAINT "agents_agent_name_unique" UNIQUE (agent_name);
ALTER TABLE "agents"."agents" ADD CONSTRAINT "agents_pkey" PRIMARY KEY (agent_id);
ALTER TABLE "agents"."councils" ADD CONSTRAINT "councils_name_key" UNIQUE (name);
ALTER TABLE "agents"."councils" ADD CONSTRAINT "councils_pkey" PRIMARY KEY (council_id);
ALTER TABLE "agents"."evaluation_metrics_templates" ADD CONSTRAINT "evaluation_metrics_templates_pkey" PRIMARY KEY (eval_metrics_template_id);
ALTER TABLE "agents"."evaluation_metrics_templates" ADD CONSTRAINT "uq_eval_metrics_template_name_version" UNIQUE (eval_metrics_template_name, eval_metrics_template_version);
ALTER TABLE "agents"."evaluations_sprints" ADD CONSTRAINT "evaluations_sprints_pkey" PRIMARY KEY (evaluation_id);
ALTER TABLE "agents"."hierarchy_levels" ADD CONSTRAINT "hierarchy_levels_level_code_key" UNIQUE (level_code);
ALTER TABLE "agents"."hierarchy_levels" ADD CONSTRAINT "hierarchy_levels_pkey" PRIMARY KEY (level_id);
ALTER TABLE "agents"."hook_assignments" ADD CONSTRAINT "hook_assignments_pkey" PRIMARY KEY (assignment_id);
ALTER TABLE "agents"."hook_assignments" ADD CONSTRAINT "uq_hook_assignment_unique" UNIQUE (hook_id, agent_name, session_id);
ALTER TABLE "agents"."hook_definitions" ADD CONSTRAINT "hook_definitions_name_key" UNIQUE (name);
ALTER TABLE "agents"."hook_definitions" ADD CONSTRAINT "hook_definitions_pkey" PRIMARY KEY (hook_id);
ALTER TABLE "agents"."ontology_relations" ADD CONSTRAINT "ontology_relations_pkey" PRIMARY KEY (relation_id);
ALTER TABLE "agents"."ontology_relations" ADD CONSTRAINT "uq_ontology_relations_source_target_type" UNIQUE (source_layer_id, target_layer_id, relation_type);
ALTER TABLE "agents"."skill_invocations" ADD CONSTRAINT "skill_invocations_pkey" PRIMARY KEY (invocation_id);
ALTER TABLE "agents"."skills" ADD CONSTRAINT "skill_definitions_v2_pkey" PRIMARY KEY (skill_id);
ALTER TABLE "agents"."skills" ADD CONSTRAINT "skill_definitions_v2_slug_key" UNIQUE (slug);
ALTER TABLE "agents"."skills" ADD CONSTRAINT "uq_skills_name" UNIQUE (name);
ALTER TABLE "agents"."sprint_events" ADD CONSTRAINT "sprint_events_pkey" PRIMARY KEY (id);
ALTER TABLE "agents"."subagent_invocations" ADD CONSTRAINT "subagent_invocations_pkey" PRIMARY KEY (invocation_id);
ALTER TABLE "engines"."engines" ADD CONSTRAINT "engines_code_key" UNIQUE (code);
ALTER TABLE "engines"."engines" ADD CONSTRAINT "engines_pkey" PRIMARY KEY (engine_id);
ALTER TABLE "events"."event_spine" ADD CONSTRAINT "event_spine_pkey" PRIMARY KEY (id);
ALTER TABLE "omega"."traces" ADD CONSTRAINT "traces_pkey" PRIMARY KEY (id);
ALTER TABLE "orch"."agent_runs" ADD CONSTRAINT "agent_runs_pkey" PRIMARY KEY (run_id);
ALTER TABLE "orch"."escalations" ADD CONSTRAINT "escalations_pkey" PRIMARY KEY (escalation_id);
ALTER TABLE "orch"."fanout_groups" ADD CONSTRAINT "fanout_groups_pkey" PRIMARY KEY (fanout_group_id);
ALTER TABLE "orch"."media_audit_payloads" ADD CONSTRAINT "media_audit_payloads_pkey" PRIMARY KEY (payload_id);
ALTER TABLE "orch"."pipelines" ADD CONSTRAINT "pipelines_pipeline_name_key" UNIQUE (pipeline_name);
ALTER TABLE "orch"."pipelines" ADD CONSTRAINT "pipelines_pipeline_slug_key" UNIQUE (pipeline_slug);
ALTER TABLE "orch"."pipelines" ADD CONSTRAINT "pipelines_pkey" PRIMARY KEY (pipeline_id);
ALTER TABLE "orch"."self_eval_payloads" ADD CONSTRAINT "self_eval_payloads_pkey" PRIMARY KEY (payload_id);
ALTER TABLE "public"."alembic_version" ADD CONSTRAINT "alembic_version_pkc" PRIMARY KEY (version_num);
ALTER TABLE "public"."alembic_version_sdlc" ADD CONSTRAINT "alembic_version_sdlc_pkc" PRIMARY KEY (version_num);
ALTER TABLE "sentinel"."alerts" ADD CONSTRAINT "alerts_pkey" PRIMARY KEY (alert_id);
ALTER TABLE "sentinel"."blobs" ADD CONSTRAINT "blobs_pkey" PRIMARY KEY (blob_id);
ALTER TABLE "sentinel"."crystallizer_memory" ADD CONSTRAINT "crystallizer_memory_pkey" PRIMARY KEY (id);
ALTER TABLE "sentinel"."enforcements" ADD CONSTRAINT "enforcements_pkey" PRIMARY KEY (enforcement_id);
ALTER TABLE "sentinel"."execution_logs" ADD CONSTRAINT "execution_logs_pkey" PRIMARY KEY (log_id);
ALTER TABLE "sentinel"."observations" ADD CONSTRAINT "observations_pkey" PRIMARY KEY (observation_id);
ALTER TABLE "sprints"."sprints" ADD CONSTRAINT "sprints_pkey" PRIMARY KEY (sprint_id);
ALTER TABLE "sprints"."sprints" ADD CONSTRAINT "sprints_sprint_code_key" UNIQUE (sprint_code);
ALTER TABLE "symmetry"."minds" ADD CONSTRAINT "minds_pkey" PRIMARY KEY (mind_id);
ALTER TABLE "symmetry"."phase_transitions" ADD CONSTRAINT "phase_transitions_pkey" PRIMARY KEY (transition_id);
ALTER TABLE "symmetry"."symmetry_breaks" ADD CONSTRAINT "symmetry_breaks_pkey" PRIMARY KEY (break_id);

-- Foreign keys
ALTER TABLE "agents"."agent_councils" ADD CONSTRAINT "agent_councils_agent_id_fkey" FOREIGN KEY ("agent_id") REFERENCES "agents"."agents" ("agent_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "agents"."agent_councils" ADD CONSTRAINT "agent_councils_council_id_fkey" FOREIGN KEY ("council_id") REFERENCES "agents"."councils" ("council_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "agents"."agents" ADD CONSTRAINT "agents_skill_id_fkey" FOREIGN KEY ("skill_id") REFERENCES "agents"."skills" ("skill_id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "agents"."councils" ADD CONSTRAINT "fk_councils_parent" FOREIGN KEY ("parent_code") REFERENCES "agents"."councils" ("council_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "agents"."evaluations_sprints" ADD CONSTRAINT "fk_eval_sprints_start_eval" FOREIGN KEY ("start_evaluation_id") REFERENCES "agents"."evaluations_sprints" ("evaluation_id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "agents"."evaluations_sprints" ADD CONSTRAINT "fk_evaluations_agent" FOREIGN KEY ("agent_id") REFERENCES "agents"."agents" ("agent_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "agents"."evaluations_sprints" ADD CONSTRAINT "fk_evaluations_sprints_agent" FOREIGN KEY ("agent_id") REFERENCES "agents"."agents" ("agent_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "agents"."evaluations_sprints" ADD CONSTRAINT "evaluations_sprints_agent_id_fkey" FOREIGN KEY ("agent_id") REFERENCES "agents"."agents" ("agent_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "agents"."hook_assignments" ADD CONSTRAINT "hook_assignments_hook_id_fkey" FOREIGN KEY ("hook_id") REFERENCES "agents"."hook_definitions" ("hook_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "agents"."ontology_relations" ADD CONSTRAINT "ontology_relations_source_layer_id_fkey" FOREIGN KEY ("source_layer_id") REFERENCES "agents"."abstraction_layers" ("layer_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "agents"."ontology_relations" ADD CONSTRAINT "ontology_relations_target_layer_id_fkey" FOREIGN KEY ("target_layer_id") REFERENCES "agents"."abstraction_layers" ("layer_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "agents"."skills" ADD CONSTRAINT "fk_skills_parent_skill" FOREIGN KEY ("parent_skill") REFERENCES "agents"."skills" ("name") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "agents"."subagent_invocations" ADD CONSTRAINT "fk_subagent_parent" FOREIGN KEY ("parent_invocation_id") REFERENCES "agents"."subagent_invocations" ("invocation_id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "engines"."engines" ADD CONSTRAINT "engines_parent_engine_id_fkey" FOREIGN KEY ("parent_engine_id") REFERENCES "engines"."engines" ("engine_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "orch"."agent_runs" ADD CONSTRAINT "agent_runs_fanout_group_id_fkey" FOREIGN KEY ("fanout_group_id") REFERENCES "orch"."fanout_groups" ("fanout_group_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "orch"."escalations" ADD CONSTRAINT "escalations_fanout_group_id_fkey" FOREIGN KEY ("fanout_group_id") REFERENCES "orch"."fanout_groups" ("fanout_group_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "orch"."fanout_groups" ADD CONSTRAINT "fanout_groups_pipeline_id_fkey" FOREIGN KEY ("pipeline_id") REFERENCES "orch"."pipelines" ("pipeline_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "orch"."media_audit_payloads" ADD CONSTRAINT "media_audit_payloads_run_id_fkey" FOREIGN KEY ("run_id") REFERENCES "orch"."agent_runs" ("run_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "orch"."self_eval_payloads" ADD CONSTRAINT "self_eval_payloads_run_id_fkey" FOREIGN KEY ("run_id") REFERENCES "orch"."agent_runs" ("run_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "sentinel"."enforcements" ADD CONSTRAINT "enforcements_alert_id_fkey" FOREIGN KEY ("alert_id") REFERENCES "sentinel"."alerts" ("alert_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "symmetry"."phase_transitions" ADD CONSTRAINT "phase_transitions_mind_id_fkey" FOREIGN KEY ("mind_id") REFERENCES "symmetry"."minds" ("mind_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "symmetry"."symmetry_breaks" ADD CONSTRAINT "symmetry_breaks_mind_id_fkey" FOREIGN KEY ("mind_id") REFERENCES "symmetry"."minds" ("mind_id") ON UPDATE NO ACTION ON DELETE CASCADE;

-- Indexes
CREATE INDEX ix_abstraction_layers_layer_number ON agents.abstraction_layers USING btree (layer_number);
CREATE INDEX idx_agent_councils_council ON agents.agent_councils USING btree (council_id);
CREATE INDEX idx_agents_agent_name ON agents.agents USING btree (agent_name);
CREATE INDEX idx_agents_skill_id ON agents.agents USING btree (skill_id);
CREATE INDEX idx_eval_sprints_actual_duration ON agents.evaluations_sprints USING btree (actual_duration_minutes) WHERE (actual_duration_minutes IS NOT NULL);
CREATE INDEX idx_eval_sprints_agent_code ON agents.evaluations_sprints USING btree (agent_code) WHERE (agent_code IS NOT NULL);
CREATE INDEX idx_eval_sprints_brier ON agents.evaluations_sprints USING btree (brier_score) WHERE (brier_score IS NOT NULL);
CREATE UNIQUE INDEX idx_eval_sprints_end_req ON agents.evaluations_sprints USING btree (end_client_request_id) WHERE (end_client_request_id IS NOT NULL);
CREATE INDEX idx_eval_sprints_events_gin ON agents.evaluations_sprints USING gin (lifetime_events);
CREATE INDEX idx_eval_sprints_outcomes_gin ON agents.evaluations_sprints USING gin (outcomes_json) WHERE (outcomes_json IS NOT NULL);
CREATE INDEX idx_eval_sprints_phase ON agents.evaluations_sprints USING btree (phase);
CREATE INDEX idx_eval_sprints_sprint_int ON agents.evaluations_sprints USING btree (sprint_id_int) WHERE (sprint_id_int IS NOT NULL);
CREATE INDEX idx_eval_sprints_start_eval ON agents.evaluations_sprints USING btree (start_evaluation_id) WHERE (start_evaluation_id IS NOT NULL);
CREATE UNIQUE INDEX idx_eval_sprints_start_req ON agents.evaluations_sprints USING btree (start_client_request_id) WHERE ((start_client_request_id IS NOT NULL) AND ((phase)::text = 'start'::text));
CREATE INDEX idx_eval_sprints_start_req_end ON agents.evaluations_sprints USING btree (start_client_request_id) WHERE ((start_client_request_id IS NOT NULL) AND ((phase)::text = 'end'::text));
CREATE INDEX idx_eval_sprints_targets_gin ON agents.evaluations_sprints USING gin (targets_json) WHERE (targets_json IS NOT NULL);
CREATE INDEX idx_eval_sprints_task_code ON agents.evaluations_sprints USING btree (task_code) WHERE (task_code IS NOT NULL);
CREATE INDEX idx_evaluations_agent_code ON agents.evaluations_sprints USING btree (agent_code);
CREATE INDEX idx_evaluations_pattern_sig ON agents.evaluations_sprints USING btree (pattern_signature) WHERE (codification_candidate = true);
CREATE INDEX idx_evaluations_sprint_id ON agents.evaluations_sprints USING btree (sprint_id);
CREATE INDEX idx_evaluations_sprints_agent ON agents.evaluations_sprints USING btree (agent_id);
CREATE INDEX idx_evaluations_sprints_created_at ON agents.evaluations_sprints USING btree (created_at);
CREATE INDEX idx_evaluations_sprints_created_by ON agents.evaluations_sprints USING btree (created_by);
CREATE INDEX idx_evaluations_sprints_sprint ON agents.evaluations_sprints USING btree (sprint_id) WHERE (sprint_id IS NOT NULL);
CREATE INDEX idx_evaluations_tier ON agents.evaluations_sprints USING btree (execution_tier) WHERE (execution_tier IS NOT NULL);
CREATE INDEX idx_evaluations_tokens ON agents.evaluations_sprints USING btree (tokens_consumed) WHERE (tokens_consumed > 0);
CREATE INDEX ix_hook_assignments_agent_name ON agents.hook_assignments USING btree (agent_name);
CREATE INDEX ix_hook_assignments_agent_session_active ON agents.hook_assignments USING btree (agent_name, session_id, is_active) WHERE (is_active = true);
CREATE INDEX ix_hook_assignments_expires_at ON agents.hook_assignments USING btree (expires_at) WHERE (expires_at IS NOT NULL);
CREATE INDEX ix_hook_assignments_hook_id ON agents.hook_assignments USING btree (hook_id);
CREATE INDEX ix_hook_assignments_is_active ON agents.hook_assignments USING btree (is_active);
CREATE INDEX ix_hook_assignments_session_id ON agents.hook_assignments USING btree (session_id);
CREATE INDEX ix_hook_definitions_execution_order ON agents.hook_definitions USING btree (execution_order);
CREATE INDEX ix_hook_definitions_hook_type ON agents.hook_definitions USING btree (hook_type);
CREATE INDEX ix_hook_definitions_is_active ON agents.hook_definitions USING btree (is_active);
CREATE INDEX ix_hook_definitions_name ON agents.hook_definitions USING btree (name);
CREATE INDEX ix_ontology_relations_source ON agents.ontology_relations USING btree (source_layer_id);
CREATE INDEX ix_ontology_relations_target ON agents.ontology_relations USING btree (target_layer_id);
CREATE INDEX ix_ontology_relations_type ON agents.ontology_relations USING btree (relation_type);
CREATE INDEX idx_skill_invocations_agent_code ON agents.skill_invocations USING btree (agent_code);
CREATE INDEX idx_skill_invocations_invoked_at ON agents.skill_invocations USING btree (invoked_at);
CREATE INDEX idx_skill_invocations_skill_id ON agents.skill_invocations USING btree (skill_id);
CREATE INDEX idx_skill_invocations_sprint_id ON agents.skill_invocations USING btree (sprint_id);
CREATE INDEX ix_skill_definitions_v2_folder_hash ON agents.skills USING btree (folder_hash);
CREATE INDEX ix_skill_definitions_v2_is_active ON agents.skills USING btree (is_active);
CREATE INDEX ix_skill_definitions_v2_is_user_invocable ON agents.skills USING btree (is_user_invocable);
CREATE INDEX ix_skill_definitions_v2_slug ON agents.skills USING btree (slug);
CREATE INDEX ix_skill_definitions_v2_trigger_phrases ON agents.skills USING gin (trigger_phrases);
CREATE INDEX ix_skills_parent_skill ON agents.skills USING btree (parent_skill);
CREATE INDEX ix_skills_specialties_gin ON agents.skills USING gin (specialties jsonb_path_ops) WHERE (specialties IS NOT NULL);
CREATE INDEX ix_sprint_events_event_type ON agents.sprint_events USING btree (event_type);
CREATE INDEX ix_sprint_events_sprint_id ON agents.sprint_events USING btree (sprint_id);
CREATE INDEX ix_subagent_invocations_agent_name ON agents.subagent_invocations USING btree (agent_name);
CREATE INDEX ix_subagent_invocations_depth ON agents.subagent_invocations USING btree (depth);
CREATE INDEX ix_subagent_invocations_parent ON agents.subagent_invocations USING btree (parent_invocation_id);
CREATE INDEX ix_subagent_invocations_spawned_at ON agents.subagent_invocations USING btree (spawned_at);
CREATE INDEX ix_subagent_invocations_status ON agents.subagent_invocations USING btree (status);
CREATE INDEX ix_engines_code ON engines.engines USING btree (code);
CREATE INDEX ix_engines_parent ON engines.engines USING btree (parent_engine_id);
CREATE INDEX ix_events_event_spine_created_at ON events.event_spine USING btree (created_at);
CREATE INDEX ix_events_event_spine_verification_status ON events.event_spine USING btree (verification_status);
CREATE INDEX idx_agent_runs_started ON orch.agent_runs USING btree (started_at DESC);
CREATE INDEX idx_agent_runs_status ON orch.agent_runs USING btree (status) WHERE ((status)::text = 'running'::text);
CREATE INDEX idx_runs_agent ON orch.agent_runs USING btree (agent_id);
CREATE INDEX idx_runs_fanout ON orch.agent_runs USING btree (fanout_group_id);
CREATE INDEX idx_runs_stage ON orch.agent_runs USING btree (fanout_group_id, stage);
CREATE INDEX idx_runs_status ON orch.agent_runs USING btree (status);
CREATE INDEX idx_runs_time ON orch.agent_runs USING btree (created_at);
CREATE INDEX idx_escalations_fanout ON orch.escalations USING btree (fanout_group_id);
CREATE INDEX idx_escalations_status ON orch.escalations USING btree (status) WHERE ((status)::text = ANY (ARRAY[('open'::character varying)::text, ('acknowledged'::character varying)::text, ('investigating'::character varying)::text]));
CREATE INDEX idx_escalations_urgency ON orch.escalations USING btree (urgency, status);
CREATE INDEX idx_fanout_pipeline ON orch.fanout_groups USING btree (pipeline_id);
CREATE INDEX idx_fanout_status ON orch.fanout_groups USING btree (status);
CREATE INDEX idx_fanout_time ON orch.fanout_groups USING btree (created_at);
CREATE INDEX idx_media_audit_integrity ON orch.media_audit_payloads USING btree (overall_integrity);
CREATE INDEX idx_media_audit_run ON orch.media_audit_payloads USING btree (run_id);
CREATE INDEX idx_self_eval_confidence ON orch.self_eval_payloads USING btree (confidence_in_output);
CREATE INDEX idx_self_eval_run ON orch.self_eval_payloads USING btree (run_id);
CREATE INDEX ix_alerts_raised_at ON sentinel.alerts USING btree (raised_at);
CREATE INDEX ix_alerts_unresolved ON sentinel.alerts USING btree (resolved_at) WHERE (resolved_at IS NULL);
CREATE INDEX ix_blobs_agent_name ON sentinel.blobs USING btree (agent_name);
CREATE INDEX ix_blobs_blob_1_id ON sentinel.blobs USING btree (blob_1_id);
CREATE INDEX ix_blobs_sprint_id ON sentinel.blobs USING btree (sprint_id);
CREATE UNIQUE INDEX ix_crystallizer_memory_pattern_hash ON sentinel.crystallizer_memory USING btree (pattern_hash);
CREATE INDEX ix_enforcements_alert_id ON sentinel.enforcements USING btree (alert_id);
CREATE INDEX ix_execution_logs_action ON sentinel.execution_logs USING btree (action);
CREATE INDEX ix_execution_logs_agent ON sentinel.execution_logs USING btree (agent_name);
CREATE INDEX ix_execution_logs_logged_at ON sentinel.execution_logs USING btree (logged_at);
CREATE INDEX ix_observations_observed_at ON sentinel.observations USING btree (observed_at);
CREATE INDEX ix_observations_subject ON sentinel.observations USING btree (subject_type, subject_id);
CREATE INDEX idx_sprints_created_at ON sprints.sprints USING btree (created_at);
CREATE INDEX idx_sprints_status ON sprints.sprints USING btree (status);
CREATE INDEX ix_minds_agent_id ON symmetry.minds USING btree (agent_id);
CREATE INDEX ix_phase_transitions_transitioned_at ON symmetry.phase_transitions USING btree (transitioned_at);
CREATE INDEX ix_symmetry_breaks_detected_at ON symmetry.symmetry_breaks USING btree (detected_at);

-- Table data

-- agents.abstraction_layers: 14 rows
COPY "agents"."abstraction_layers" FROM stdin;
