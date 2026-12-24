-- PostgreSQL database dump: orchestration
-- Date: 2026-03-13T19:09:24.010056
-- Host: 34.28.15.236:5432

-- Extensions
CREATE EXTENSION IF NOT EXISTS "google_vacuum_mgmt";

CREATE SCHEMA IF NOT EXISTS "engines";
CREATE SCHEMA IF NOT EXISTS "google_vacuum_mgmt";
CREATE SCHEMA IF NOT EXISTS "orch";
CREATE SCHEMA IF NOT EXISTS "pipelines";
CREATE SCHEMA IF NOT EXISTS "workflows";

-- Custom enum types
CREATE TYPE "workflows"."cmd_status" AS ENUM ('pending', 'dispatched', 'executing', 'completed', 'failed', 'timeout', 'skipped');
CREATE TYPE "workflows"."eval_phase" AS ENUM ('activation', 'deactivation');
CREATE TYPE "workflows"."wf_state" AS ENUM ('pending', 'initializing', 'orchestrator_activating', 'manager_activating', 'uow_creating', 'work_distributing', 'work_executing', 'evals_collecting', 'finalizing', 'completed', 'failed', 'cancelled');

-- Sequences
CREATE SEQUENCE IF NOT EXISTS "engines"."engines_engine_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
SELECT setval('engines.engines_engine_id_seq', 10, true);
CREATE SEQUENCE IF NOT EXISTS "engines"."sub_engines_sub_engine_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
SELECT setval('engines.sub_engines_sub_engine_id_seq', 14, true);
CREATE SEQUENCE IF NOT EXISTS "orch"."execution_steps_step_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "pipelines"."pipeline_phases_phase_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "pipelines"."pipelines_pipeline_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;

-- Tables

CREATE TABLE IF NOT EXISTS "engines"."engines" (
    "engine_id" integer DEFAULT nextval('engines.engines_engine_id_seq'::regclass) NOT NULL,
    "code" character varying(100) NOT NULL,
    "name" character varying(200) NOT NULL,
    "description" text,
    "engine_type" character varying(50) DEFAULT 'system'::character varying,
    "council_abbrev" character varying(10),
    "dependencies" "text"[],
    "created_at" timestamp without time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "engines"."sub_engines" (
    "sub_engine_id" integer DEFAULT nextval('engines.sub_engines_sub_engine_id_seq'::regclass) NOT NULL,
    "parent_engine_id" integer,
    "code" character varying(100) NOT NULL,
    "name" character varying(200) NOT NULL,
    "description" text,
    "created_at" timestamp without time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "orch"."execution_steps" (
    "step_id" integer DEFAULT nextval('orch.execution_steps_step_id_seq'::regclass) NOT NULL,
    "execution_id" uuid,
    "phase_id" integer,
    "engine_code" character varying(100),
    "status" character varying(50) DEFAULT 'pending'::character varying,
    "started_at" timestamp without time zone,
    "completed_at" timestamp without time zone,
    "input_data" jsonb,
    "output_data" jsonb,
    "confidence_score" double precision,
    "error_message" text
);

CREATE TABLE IF NOT EXISTS "orch"."executions" (
    "execution_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "pipeline_id" integer,
    "status" character varying(50) DEFAULT 'pending'::character varying,
    "started_at" timestamp without time zone,
    "completed_at" timestamp without time zone,
    "input_data" jsonb,
    "output_data" jsonb,
    "error_message" text
);

CREATE TABLE IF NOT EXISTS "pipelines"."pipeline_phases" (
    "phase_id" integer DEFAULT nextval('pipelines.pipeline_phases_phase_id_seq'::regclass) NOT NULL,
    "pipeline_id" integer,
    "phase_order" integer NOT NULL,
    "name" character varying(100) NOT NULL,
    "engine_codes" "text"[],
    "input_schema" jsonb,
    "output_schema" jsonb
);

CREATE TABLE IF NOT EXISTS "pipelines"."pipelines" (
    "pipeline_id" integer DEFAULT nextval('pipelines.pipelines_pipeline_id_seq'::regclass) NOT NULL,
    "code" character varying(100) NOT NULL,
    "name" character varying(200) NOT NULL,
    "description" text,
    "version" character varying(20) DEFAULT '1.0'::character varying,
    "owner_council" character varying(10),
    "created_at" timestamp without time zone DEFAULT now()
);

CREATE TABLE IF NOT EXISTS "public"."alembic_version" (
    "version_num" character varying(32) NOT NULL
);

CREATE TABLE IF NOT EXISTS "workflows"."alembic_version_orchestration" (
    "version_num" character varying(32) NOT NULL
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_commands" (
    "command_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "instance_id" uuid NOT NULL,
    "command_type" character varying(100) NOT NULL,
    "target_agent_id" uuid,
    "target_agent_role" character varying(100),
    "idempotency_key" character varying(255) NOT NULL,
    "payload" jsonb NOT NULL,
    "status" "cmd_status" DEFAULT 'pending'::workflows.cmd_status NOT NULL,
    "max_attempts" integer DEFAULT 3 NOT NULL,
    "attempt_count" integer DEFAULT 0 NOT NULL,
    "timeout_ms" integer DEFAULT 30000 NOT NULL,
    "next_retry_at" timestamp with time zone,
    "scheduled_at" timestamp with time zone DEFAULT now() NOT NULL,
    "dispatched_at" timestamp with time zone,
    "completed_at" timestamp with time zone,
    "result" jsonb,
    "error_message" text,
    "error_code" character varying(50)
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_errors" (
    "error_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "instance_id" uuid NOT NULL,
    "error_code" character varying(50) NOT NULL,
    "error_category" character varying(50) NOT NULL,
    "severity" character varying(20) DEFAULT 'error'::character varying NOT NULL,
    "agent_id" uuid,
    "command_id" uuid,
    "uow_id" uuid,
    "message" text NOT NULL,
    "details" jsonb,
    "is_resolved" boolean DEFAULT false NOT NULL,
    "resolved_at" timestamp with time zone,
    "resolution_notes" text,
    "occurred_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_eval_submissions" (
    "submission_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "instance_id" uuid NOT NULL,
    "uow_id" uuid,
    "agent_id" uuid NOT NULL,
    "eval_phase" "eval_phase" NOT NULL,
    "template_id" uuid,
    "eval_json" jsonb NOT NULL,
    "is_valid" boolean,
    "validation_errors" jsonb,
    "written_at" timestamp with time zone,
    "target_eval_id" uuid,
    "attempt_count" integer DEFAULT 1 NOT NULL,
    "submitted_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_events" (
    "event_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "instance_id" uuid NOT NULL,
    "event_type" character varying(100) NOT NULL,
    "event_version" integer DEFAULT 1 NOT NULL,
    "sequence_num" bigint NOT NULL,
    "payload" jsonb NOT NULL,
    "metadata" jsonb DEFAULT '{}'::jsonb NOT NULL,
    "causation_id" uuid,
    "correlation_id" uuid,
    "occurred_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_instances" (
    "instance_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "wf_typ_id" uuid NOT NULL,
    "sprint_number" character varying(10) NOT NULL,
    "sprint_id" uuid,
    "current_state" "wf_state" DEFAULT 'pending'::workflows.wf_state NOT NULL,
    "state_entered_at" timestamp with time zone DEFAULT now() NOT NULL,
    "previous_state" "wf_state",
    "orchestrator_agent_id" uuid,
    "manager_agent_id" uuid,
    "idempotency_key" character varying(255) NOT NULL,
    "correlation_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "started_at" timestamp with time zone,
    "completed_at" timestamp with time zone,
    "agents_spawned" integer DEFAULT 0 NOT NULL,
    "commands_issued" integer DEFAULT 0 NOT NULL,
    "evals_collected" integer DEFAULT 0 NOT NULL,
    "error_count" integer DEFAULT 0 NOT NULL,
    "last_error" jsonb
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_spawn_requests" (
    "spawn_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "instance_id" uuid NOT NULL,
    "command_id" uuid,
    "required_role" character varying(100),
    "required_skills" bigint DEFAULT 0 NOT NULL,
    "required_tools" bigint DEFAULT 0 NOT NULL,
    "required_capabilities" bigint DEFAULT 0 NOT NULL,
    "matched_agent_id" uuid,
    "match_score" numeric,
    "match_details" jsonb,
    "status" character varying(20) DEFAULT 'pending'::character varying NOT NULL,
    "spawned_at" timestamp with time zone,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_state_transitions" (
    "transition_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "wf_typ_id" uuid NOT NULL,
    "from_state" "wf_state" NOT NULL,
    "to_state" "wf_state" NOT NULL,
    "guard_name" character varying(100),
    "guard_sql" text,
    "action_command_type" character varying(100),
    "action_payload" jsonb,
    "description" text,
    "is_automatic" boolean DEFAULT false NOT NULL,
    "priority" integer DEFAULT 0 NOT NULL
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_steps" (
    "step_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "correlation_id" uuid NOT NULL,
    "run_label" character varying(255),
    "phase" character varying(50) NOT NULL,
    "agent" character varying(100) NOT NULL,
    "iteration" integer DEFAULT 1 NOT NULL,
    "summary" text,
    "output_payload" jsonb DEFAULT '{}'::jsonb,
    "model_used" character varying(100),
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_types" (
    "wf_typ_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "wf_name" character varying(100) NOT NULL,
    "wf_description" text,
    "is_active" boolean DEFAULT true NOT NULL,
    "eval_target_table" character varying(100),
    "wf_steps" jsonb DEFAULT '[]'::jsonb,
    "wf_created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "wf_updated_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "workflows"."workflow_unit_of_work" (
    "uow_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "instance_id" uuid NOT NULL,
    "objective_key" character varying(100) NOT NULL,
    "objective_description" text,
    "work_items" jsonb DEFAULT '[]'::jsonb NOT NULL,
    "work_items_count" integer DEFAULT 0 NOT NULL,
    "work_items_completed" integer DEFAULT 0 NOT NULL,
    "assigned_agent_id" uuid,
    "assigned_agent_role" character varying(100),
    "spawn_request_id" uuid,
    "status" character varying(20) DEFAULT 'pending'::character varying NOT NULL,
    "assigned_at" timestamp with time zone,
    "started_at" timestamp with time zone,
    "completed_at" timestamp with time zone,
    "activation_eval_id" uuid,
    "deactivation_eval_id" uuid,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

-- Primary keys and unique constraints
ALTER TABLE "engines"."engines" ADD CONSTRAINT "engines_code_key" UNIQUE (code);
ALTER TABLE "engines"."engines" ADD CONSTRAINT "engines_pkey" PRIMARY KEY (engine_id);
ALTER TABLE "engines"."sub_engines" ADD CONSTRAINT "sub_engines_code_key" UNIQUE (code);
ALTER TABLE "engines"."sub_engines" ADD CONSTRAINT "sub_engines_pkey" PRIMARY KEY (sub_engine_id);
ALTER TABLE "orch"."execution_steps" ADD CONSTRAINT "execution_steps_pkey" PRIMARY KEY (step_id);
ALTER TABLE "orch"."executions" ADD CONSTRAINT "executions_pkey" PRIMARY KEY (execution_id);
ALTER TABLE "pipelines"."pipeline_phases" ADD CONSTRAINT "pipeline_phases_pkey" PRIMARY KEY (phase_id);
ALTER TABLE "pipelines"."pipelines" ADD CONSTRAINT "pipelines_code_key" UNIQUE (code);
ALTER TABLE "pipelines"."pipelines" ADD CONSTRAINT "pipelines_pkey" PRIMARY KEY (pipeline_id);
ALTER TABLE "public"."alembic_version" ADD CONSTRAINT "alembic_version_pkc" PRIMARY KEY (version_num);
ALTER TABLE "workflows"."alembic_version_orchestration" ADD CONSTRAINT "alembic_version_orchestration_pkc" PRIMARY KEY (version_num);
ALTER TABLE "workflows"."workflow_commands" ADD CONSTRAINT "workflow_commands_idempotency_key_key" UNIQUE (idempotency_key);
ALTER TABLE "workflows"."workflow_commands" ADD CONSTRAINT "workflow_commands_pkey" PRIMARY KEY (command_id);
ALTER TABLE "workflows"."workflow_errors" ADD CONSTRAINT "workflow_errors_pkey" PRIMARY KEY (error_id);
ALTER TABLE "workflows"."workflow_eval_submissions" ADD CONSTRAINT "unique_eval_sub" UNIQUE (instance_id, agent_id, eval_phase);
ALTER TABLE "workflows"."workflow_eval_submissions" ADD CONSTRAINT "workflow_eval_submissions_pkey" PRIMARY KEY (submission_id);
ALTER TABLE "workflows"."workflow_events" ADD CONSTRAINT "unique_event_seq" UNIQUE (instance_id, sequence_num);
ALTER TABLE "workflows"."workflow_events" ADD CONSTRAINT "workflow_events_pkey" PRIMARY KEY (event_id);
ALTER TABLE "workflows"."workflow_instances" ADD CONSTRAINT "workflow_instances_idempotency_key_key" UNIQUE (idempotency_key);
ALTER TABLE "workflows"."workflow_instances" ADD CONSTRAINT "workflow_instances_pkey" PRIMARY KEY (instance_id);
ALTER TABLE "workflows"."workflow_spawn_requests" ADD CONSTRAINT "workflow_spawn_requests_pkey" PRIMARY KEY (spawn_id);
ALTER TABLE "workflows"."workflow_state_transitions" ADD CONSTRAINT "unique_trans" UNIQUE (wf_typ_id, from_state, to_state);
ALTER TABLE "workflows"."workflow_state_transitions" ADD CONSTRAINT "workflow_state_transitions_pkey" PRIMARY KEY (transition_id);
ALTER TABLE "workflows"."workflow_steps" ADD CONSTRAINT "workflow_steps_pkey" PRIMARY KEY (step_id);
ALTER TABLE "workflows"."workflow_types" ADD CONSTRAINT "workflow_types_pkey" PRIMARY KEY (wf_typ_id);
ALTER TABLE "workflows"."workflow_types" ADD CONSTRAINT "workflow_types_wf_name_key" UNIQUE (wf_name);
ALTER TABLE "workflows"."workflow_unit_of_work" ADD CONSTRAINT "unique_uow" UNIQUE (instance_id, objective_key);
ALTER TABLE "workflows"."workflow_unit_of_work" ADD CONSTRAINT "workflow_unit_of_work_pkey" PRIMARY KEY (uow_id);

-- Foreign keys
ALTER TABLE "engines"."sub_engines" ADD CONSTRAINT "sub_engines_parent_engine_id_fkey" FOREIGN KEY ("parent_engine_id") REFERENCES "engines"."engines" ("engine_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "orch"."execution_steps" ADD CONSTRAINT "execution_steps_execution_id_fkey" FOREIGN KEY ("execution_id") REFERENCES "orch"."executions" ("execution_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "pipelines"."pipeline_phases" ADD CONSTRAINT "pipeline_phases_pipeline_id_fkey" FOREIGN KEY ("pipeline_id") REFERENCES "pipelines"."pipelines" ("pipeline_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_commands" ADD CONSTRAINT "workflow_commands_instance_id_fkey" FOREIGN KEY ("instance_id") REFERENCES "workflows"."workflow_instances" ("instance_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_errors" ADD CONSTRAINT "workflow_errors_command_id_fkey" FOREIGN KEY ("command_id") REFERENCES "workflows"."workflow_commands" ("command_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_errors" ADD CONSTRAINT "workflow_errors_instance_id_fkey" FOREIGN KEY ("instance_id") REFERENCES "workflows"."workflow_instances" ("instance_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_errors" ADD CONSTRAINT "workflow_errors_uow_id_fkey" FOREIGN KEY ("uow_id") REFERENCES "workflows"."workflow_unit_of_work" ("uow_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_eval_submissions" ADD CONSTRAINT "workflow_eval_submissions_instance_id_fkey" FOREIGN KEY ("instance_id") REFERENCES "workflows"."workflow_instances" ("instance_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_eval_submissions" ADD CONSTRAINT "workflow_eval_submissions_uow_id_fkey" FOREIGN KEY ("uow_id") REFERENCES "workflows"."workflow_unit_of_work" ("uow_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_events" ADD CONSTRAINT "workflow_events_instance_id_fkey" FOREIGN KEY ("instance_id") REFERENCES "workflows"."workflow_instances" ("instance_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_instances" ADD CONSTRAINT "workflow_instances_wf_typ_id_fkey" FOREIGN KEY ("wf_typ_id") REFERENCES "workflows"."workflow_types" ("wf_typ_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_spawn_requests" ADD CONSTRAINT "workflow_spawn_requests_command_id_fkey" FOREIGN KEY ("command_id") REFERENCES "workflows"."workflow_commands" ("command_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_spawn_requests" ADD CONSTRAINT "workflow_spawn_requests_instance_id_fkey" FOREIGN KEY ("instance_id") REFERENCES "workflows"."workflow_instances" ("instance_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_state_transitions" ADD CONSTRAINT "workflow_state_transitions_wf_typ_id_fkey" FOREIGN KEY ("wf_typ_id") REFERENCES "workflows"."workflow_types" ("wf_typ_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_unit_of_work" ADD CONSTRAINT "workflow_unit_of_work_instance_id_fkey" FOREIGN KEY ("instance_id") REFERENCES "workflows"."workflow_instances" ("instance_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "workflows"."workflow_unit_of_work" ADD CONSTRAINT "workflow_unit_of_work_spawn_request_id_fkey" FOREIGN KEY ("spawn_request_id") REFERENCES "workflows"."workflow_spawn_requests" ("spawn_id") ON UPDATE NO ACTION ON DELETE NO ACTION;

-- Indexes
CREATE INDEX idx_wf_cmd_inst ON workflows.workflow_commands USING btree (instance_id);
CREATE INDEX idx_wf_cmd_pending ON workflows.workflow_commands USING btree (status, scheduled_at) WHERE (status = ANY (ARRAY['pending'::workflows.cmd_status, 'dispatched'::workflows.cmd_status]));
CREATE INDEX idx_wf_err_inst ON workflows.workflow_errors USING btree (instance_id);
CREATE INDEX idx_wf_err_unresolved ON workflows.workflow_errors USING btree (instance_id) WHERE (NOT is_resolved);
CREATE INDEX idx_eval_sub_inst ON workflows.workflow_eval_submissions USING btree (instance_id);
CREATE INDEX idx_eval_sub_pending ON workflows.workflow_eval_submissions USING btree (instance_id) WHERE (written_at IS NULL);
CREATE INDEX idx_wf_events_corr ON workflows.workflow_events USING btree (correlation_id);
CREATE INDEX idx_wf_events_inst ON workflows.workflow_events USING btree (instance_id, sequence_num);
CREATE INDEX idx_wf_events_type ON workflows.workflow_events USING btree (event_type);
CREATE INDEX idx_wf_inst_active ON workflows.workflow_instances USING btree (current_state) WHERE (current_state <> ALL (ARRAY['completed'::workflows.wf_state, 'failed'::workflows.wf_state, 'cancelled'::workflows.wf_state]));
CREATE INDEX idx_wf_inst_sprint ON workflows.workflow_instances USING btree (sprint_number);
CREATE INDEX idx_wf_inst_state ON workflows.workflow_instances USING btree (current_state);
CREATE INDEX idx_spawn_inst ON workflows.workflow_spawn_requests USING btree (instance_id);
CREATE INDEX idx_spawn_pending ON workflows.workflow_spawn_requests USING btree (status) WHERE ((status)::text = 'pending'::text);
CREATE INDEX idx_workflow_steps_correlation ON workflows.workflow_steps USING btree (correlation_id);
CREATE INDEX idx_workflow_steps_created ON workflows.workflow_steps USING btree (created_at);
CREATE INDEX idx_workflow_types_name ON workflows.workflow_types USING btree (wf_name);
CREATE INDEX idx_uow_agent ON workflows.workflow_unit_of_work USING btree (assigned_agent_id);
CREATE INDEX idx_uow_inst ON workflows.workflow_unit_of_work USING btree (instance_id);
CREATE INDEX idx_uow_status ON workflows.workflow_unit_of_work USING btree (status);

-- Table data

-- engines.engines: 10 rows
COPY "engines"."engines" FROM stdin;
