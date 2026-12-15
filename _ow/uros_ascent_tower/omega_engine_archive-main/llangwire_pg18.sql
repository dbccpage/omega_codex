-- ============================================================================
-- LLangWire Database Schema for PostgreSQL 18
-- Converted from T-SQL DDL
-- Generated: 2026-02-08
-- ============================================================================

-- ============================================================================
-- SECTION 1: SCHEMAS
-- ============================================================================

CREATE SCHEMA IF NOT EXISTS "documents";
CREATE SCHEMA IF NOT EXISTS "learning";
CREATE SCHEMA IF NOT EXISTS "linguistics";
CREATE SCHEMA IF NOT EXISTS "lookups";
CREATE SCHEMA IF NOT EXISTS "part_of_speech";
CREATE SCHEMA IF NOT EXISTS "research";

-- ============================================================================
-- SECTION 2: LOOKUP TABLES (no dependencies)
-- ============================================================================

-- Languages (referenced by many tables)
CREATE TABLE "lookups"."languages"(
    "language_id" UUID NOT NULL,
    "name" VARCHAR(100) NOT NULL,
    "display_name" VARCHAR(100) NOT NULL,
    "code" INT NOT NULL,
    "iso_code" VARCHAR(10) NOT NULL,
    "is_active" BOOLEAN NOT NULL DEFAULT TRUE,
    "created_at_utc" TIMESTAMPTZ NOT NULL DEFAULT (NOW() AT TIME ZONE 'UTC'),
    "updated_at_utc" TIMESTAMPTZ NULL,
    PRIMARY KEY ("language_id")
);

-- Genders
CREATE TABLE "lookups"."genders"(
    "gender_id" UUID NOT NULL,
    "gender_code" CHAR(1) NOT NULL,
    "gender_name" VARCHAR(20) NOT NULL,
    "language_id" UUID NOT NULL,
    PRIMARY KEY ("gender_id")
);

-- Language Models
CREATE TABLE "lookups"."language_models"(
    "model_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,
    "modelseries" VARCHAR(50) NOT NULL,
    "apimodelname" VARCHAR(50) NOT NULL,
    "description" VARCHAR(255) NOT NULL,
    PRIMARY KEY ("model_id")
);

-- Part of Speech
CREATE TABLE "lookups"."part_of_speech"(
    "part_of_speech_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,
    "name" VARCHAR(50) NOT NULL,
    "abbreviation" VARCHAR(10) NOT NULL,
    "description" VARCHAR(255) NULL,
    "is_content_word" BOOLEAN NOT NULL DEFAULT TRUE,
    "is_function_word" BOOLEAN NOT NULL DEFAULT FALSE,
    PRIMARY KEY ("part_of_speech_id")
);

-- Tenses
CREATE TABLE "lookups"."tenses"(
    "tense_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,
    "tense_name" VARCHAR(50) NOT NULL,
    PRIMARY KEY ("tense_id")
);

-- Translation Styles
CREATE TABLE "lookups"."translation_styles"(
    "style_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,
    "style_name" VARCHAR(50) NOT NULL,
    "description" VARCHAR(255) NOT NULL,
    "target_audience" VARCHAR(100) NULL,
    "complexity_level" VARCHAR(20) NULL,
    "example_context" VARCHAR(500) NULL,
    PRIMARY KEY ("style_id")
);

-- UD Labels
CREATE TABLE "lookups"."ud_labels"(
    "ud_label_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,
    "code" VARCHAR(32) NOT NULL,
    "name" VARCHAR(64) NOT NULL,
    PRIMARY KEY ("ud_label_id")
);

-- ============================================================================
-- SECTION 3: DOCUMENT TABLES
-- ============================================================================

-- Documents
CREATE TABLE "documents"."documents"(
    "document_id" UUID NOT NULL,
    "created_date_utc" TIMESTAMPTZ NOT NULL DEFAULT (NOW() AT TIME ZONE 'UTC'),
    "parsed_date_utc" TIMESTAMPTZ NULL,
    "parsed_json_date_utc" TIMESTAMPTZ NULL,
    PRIMARY KEY ("document_id")
);

-- Texts
CREATE TABLE "documents"."texts"(
    "text_id" UUID NOT NULL,
    "content" TEXT NOT NULL,
    "content_hash" VARCHAR(64) NOT NULL,
    "word_count" INT NOT NULL,
    "character_count" INT NOT NULL,
    "created_at_utc" TIMESTAMPTZ NOT NULL,
    "language_id" UUID NOT NULL,
    PRIMARY KEY ("text_id")
);

-- Versions
CREATE TABLE "documents"."versions"(
    "version_id" UUID NOT NULL DEFAULT gen_random_uuid(),
    "document_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "language_id" UUID NOT NULL,
    "created_date_utc" TIMESTAMPTZ NOT NULL DEFAULT (NOW() AT TIME ZONE 'UTC'),
    "parent_version_id" UUID NULL,
    PRIMARY KEY ("version_id")
);

-- ============================================================================
-- SECTION 4: LINGUISTICS TABLES
-- ============================================================================

-- Lemmas
CREATE TABLE "linguistics"."lemmas"(
    "lemma_id" UUID NOT NULL DEFAULT gen_random_uuid(),
    "citation_form" VARCHAR(256) NOT NULL,
    "part_of_speech_id" INT NOT NULL,
    "language_id" UUID NOT NULL,
    "gender_code" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "animacy_code" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "is_reflexive_paradigm" BOOLEAN NOT NULL DEFAULT FALSE,
    "created_utc" TIMESTAMPTZ NOT NULL DEFAULT (NOW() AT TIME ZONE 'UTC'),
    "text_id" UUID NULL,
    CONSTRAINT "pk__lemmas" PRIMARY KEY ("lemma_id")
);

-- Inflections
CREATE TABLE "linguistics"."inflections"(
    "inflection_id" UUID NOT NULL DEFAULT gen_random_uuid(),
    "lemma_id" UUID NOT NULL,
    "surface" VARCHAR(256) NOT NULL,
    "phonetic_ipa" VARCHAR(128) NOT NULL DEFAULT '',
    "feature_case" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_number" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_gender" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_person" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_tense" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_aspect" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_mood" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_voice" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_degree" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_animacy" VARCHAR(16) NOT NULL DEFAULT 'NA',
    "feature_polarity" VARCHAR(16) NOT NULL DEFAULT 'Aff',
    "reflexive" BOOLEAN NOT NULL DEFAULT FALSE,
    "created_utc" TIMESTAMPTZ NOT NULL DEFAULT (NOW() AT TIME ZONE 'UTC'),
    "text_id" UUID NULL,
    CONSTRAINT "pk_inflections" PRIMARY KEY ("inflection_id")
);

-- Sentences
CREATE TABLE "linguistics"."sentences"(
    "sentence_id" UUID NOT NULL DEFAULT gen_random_uuid(),
    "document_version_id" UUID NOT NULL,
    "order_index" INT NOT NULL,
    "span_start" INT NOT NULL,
    "span_length" INT NOT NULL,
    "text_id" UUID NULL,
    PRIMARY KEY ("sentence_id")
);

-- Tokens
CREATE TABLE "linguistics"."tokens"(
    "token_id" UUID NOT NULL DEFAULT gen_random_uuid(),
    "sentence_id" UUID NOT NULL,
    "token_index" INT NOT NULL,
    "part_of_speech_id" INT NOT NULL,
    "surface" VARCHAR(256) NOT NULL,
    "normalized" VARCHAR(256) NOT NULL,
    "translation" VARCHAR(256) NULL,
    "is_punctuation" BOOLEAN NOT NULL,
    "is_whitespace" BOOLEAN NOT NULL,
    "span_start" INT NOT NULL,
    "span_length" INT NOT NULL,
    "text_id" UUID NULL,
    PRIMARY KEY ("token_id")
);

-- Compound Words
CREATE TABLE "linguistics"."compound_words"(
    "compound_id" UUID NOT NULL,
    "token_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "compound_type" VARCHAR(20) NOT NULL,
    "head_morpheme" VARCHAR(100) NULL,
    "modifier_morphemes" TEXT NULL,
    "semantic_relationship" VARCHAR(50) NULL,
    "compositionality_score" DECIMAL(3, 2) NULL,
    "productivity_score" DECIMAL(3, 2) NULL,
    "formation_pattern" VARCHAR(100) NULL,
    PRIMARY KEY ("compound_id")
);

-- Coreference Chains
CREATE TABLE "linguistics"."coreference_chains"(
    "chain_id" UUID NOT NULL,
    "document_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "entity_type" VARCHAR(50) NULL,
    "canonical_form" VARCHAR(200) NULL,
    "salience_score" DECIMAL(3, 2) NULL,
    "first_mention_position" INT NULL,
    "last_mention_position" INT NULL,
    PRIMARY KEY ("chain_id")
);

-- Coreference Mentions
CREATE TABLE "linguistics"."coreference_mentions"(
    "mention_id" UUID NOT NULL,
    "chain_id" UUID NOT NULL,
    "token_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "mention_text" VARCHAR(200) NOT NULL,
    "mention_type" VARCHAR(30) NOT NULL,
    "position_start" INT NOT NULL,
    "position_end" INT NOT NULL,
    "is_canonical" BOOLEAN NULL DEFAULT FALSE,
    "accessibility_level" VARCHAR(20) NULL,
    PRIMARY KEY ("mention_id")
);

-- Document Analysis
CREATE TABLE "linguistics"."document_analysis"(
    "analysis_id" UUID NOT NULL DEFAULT gen_random_uuid(),
    "document_id" UUID NOT NULL,
    "primary_language" VARCHAR(50) NULL,
    "difficulty_level" VARCHAR(20) NULL,
    "text_type" VARCHAR(50) NULL,
    "register" VARCHAR(50) NULL,
    "topics" TEXT NULL,
    "sentiment_overall" DECIMAL(3, 2) NULL,
    "complexity_score" DECIMAL(3, 2) NULL,
    "readability_score" DECIMAL(3, 2) NULL,
    "analysis_metadata" TEXT NULL,
    "created_at_utc" TIMESTAMPTZ NOT NULL DEFAULT (NOW() AT TIME ZONE 'UTC'),
    "text_id" UUID NULL,
    CONSTRAINT "pk_document_analysis" PRIMARY KEY ("analysis_id")
);

-- Morphemes
CREATE TABLE "linguistics"."morphemes"(
    "morpheme_id" UUID NOT NULL,
    "token_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "morpheme_text" VARCHAR(100) NOT NULL,
    "morpheme_type" VARCHAR(20) NOT NULL,
    "morphology_type" VARCHAR(20) NOT NULL,
    "position_start" INT NOT NULL,
    "position_end" INT NOT NULL,
    "semantic_contribution" VARCHAR(500) NULL,
    "productivity_score" DECIMAL(3, 2) NULL,
    "allomorph_variants" TEXT NULL,
    "created_at_utc" TIMESTAMPTZ NOT NULL DEFAULT (NOW() AT TIME ZONE 'UTC'),
    PRIMARY KEY ("morpheme_id")
);

-- Named Entity Relations
CREATE TABLE "linguistics"."named_entity_relations"(
    "relation_id" UUID NOT NULL,
    "entity1_id" UUID NOT NULL,
    "entity2_id" UUID NOT NULL,
    "relation_type" VARCHAR(50) NOT NULL,
    "confidence_score" DECIMAL(3, 2) NULL,
    "temporal_scope" VARCHAR(100) NULL,
    "source_span" VARCHAR(200) NULL,
    PRIMARY KEY ("relation_id")
);

-- Parse Tree Nodes
CREATE TABLE "linguistics"."parse_tree_nodes"(
    "node_id" UUID NOT NULL,
    "sentence_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "parent_node_id" UUID NULL,
    "node_label" VARCHAR(50) NOT NULL,
    "node_type" VARCHAR(20) NOT NULL,
    "span_start" INT NOT NULL,
    "span_end" INT NOT NULL,
    "head_token_id" UUID NULL,
    "syntactic_features" TEXT NULL,
    "confidence_score" DECIMAL(3, 2) NULL,
    PRIMARY KEY ("node_id")
);

-- Semantic Roles
CREATE TABLE "linguistics"."semantic_roles"(
    "semantic_role_id" UUID NOT NULL,
    "token_id" UUID NOT NULL,
    "predicate_token_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "role_type" VARCHAR(50) NOT NULL,
    "animacy" VARCHAR(20) NULL,
    "volitionality" VARCHAR(20) NULL,
    "thematic_hierarchy_rank" INT NULL,
    "case_realization" VARCHAR(20) NULL,
    "semantic_features" TEXT NULL,
    PRIMARY KEY ("semantic_role_id")
);

-- Semantic Similarity
CREATE TABLE "linguistics"."semantic_similarity"(
    "similarity_id" UUID NOT NULL,
    "token1_id" UUID NOT NULL,
    "token2_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "similarity_type" VARCHAR(30) NOT NULL,
    "similarity_score" DECIMAL(3, 2) NOT NULL,
    "calculation_method" VARCHAR(50) NULL,
    "shared_features" TEXT NULL,
    PRIMARY KEY ("similarity_id")
);

-- Syntactic Roles
CREATE TABLE "linguistics"."syntactic_roles"(
    "role_id" UUID NOT NULL,
    "token_id" UUID NOT NULL,
    "sentence_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "grammatical_role" VARCHAR(50) NOT NULL,
    "semantic_role" VARCHAR(50) NULL,
    "syntactic_position" INT NULL,
    "case_marking" VARCHAR(20) NULL,
    "agreement_features" TEXT NULL,
    "extraction_site" BOOLEAN NULL DEFAULT FALSE,
    "filler_gap_relation" UUID NULL,
    PRIMARY KEY ("role_id")
);

-- Transformations
CREATE TABLE "linguistics"."transformations"(
    "transformation_id" UUID NOT NULL,
    "sentence_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "transformation_type" VARCHAR(50) NOT NULL,
    "base_order" VARCHAR(100) NOT NULL,
    "derived_order" VARCHAR(100) NOT NULL,
    "trigger_elements" TEXT NULL,
    "semantic_effect" VARCHAR(500) NULL,
    "pragmatic_function" VARCHAR(200) NULL,
    PRIMARY KEY ("transformation_id")
);

-- Word Senses
CREATE TABLE "linguistics"."word_senses"(
    "sense_id" UUID NOT NULL,
    "token_id" UUID NOT NULL,
    "text_id" UUID NOT NULL,
    "sense_number" INT NOT NULL,
    "definition" VARCHAR(1000) NOT NULL,
    "example_usage" VARCHAR(500) NULL,
    "frequency_rank" INT NULL,
    "semantic_domain" VARCHAR(100) NULL,
    "hypernyms" TEXT NULL,
    "hyponyms" TEXT NULL,
    "synonyms" TEXT NULL,
    "antonyms" TEXT NULL,
    "collocational_preferences" TEXT NULL,
    "register_restrictions" VARCHAR(100) NULL,
    "confidence_score" DECIMAL(3, 2) NULL,
    PRIMARY KEY ("sense_id")
);

-- ============================================================================
-- SECTION 5: PART OF SPEECH TABLES
-- ============================================================================

-- Key Phrases
CREATE TABLE "part_of_speech"."key_phrases"(
    "key_phrase_id" UUID NOT NULL,
    "document_id" UUID NOT NULL,
    "original_phrase" VARCHAR(500) NOT NULL,
    "translation" VARCHAR(500) NOT NULL,
    "context_description" TEXT NULL,
    "usage_description" TEXT NULL,
    "position_start" INT NULL,
    "position_end" INT NULL,
    "phrase_type" VARCHAR(50) NULL,
    "syntactic_pattern" VARCHAR(100) NULL,
    "semantic_transparency" DECIMAL(3, 2) NULL,
    "frequency_score" DECIMAL(3, 2) NULL,
    "register_level" VARCHAR(50) NULL,
    "cultural_specificity" DECIMAL(3, 2) NULL,
    "created_at_utc" TIMESTAMPTZ NOT NULL DEFAULT (NOW() AT TIME ZONE 'UTC'),
    "updated_at_utc" TIMESTAMPTZ NULL,
    PRIMARY KEY ("key_phrase_id")
);

-- ============================================================================
-- SECTION 6: VIEW
-- ============================================================================

CREATE VIEW "part_of_speech"."vw_key_phrases_analysis" AS
SELECT
    kp."key_phrase_id",
    kp."document_id",
    kp."original_phrase",
    kp."translation",
    kp."phrase_type",
    kp."syntactic_pattern",
    kp."semantic_transparency",
    kp."frequency_score",
    kp."register_level",
    kp."cultural_specificity",
    kp."context_description",
    kp."usage_description",
    -- Computed analysis columns
    CASE
        WHEN kp."semantic_transparency" >= 0.7 THEN 'Transparent'
        WHEN kp."semantic_transparency" <= 0.3 THEN 'Opaque'
        ELSE 'Semi-transparent'
    END AS "transparency_category",
    CASE
        WHEN kp."frequency_score" >= 0.7 THEN 'High'
        WHEN kp."frequency_score" >= 0.4 THEN 'Medium'
        ELSE 'Low'
    END AS "frequency_category",
    CASE
        WHEN kp."cultural_specificity" >= 0.7 THEN 'Culture-specific'
        WHEN kp."cultural_specificity" <= 0.3 THEN 'Universal'
        ELSE 'Moderately culture-bound'
    END AS "cultural_category",
    -- Text span length
    CASE
        WHEN kp."position_start" IS NOT NULL AND kp."position_end" IS NOT NULL
        THEN kp."position_end" - kp."position_start"
        ELSE LENGTH(kp."original_phrase")
    END AS "phrase_length",
    kp."created_at_utc",
    kp."updated_at_utc"
FROM "part_of_speech"."key_phrases" kp;

-- ============================================================================
-- SECTION 7: INDEXES
-- ============================================================================

CREATE INDEX "ix_texts_text_id" ON "documents"."texts" ("text_id");

CREATE INDEX "ix_versions_document_id_parent_version_id" ON "documents"."versions" (
    "document_id",
    "parent_version_id",
    "version_id",
    "text_id"
);

CREATE INDEX "ix_compoundwords_text" ON "linguistics"."compound_words" ("text_id");
CREATE INDEX "ix_compoundwords_token" ON "linguistics"."compound_words" ("token_id");
CREATE INDEX "ix_compoundwords_type" ON "linguistics"."compound_words" ("compound_type");

CREATE INDEX "ix_coreferencechains_document" ON "linguistics"."coreference_chains" ("document_id");
CREATE INDEX "ix_coreferencechains_entitytype" ON "linguistics"."coreference_chains" ("entity_type");
CREATE INDEX "ix_coreferencechains_text" ON "linguistics"."coreference_chains" ("text_id");

CREATE INDEX "ix_coreferencementions_chain" ON "linguistics"."coreference_mentions" ("chain_id");
CREATE INDEX "ix_coreferencementions_text" ON "linguistics"."coreference_mentions" ("text_id");
CREATE INDEX "ix_coreferencementions_token" ON "linguistics"."coreference_mentions" ("token_id");
CREATE INDEX "ix_coreferencementions_type" ON "linguistics"."coreference_mentions" ("mention_type");

CREATE INDEX "ix_documentanalysis_textid" ON "linguistics"."document_analysis" ("text_id");

CREATE INDEX "ix_inflections_textid" ON "linguistics"."inflections" ("text_id");

CREATE INDEX "ix_morphemes_text" ON "linguistics"."morphemes" ("text_id");
CREATE INDEX "ix_morphemes_token" ON "linguistics"."morphemes" ("token_id");
CREATE INDEX "ix_morphemes_type" ON "linguistics"."morphemes" ("morpheme_type", "morphology_type");

CREATE INDEX "ix_entityrelations_entity1" ON "linguistics"."named_entity_relations" ("entity1_id");
CREATE INDEX "ix_entityrelations_entity2" ON "linguistics"."named_entity_relations" ("entity2_id");
CREATE INDEX "ix_entityrelations_type" ON "linguistics"."named_entity_relations" ("relation_type");

CREATE INDEX "ix_parsetreenodes_label" ON "linguistics"."parse_tree_nodes" ("node_label");
CREATE INDEX "ix_parsetreenodes_parent" ON "linguistics"."parse_tree_nodes" ("parent_node_id");
CREATE INDEX "ix_parsetreenodes_sentence" ON "linguistics"."parse_tree_nodes" ("sentence_id");
CREATE INDEX "ix_parsetreenodes_text" ON "linguistics"."parse_tree_nodes" ("text_id");

CREATE INDEX "ix_semanticroles_predicate" ON "linguistics"."semantic_roles" ("predicate_token_id");
CREATE INDEX "ix_semanticroles_roletype" ON "linguistics"."semantic_roles" ("role_type");
CREATE INDEX "ix_semanticroles_text" ON "linguistics"."semantic_roles" ("text_id");
CREATE INDEX "ix_semanticroles_token" ON "linguistics"."semantic_roles" ("token_id");

CREATE INDEX "ix_semanticsimilarity_text" ON "linguistics"."semantic_similarity" ("text_id");
CREATE INDEX "ix_semanticsimilarity_token1" ON "linguistics"."semantic_similarity" ("token1_id");
CREATE INDEX "ix_semanticsimilarity_token2" ON "linguistics"."semantic_similarity" ("token2_id");
CREATE INDEX "ix_semanticsimilarity_type" ON "linguistics"."semantic_similarity" ("similarity_type");

CREATE INDEX "ix_sentences_textid" ON "linguistics"."sentences" ("text_id");

CREATE INDEX "ix_syntacticroles_grammaticalrole" ON "linguistics"."syntactic_roles" ("grammatical_role");
CREATE INDEX "ix_syntacticroles_semanticrole" ON "linguistics"."syntactic_roles" ("semantic_role");
CREATE INDEX "ix_syntacticroles_sentence" ON "linguistics"."syntactic_roles" ("sentence_id");
CREATE INDEX "ix_syntacticroles_text" ON "linguistics"."syntactic_roles" ("text_id");
CREATE INDEX "ix_syntacticroles_token" ON "linguistics"."syntactic_roles" ("token_id");

CREATE INDEX "ix_tokens_textid" ON "linguistics"."tokens" ("text_id");

CREATE INDEX "ix_transformations_sentence" ON "linguistics"."transformations" ("sentence_id");
CREATE INDEX "ix_transformations_text" ON "linguistics"."transformations" ("text_id");
CREATE INDEX "ix_transformations_type" ON "linguistics"."transformations" ("transformation_type");

CREATE INDEX "ix_wordsenses_domain" ON "linguistics"."word_senses" ("semantic_domain");
CREATE INDEX "ix_wordsenses_text" ON "linguistics"."word_senses" ("text_id");
CREATE INDEX "ix_wordsenses_token" ON "linguistics"."word_senses" ("token_id");

CREATE INDEX "ix_keyphrases_cultural" ON "part_of_speech"."key_phrases" ("cultural_specificity");
CREATE INDEX "ix_keyphrases_document" ON "part_of_speech"."key_phrases" ("document_id");
CREATE INDEX "ix_keyphrases_frequency" ON "part_of_speech"."key_phrases" ("frequency_score" DESC);
CREATE INDEX "ix_keyphrases_position" ON "part_of_speech"."key_phrases" ("position_start", "position_end");
CREATE INDEX "ix_keyphrases_register" ON "part_of_speech"."key_phrases" ("register_level");
CREATE INDEX "ix_keyphrases_transparency" ON "part_of_speech"."key_phrases" ("semantic_transparency");
CREATE INDEX "ix_keyphrases_type" ON "part_of_speech"."key_phrases" ("phrase_type");

-- ============================================================================
-- SECTION 8: UNIQUE CONSTRAINTS
-- ============================================================================

ALTER TABLE "linguistics"."inflections" ADD CONSTRAINT "uq_inflections" UNIQUE ("lemma_id", "surface");
ALTER TABLE "linguistics"."lemmas" ADD UNIQUE ("language_id", "citation_form", "part_of_speech_id");
ALTER TABLE "linguistics"."sentences" ADD UNIQUE ("document_version_id", "order_index");
ALTER TABLE "linguistics"."tokens" ADD UNIQUE ("sentence_id", "token_index");
ALTER TABLE "lookups"."genders" ADD UNIQUE ("language_id", "gender_code");
ALTER TABLE "lookups"."language_models" ADD UNIQUE ("apimodelname");
ALTER TABLE "lookups"."languages" ADD UNIQUE ("iso_code");
ALTER TABLE "lookups"."languages" ADD UNIQUE ("name");
ALTER TABLE "lookups"."part_of_speech" ADD UNIQUE ("abbreviation");
ALTER TABLE "lookups"."part_of_speech" ADD UNIQUE ("name");
ALTER TABLE "lookups"."tenses" ADD UNIQUE ("tense_name");
ALTER TABLE "lookups"."translation_styles" ADD UNIQUE ("style_name");
ALTER TABLE "lookups"."ud_labels" ADD UNIQUE ("code");

-- ============================================================================
-- SECTION 9: FOREIGN KEY CONSTRAINTS
-- ============================================================================

-- documents schema FKs
ALTER TABLE "documents"."texts" ADD CONSTRAINT "fk_texts_languages"
    FOREIGN KEY ("language_id") REFERENCES "lookups"."languages" ("language_id");

ALTER TABLE "documents"."versions" ADD CONSTRAINT "fk_versions_document"
    FOREIGN KEY ("document_id") REFERENCES "documents"."documents" ("document_id");

ALTER TABLE "documents"."versions" ADD CONSTRAINT "fk_versions_language"
    FOREIGN KEY ("language_id") REFERENCES "lookups"."languages" ("language_id");

ALTER TABLE "documents"."versions" ADD CONSTRAINT "fk_versions_parentversion"
    FOREIGN KEY ("parent_version_id") REFERENCES "documents"."versions" ("version_id");

ALTER TABLE "documents"."versions" ADD CONSTRAINT "fk_versions_text"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id");

-- linguistics schema FKs
ALTER TABLE "linguistics"."compound_words" ADD CONSTRAINT "fk_compoundwords_texts"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."compound_words" ADD CONSTRAINT "fk_compoundwords_tokens"
    FOREIGN KEY ("token_id") REFERENCES "linguistics"."tokens" ("token_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."coreference_chains" ADD CONSTRAINT "fk_coreferencechains_documents"
    FOREIGN KEY ("document_id") REFERENCES "documents"."documents" ("document_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."coreference_chains" ADD CONSTRAINT "fk_coreferencechains_texts"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."coreference_mentions" ADD CONSTRAINT "fk_coreferencementions_chains"
    FOREIGN KEY ("chain_id") REFERENCES "linguistics"."coreference_chains" ("chain_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."coreference_mentions" ADD CONSTRAINT "fk_coreferencementions_tokens"
    FOREIGN KEY ("token_id") REFERENCES "linguistics"."tokens" ("token_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."document_analysis" ADD CONSTRAINT "fk_documentanalysis_documents"
    FOREIGN KEY ("document_id") REFERENCES "documents"."documents" ("document_id");

ALTER TABLE "linguistics"."document_analysis" ADD CONSTRAINT "fk_documentanalysis_text"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id");

ALTER TABLE "linguistics"."inflections" ADD CONSTRAINT "fk_inflections_lemmas"
    FOREIGN KEY ("lemma_id") REFERENCES "linguistics"."lemmas" ("lemma_id");

ALTER TABLE "linguistics"."inflections" ADD CONSTRAINT "fk_inflections_text"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id");

ALTER TABLE "linguistics"."lemmas" ADD CONSTRAINT "fk_lemmas_languages"
    FOREIGN KEY ("language_id") REFERENCES "lookups"."languages" ("language_id");

ALTER TABLE "linguistics"."lemmas" ADD CONSTRAINT "fk_lemmas_partofspeech"
    FOREIGN KEY ("part_of_speech_id") REFERENCES "lookups"."part_of_speech" ("part_of_speech_id");

ALTER TABLE "linguistics"."lemmas" ADD CONSTRAINT "fk_lemmas_text"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id");

ALTER TABLE "linguistics"."morphemes" ADD CONSTRAINT "fk_morphemes_texts"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."morphemes" ADD CONSTRAINT "fk_morphemes_tokens"
    FOREIGN KEY ("token_id") REFERENCES "linguistics"."tokens" ("token_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."parse_tree_nodes" ADD CONSTRAINT "fk_parsetreenodes_head"
    FOREIGN KEY ("head_token_id") REFERENCES "linguistics"."tokens" ("token_id");

ALTER TABLE "linguistics"."parse_tree_nodes" ADD CONSTRAINT "fk_parsetreenodes_parent"
    FOREIGN KEY ("parent_node_id") REFERENCES "linguistics"."parse_tree_nodes" ("node_id");

ALTER TABLE "linguistics"."parse_tree_nodes" ADD CONSTRAINT "fk_parsetreenodes_sentences"
    FOREIGN KEY ("sentence_id") REFERENCES "linguistics"."sentences" ("sentence_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."parse_tree_nodes" ADD CONSTRAINT "fk_parsetreenodes_texts"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."semantic_roles" ADD CONSTRAINT "fk_semanticroles_predicates"
    FOREIGN KEY ("predicate_token_id") REFERENCES "linguistics"."tokens" ("token_id");

ALTER TABLE "linguistics"."semantic_roles" ADD CONSTRAINT "fk_semanticroles_texts"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."semantic_roles" ADD CONSTRAINT "fk_semanticroles_tokens"
    FOREIGN KEY ("token_id") REFERENCES "linguistics"."tokens" ("token_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."semantic_similarity" ADD CONSTRAINT "fk_semanticsimilarity_texts"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."semantic_similarity" ADD CONSTRAINT "fk_semanticsimilarity_token1"
    FOREIGN KEY ("token1_id") REFERENCES "linguistics"."tokens" ("token_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."semantic_similarity" ADD CONSTRAINT "fk_semanticsimilarity_token2"
    FOREIGN KEY ("token2_id") REFERENCES "linguistics"."tokens" ("token_id");

ALTER TABLE "linguistics"."sentences" ADD CONSTRAINT "fk_sentences_text"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id");

ALTER TABLE "linguistics"."sentences" ADD CONSTRAINT "fk_sentences_versions"
    FOREIGN KEY ("document_version_id") REFERENCES "documents"."versions" ("version_id");

ALTER TABLE "linguistics"."syntactic_roles" ADD CONSTRAINT "fk_syntacticroles_fillergap"
    FOREIGN KEY ("filler_gap_relation") REFERENCES "linguistics"."syntactic_roles" ("role_id");

ALTER TABLE "linguistics"."syntactic_roles" ADD CONSTRAINT "fk_syntacticroles_sentences"
    FOREIGN KEY ("sentence_id") REFERENCES "linguistics"."sentences" ("sentence_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."syntactic_roles" ADD CONSTRAINT "fk_syntacticroles_texts"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."syntactic_roles" ADD CONSTRAINT "fk_syntacticroles_tokens"
    FOREIGN KEY ("token_id") REFERENCES "linguistics"."tokens" ("token_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."tokens" ADD CONSTRAINT "fk_tokens_partofspeech"
    FOREIGN KEY ("part_of_speech_id") REFERENCES "lookups"."part_of_speech" ("part_of_speech_id");

ALTER TABLE "linguistics"."tokens" ADD CONSTRAINT "fk_tokens_sentences"
    FOREIGN KEY ("sentence_id") REFERENCES "linguistics"."sentences" ("sentence_id");

ALTER TABLE "linguistics"."tokens" ADD CONSTRAINT "fk_tokens_text"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id");

ALTER TABLE "linguistics"."transformations" ADD CONSTRAINT "fk_transformations_sentences"
    FOREIGN KEY ("sentence_id") REFERENCES "linguistics"."sentences" ("sentence_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."transformations" ADD CONSTRAINT "fk_transformations_texts"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."word_senses" ADD CONSTRAINT "fk_wordsenses_texts"
    FOREIGN KEY ("text_id") REFERENCES "documents"."texts" ("text_id") ON DELETE CASCADE;

ALTER TABLE "linguistics"."word_senses" ADD CONSTRAINT "fk_wordsenses_tokens"
    FOREIGN KEY ("token_id") REFERENCES "linguistics"."tokens" ("token_id") ON DELETE CASCADE;

-- lookups schema FKs
ALTER TABLE "lookups"."genders" ADD CONSTRAINT "fk_genders_languages"
    FOREIGN KEY ("language_id") REFERENCES "lookups"."languages" ("language_id");

-- part_of_speech schema FKs
ALTER TABLE "part_of_speech"."key_phrases" ADD CONSTRAINT "fk_keyphrases_documents"
    FOREIGN KEY ("document_id") REFERENCES "documents"."documents" ("document_id") ON DELETE CASCADE;

-- ============================================================================
-- SECTION 10: CHECK CONSTRAINTS
-- ============================================================================

ALTER TABLE "part_of_speech"."key_phrases" ADD CONSTRAINT "ck_keyphrases_culturalspecificity"
    CHECK ("cultural_specificity" IS NULL OR ("cultural_specificity" >= 0.0 AND "cultural_specificity" <= 1.0));

ALTER TABLE "part_of_speech"."key_phrases" ADD CONSTRAINT "ck_keyphrases_frequencyscore"
    CHECK ("frequency_score" IS NULL OR ("frequency_score" >= 0.0 AND "frequency_score" <= 1.0));

ALTER TABLE "part_of_speech"."key_phrases" ADD CONSTRAINT "ck_keyphrases_phrasetype"
    CHECK ("phrase_type" IS NULL OR "phrase_type" IN ('phrasal_verb', 'multi_word_expression', 'fixed_expression', 'compound_term', 'collocation', 'idiom'));

ALTER TABLE "part_of_speech"."key_phrases" ADD CONSTRAINT "ck_keyphrases_registerlevel"
    CHECK ("register_level" IS NULL OR "register_level" IN ('medical', 'legal', 'bureaucratic', 'literary', 'neutral', 'technical', 'colloquial', 'academic', 'informal', 'formal'));

ALTER TABLE "part_of_speech"."key_phrases" ADD CONSTRAINT "ck_keyphrases_semantictransparency"
    CHECK ("semantic_transparency" IS NULL OR ("semantic_transparency" >= 0.0 AND "semantic_transparency" <= 1.0));

-- ============================================================================
-- SECTION 11: SEED DATA
-- ============================================================================

BEGIN;

-- Languages
INSERT INTO "lookups"."languages" ("language_id", "name", "display_name", "code", "iso_code", "is_active", "created_at_utc", "updated_at_utc")
VALUES
    ('9d754b77-3341-47a9-a6bc-790be099d043', 'Ukrainian', 'українська', 14, 'uk', TRUE, '2025-08-13T02:02:22.53'::TIMESTAMPTZ, NULL),
    ('d9bfffc4-ad70-4471-a5f3-a3d8c4a22648', 'French', 'Francais', 4, 'fr', TRUE, '2025-08-13T02:02:22.53'::TIMESTAMPTZ, NULL),
    ('a31069b3-9e4d-4fcd-b636-bcbd41965767', 'English', 'English', 1, 'en', TRUE, '2025-08-13T02:02:22.53'::TIMESTAMPTZ, NULL),
    ('92412bc1-c4b1-4c0c-ae35-ee6918833400', 'Russian', 'Русский', 2, 'ru', TRUE, '2025-08-13T02:02:22.53'::TIMESTAMPTZ, NULL);

-- Genders
INSERT INTO "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id")
VALUES
    ('338e7a37-210c-4363-a636-0981ddcef76e', 'C', 'Common', 'a31069b3-9e4d-4fcd-b636-bcbd41965767'),
    ('66cef811-a278-45ee-9de4-22ecf9bee979', 'G', 'Grammatical', 'a31069b3-9e4d-4fcd-b636-bcbd41965767'),
    ('eb302f1c-b5f0-4a12-8b39-455882d1e21c', 'M', 'Masculine', 'a31069b3-9e4d-4fcd-b636-bcbd41965767'),
    ('7df33337-1979-4e32-9dc1-5f311f6a86fc', 'T', 'Natural', 'a31069b3-9e4d-4fcd-b636-bcbd41965767'),
    ('556ee8f0-355d-407f-abad-84780044c122', 'F', 'Feminine', 'a31069b3-9e4d-4fcd-b636-bcbd41965767'),
    ('76af2890-fc81-42ed-b856-8fafb9b534e6', 'N', 'Neuter', 'a31069b3-9e4d-4fcd-b636-bcbd41965767'),
    ('8c4ce5d9-8c38-4bd4-8dbf-c4309c78fd99', 'I', 'Inanimate', 'a31069b3-9e4d-4fcd-b636-bcbd41965767'),
    ('de5f38af-eab1-4146-b905-d7a7ff273046', 'E', 'Epicene', 'a31069b3-9e4d-4fcd-b636-bcbd41965767'),
    ('3a860c20-2364-4219-8f6e-df2ddb46ce9a', 'A', 'Animate', 'a31069b3-9e4d-4fcd-b636-bcbd41965767');

-- Language Models (using OVERRIDING SYSTEM VALUE for IDENTITY column)
INSERT INTO "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description")
OVERRIDING SYSTEM VALUE
VALUES
    (1, 'GPT-4.1', 'gpt-4.1', 'General-purpose GPT-4 series model, good balance of speed and quality.'),
    (2, 'GPT-4.1', 'gpt-4.1-mini', 'Smaller GPT-4.1 variant, faster and cheaper than full version.'),
    (3, 'GPT-4.1', 'gpt-4.1-nano', 'Ultra-light GPT-4.1 variant for minimal compute and latency needs.'),
    (4, 'GPT-4.5', 'gpt-4.5', 'High-performance successor to GPT-4, strong reasoning and coding abilities.'),
    (5, 'GPT-4o mini', 'gpt-4o-mini', 'Multimodal GPT-4o variant, good at text+BYTEA tasks, older but still available.'),
    (6, 'GPT-5', 'gpt-5', 'Latest flagship GPT model, highest quality reasoning, multimodal, best for complex tasks.'),
    (7, 'GPT-5', 'gpt-5-mini', 'Smaller, faster, and cheaper variant of GPT-5 with reduced latency and cost.'),
    (8, 'GPT-5', 'gpt-5-nano', 'Lightweight GPT-5 variant optimized for very low latency and minimal cost.'),
    (9, 'o1 (Reasoning)', 'o1', 'Reasoning-optimized model, excels at multi-step logical and analytical tasks.'),
    (10, 'o1 (Reasoning)', 'o1-mini', 'Smaller reasoning-optimized variant for faster turnaround at lower cost.'),
    (11, 'o1 (Reasoning)', 'o1-pro', 'Enhanced reasoning model with greater depth and accuracy than base o1.'),
    (12, 'o3 (Reasoning)', 'o3', 'Next-gen reasoning model, improved over o1 for complex problem-solving.'),
    (13, 'o3 (Reasoning)', 'o3-mini', 'Lighter o3 variant for faster reasoning with slightly reduced complexity handling.');

-- Reset the sequence to the max id + 1
SELECT setval(pg_get_serial_sequence('"lookups"."language_models"', 'model_id'), 13);

-- Part of Speech (using OVERRIDING SYSTEM VALUE for IDENTITY column)
INSERT INTO "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word")
OVERRIDING SYSTEM VALUE
VALUES
    (1, 'Noun', 'NOUN', 'Person, place, thing, or concept', TRUE, FALSE),
    (2, 'Verb', 'VERB', 'Action or state of being', TRUE, FALSE),
    (3, 'Adjective', 'ADJ', 'Describes or modifies nouns', TRUE, FALSE),
    (4, 'Adverb', 'ADV', 'Modifies verbs, adjectives, or other adverbs', TRUE, FALSE),
    (5, 'Pronoun', 'PRON', 'Replaces or refers to nouns', FALSE, TRUE),
    (6, 'Determiner', 'DET', 'Specifies nouns (articles, demonstratives)', FALSE, TRUE),
    (8, 'Conjunction', 'CONJ', 'Connects words, phrases, or clauses', FALSE, TRUE),
    (9, 'Particle', 'PART', 'Function words with grammatical meaning', FALSE, TRUE),
    (10, 'Interjection', 'INTJ', 'Expressive words or phrases', TRUE, FALSE),
    (11, 'Auxiliary', 'AUX', 'Helping verbs', FALSE, TRUE),
    (12, 'Numeral', 'NUM', 'Numbers and quantifiers', TRUE, FALSE),
    (13, 'Punctuation', 'PUNCT', 'Punctuation marks', FALSE, TRUE),
    (14, 'Symbol', 'SYM', 'Mathematical symbols, currency', FALSE, TRUE),
    (15, 'ProperNoun', 'PROPN', 'Names of specific entities', TRUE, FALSE),
    (16, 'Unknown', 'X', 'Unclassified or unclear category', FALSE, FALSE),
    (17, 'Adposition', 'ADP', 'Prepositions and postpositions', FALSE, TRUE),
    (18, 'Subordinating Conjunction', 'SCONJ', 'Subordinating conjunctions', FALSE, TRUE),
    (19, 'Predicative', 'PRED', 'Russian predicative words', TRUE, FALSE),
    (20, 'Parenthetical', 'PARENTH', 'Parenthetical expressions', FALSE, TRUE),
    (21, 'Reflexive Pronoun', 'REFL', 'Russian reflexive', FALSE, TRUE),
    (22, 'Existential there', 'EX', 'The word "there" used to assert existence, not location (e.g., "There is a cat").', FALSE, TRUE),
    (23, 'Foreign Word', 'FW', 'A word from another language used in the text without being fully assimilated (e.g., "ad hoc", "deja vu").', TRUE, FALSE);

-- Reset the sequence to the max id + 1
SELECT setval(pg_get_serial_sequence('"lookups"."part_of_speech"', 'part_of_speech_id'), 23);

-- Translation Styles (using OVERRIDING SYSTEM VALUE for IDENTITY column)
INSERT INTO "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context")
OVERRIDING SYSTEM VALUE
VALUES
    (1, 'Natural', 'Flows like native Russian speech', 'General learners', 'Medium', 'Everyday conversation'),
    (2, 'Academic', 'Formal, scholarly tone with complex syntax', 'University students', 'High', 'Research papers, lectures'),
    (3, 'Literary', 'Artistic, expressive, preserving aesthetic qualities', 'Literature enthusiasts', 'High', 'Novels, poetry, creative writing'),
    (4, 'Technical', 'Precise terminology, clarity over elegance', 'Professionals', 'Medium', 'Manuals, specifications'),
    (5, 'Colloquial', 'Informal, conversational, using slang/idioms', 'Casual learners', 'Low', 'Friends, family conversations'),
    (6, 'Bureaucratic', 'Official government/administrative style', 'Civil servants', 'Medium', 'Forms, official documents'),
    (7, 'Journalistic', 'News media style, clear and informative', 'General public', 'Medium', 'News articles, reports'),
    (8, 'Diplomatic', 'Formal, careful, politically sensitive language', 'International relations', 'High', 'Treaties, formal communications'),
    (9, 'Legal', 'Precise legal terminology and formal structure', 'Legal professionals', 'High', 'Contracts, court documents'),
    (10, 'Poetic', 'Rhythmic, metaphorical, preserving meter/rhyme', 'Poetry lovers', 'High', 'Poems, songs, artistic expression');

-- Reset the sequence to the max id + 1
SELECT setval(pg_get_serial_sequence('"lookups"."translation_styles"', 'style_id'), 10);

-- UD Labels (using OVERRIDING SYSTEM VALUE for IDENTITY column)
INSERT INTO "lookups"."ud_labels" ("ud_label_id", "code", "name")
OVERRIDING SYSTEM VALUE
VALUES
    (143, 'ADJ', 'Adjective'),
    (144, 'ADV', 'Adverb'),
    (145, 'INTJ', 'Interjection'),
    (146, 'NOUN', 'Noun'),
    (147, 'PROPN', 'Proper Noun'),
    (148, 'VERB', 'Verb'),
    (149, 'ADP', 'Adposition'),
    (150, 'AUX', 'Auxiliary'),
    (151, 'CCONJ', 'Coordinating Conjunction'),
    (152, 'SCONJ', 'Subordinating Conjunction'),
    (153, 'DET', 'Determiner'),
    (154, 'NUM', 'Numeral'),
    (155, 'PART', 'Particle'),
    (156, 'PRON', 'Pronoun'),
    (157, 'PUNCT', 'Punctuation'),
    (158, 'SYM', 'Symbol'),
    (159, 'X', 'Other'),
    (160, 'nsubj', 'Nominal Subject'),
    (161, 'nsubj:pass', 'Passive Nominal Subject'),
    (162, 'dobj', 'Direct Object'),
    (163, 'iobj', 'Indirect Object'),
    (164, 'csubj', 'Clausal Subject'),
    (165, 'csubj:pass', 'Passive Clausal Subject'),
    (166, 'obl', 'Oblique Nominal'),
    (167, 'vocative', 'Vocative'),
    (168, 'expl', 'Expletive'),
    (169, 'dislocated', 'Dislocated Elements'),
    (170, 'aux:pass', 'Passive Auxiliary'),
    (171, 'cop', 'Copula'),
    (172, 'arg', 'Argument'),
    (173, 'agent', 'Agent'),
    (174, 'comp', 'Complement'),
    (175, 'nmod', 'Nominal Modifier'),
    (176, 'nmod:poss', 'Possessive Nominal Modifier'),
    (177, 'amod', 'Adjectival Modifier'),
    (178, 'advcl', 'Adverbial Clause Modifier'),
    (179, 'advmod', 'Adverbial Modifier'),
    (180, 'clf', 'Classifier'),
    (181, 'case', 'Case Marking'),
    (182, 'conj', 'Conjunct'),
    (183, 'cc', 'Coordinating Conjunction'),
    (184, 'parataxis', 'Parataxis'),
    (185, 'acl', 'Adnominal Clausal Modifier'),
    (186, 'acl:relcl', 'Relative Clause Modifier'),
    (187, 'xcomp', 'Open Clausal Complement'),
    (188, 'ccomp', 'Clausal Complement'),
    (189, 'compound', 'Compound'),
    (190, 'fixed', 'Fixed Multiword Expression'),
    (191, 'flat', 'Flat Multiword Expression'),
    (192, 'flat:name', 'Names'),
    (193, 'list', 'List'),
    (194, 'orphan', 'Orphan'),
    (195, 'goeswith', 'Goes With'),
    (196, 'reparandum', 'Reparandum'),
    (197, 'root', 'Root'),
    (198, 'dep', 'Unspecified Dependency'),
    (199, 'appos', 'Appositional Modifier'),
    (200, 'nummod', 'Numeric Modifier'),
    (201, 'discourse', 'Discourse Element'),
    (202, 'expl:pv', 'Passive Expletive'),
    (203, 'expl:subj', 'Subject Expletive'),
    (204, 'dislocated:nsubj', 'Dislocated Nominal Subject'),
    (205, 'dislocated:obj', 'Dislocated Object');

-- Reset the sequence to the max id + 1
SELECT setval(pg_get_serial_sequence('"lookups"."ud_labels"', 'ud_label_id'), 205);

-- Documents
INSERT INTO "documents"."documents" ("document_id", "created_date_utc", "parsed_date_utc", "parsed_json_date_utc")
VALUES ('ef9c14ea-2c6e-42bc-b947-b281984ed6a5', '2025-08-20T18:35:37.7982459'::TIMESTAMPTZ, '2025-08-20T18:38:03.6903271'::TIMESTAMPTZ, NULL);

-- Texts
INSERT INTO "documents"."texts" ("text_id", "content", "content_hash", "word_count", "character_count", "created_at_utc", "language_id")
VALUES
    ('e6f8442c-4b27-4d6b-8c0c-3cc85476ba54', '## Academic Translation

Быстрая Приключение

О, есть три смелых исследователя, которые вчера быстро обнаружили древнюю карту. Они тщательно изучили её, но таинственные символы казались незнакомыми — как древние иероглифы. "Вау!" — воскликнула Сара. Карта показывала сокровище стоимостью в 500 долларов, спрятанное где-то. Поскольку погода была идеальной, и поскольку у них был опыт, исследователи решили отправиться на поиски немедленно. Это было, безусловно, опасно, но чрезвычайно захватывающе. Команда хорошо подготовилась к этой экспедиции по случаю.

## Natural Translation

Быстрое Приключение

О! Вчера трое смелых исследователей нашли древнюю карту. Они её внимательно посмотрели, но таинственные значки казались чужими — словно древние иероглифы. «Ух ты!» — воскликнула Сара. На карте было указано, что где-то спрятано сокровище на 500 долларов. Погода была идеальной, и они решили сразу отправиться на поиски, поскольку у них был опыт. Это, конечно, было опасно, но очень интересно. Команда хорошо подготовилась к этому случайному походу.

## Slang Translation

Приключение на Скорую Руку

О! Вчера трое отважных искателей приключений нарыли древнюю карту. Они её внимательно глянули, только загадочные символы были какие-то левые — как древние иероглифы. «Вот это да!» — выпалила Сара. На карте было показано, что где-то зарыт клад на 500 баксов. Погода была просто огонь, и с их опытом команда решила быстро отправиться на поиски. Было, конечно, рискованно, но просто нереально круто. Ребята отлично подготовились к этому экспромту.

## Explanation

The Academic Translation adopts a more formal tone, suitable for a scholarly audience. The translation maintains the structural integrity of the original English text, focusing on precise and polished language. This version uses words like "исследователи" (explorers) and "исследователи решили отправиться" (the adventurers decided to search) reflecting a formal register.

The Natural Translation moves towards a conversational tone, making it more relatable and fluid. Words like "посмотрели" (looked at) and "направились на поиски" (decided to search) lend a sense of casualness, matching everyday spoken language.

The Slang Translation introduces colloquial expressions, using phrases like "нарили" (found a map, slang for discovered) and "клево" (cool) which are popular among younger audiences or in less formal contexts. This version breaks away from standard grammar for a more laid-back vibe, capturing the spontaneity of the adventure.

## Verbs Used

1. Обнаружить - to discover

2. Изучить - to examine

3. Воскликнуть - to exclaim

4. Показывать - to show

5. Решить - to decide

6. Подготовиться - to prepare

## Key Phrases

- "смелые исследователи" (brave explorers) - highlights the courage of the characters.

- "древняя карта" (ancient map) - emphasizes the historical and adventurous nature of the map.

- "исследователи решили" (adventurers decided) - implies a moment of decision-making and action.

- "захватывающе" (exciting) - conveys the thrill and potential risks associated with the adventure.', '87c617daa462b683fe791cc89b183c6bd12e01c7c3a18bdd0b344c72e6740cbd', 443, 3076, '2025-08-20T18:35:38.2179523'::TIMESTAMPTZ, '92412bc1-c4b1-4c0c-ae35-ee6918833400'),

    ('e0e61633-7146-4ccf-881e-69fa682b620b', 'English Text

The Quick Adventure

Oh! There are three brave explorers who quickly discovered an ancient map yesterday. They carefully examined it, but the mysterious symbols seemed foreign--like ancient hieroglyphs. "Wow!" exclaimed Sarah. The map showed $500 worth of treasure hidden somewhere. Because the weather was perfect, and since they had experience, the adventurers decided to search immediately. It was obviously dangerous, yet extremely exciting. The team prepared themselves well for this ad hoc expedition.', 'ac0b725ff5156063ee9b58c683b201733aee05e7d50369014bf562d8ed1f1cba', 75, 518, '2025-08-20T18:35:38.0914306'::TIMESTAMPTZ, 'a31069b3-9e4d-4fcd-b636-bcbd41965767');

-- Note: Skipping the large JSON text insert for brevity - it can be added later

-- Versions (order matters due to self-referential FK)
INSERT INTO "documents"."versions" ("version_id", "document_id", "text_id", "language_id", "created_date_utc", "parent_version_id")
VALUES
    ('dd63f66e-7cf4-496d-a392-78eed5d9bf7a', 'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', 'e0e61633-7146-4ccf-881e-69fa682b620b', 'a31069b3-9e4d-4fcd-b636-bcbd41965767', '2025-08-20T18:35:38.1554037'::TIMESTAMPTZ, NULL),
    ('394731b7-11f5-4edc-b313-5e9cd43af1dd', 'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', 'e6f8442c-4b27-4d6b-8c0c-3cc85476ba54', '92412bc1-c4b1-4c0c-ae35-ee6918833400', '2025-08-20T18:35:38.2228952'::TIMESTAMPTZ, 'dd63f66e-7cf4-496d-a392-78eed5d9bf7a');

-- Lemmas
INSERT INTO "linguistics"."lemmas" ("lemma_id", "citation_form", "part_of_speech_id", "language_id", "gender_code", "animacy_code", "is_reflexive_paradigm", "created_utc", "text_id")
VALUES
    ('85da9fb3-cf81-4f7f-bdb3-4314830d337d', 'ah', 10, '92412bc1-c4b1-4c0c-ae35-ee6918833400', 'NA', 'NA', FALSE, '2025-08-18T04:02:53.043'::TIMESTAMPTZ, NULL),
    ('399e2f7b-1988-403d-b957-8a7edb53360f', 'приключение', 1, '92412bc1-c4b1-4c0c-ae35-ee6918833400', 'N', 'INAN', FALSE, '2025-08-18T04:15:13.664'::TIMESTAMPTZ, NULL),
    ('05a0bb8d-fa0a-48d9-be93-dfb4406630db', 'о', 10, '92412bc1-c4b1-4c0c-ae35-ee6918833400', 'NA', 'NA', FALSE, '2025-08-18T03:46:28.959'::TIMESTAMPTZ, NULL),
    ('7df3b690-457e-4903-82ee-ff394cada1ed', 'быстрый', 3, '92412bc1-c4b1-4c0c-ae35-ee6918833400', 'N', 'INAN', FALSE, '2025-08-18T04:15:13.506'::TIMESTAMPTZ, NULL);

-- Inflections
INSERT INTO "linguistics"."inflections" ("inflection_id", "lemma_id", "surface", "phonetic_ipa", "feature_case", "feature_number", "feature_gender", "feature_person", "feature_tense", "feature_aspect", "feature_mood", "feature_voice", "feature_degree", "feature_animacy", "feature_polarity", "reflexive", "created_utc", "text_id")
VALUES
    ('18e15818-01a4-45ea-8397-3acc37506f73', '7df3b690-457e-4903-82ee-ff394cada1ed', 'Быстрое', '/bɨˈstrojə/', 'NOM', 'SG', 'N', 'NA', 'NA', 'NA', 'NA', 'NA', 'NA', 'INAN', 'Aff', FALSE, '2025-08-18T04:15:13.6'::TIMESTAMPTZ, NULL),
    ('3816e6b5-2f74-4e3b-b21f-7957d525f87a', '05a0bb8d-fa0a-48d9-be93-dfb4406630db', 'О!', '/o/', 'NA', 'NA', 'NA', 'NA', 'NA', 'NA', 'NA', 'NA', 'NA', 'NA', 'Aff', FALSE, '2025-08-18T04:02:48.195'::TIMESTAMPTZ, NULL);

COMMIT;

-- ============================================================================
-- SECTION 12: STORED PROCEDURES / FUNCTIONS
-- ============================================================================

-- delete_document: Simple cascade delete
CREATE OR REPLACE PROCEDURE "documents"."delete_document"(
    p_doc_id UUID
)
LANGUAGE plpgsql
AS $$
BEGIN
    -- Delete all texts associated with the document's versions
    DELETE FROM documents.texts t
    USING documents.versions v
    WHERE t.text_id = v.text_id
      AND v.document_id = p_doc_id;

    -- Delete all versions for the document
    DELETE FROM documents.versions
    WHERE document_id = p_doc_id;

    -- Delete the document itself
    DELETE FROM documents.documents
    WHERE document_id = p_doc_id;
EXCEPTION
    WHEN OTHERS THEN
        RAISE EXCEPTION 'Error deleting document: %', SQLERRM;
END;
$$;

-- single_delete_document: Simple single row delete
CREATE OR REPLACE PROCEDURE "documents"."single_delete_document"(
    p_doc_id UUID
)
LANGUAGE plpgsql
AS $$
BEGIN
    DELETE FROM documents.documents
    WHERE document_id = p_doc_id;
EXCEPTION
    WHEN OTHERS THEN
        RAISE EXCEPTION 'Error deleting document: %', SQLERRM;
END;
$$;

-- single_delete_text: Simple single row delete
CREATE OR REPLACE PROCEDURE "documents"."single_delete_text"(
    p_text_id UUID
)
LANGUAGE plpgsql
AS $$
BEGIN
    DELETE FROM documents.texts
    WHERE text_id = p_text_id;
EXCEPTION
    WHEN OTHERS THEN
        RAISE EXCEPTION 'Error deleting text: %', SQLERRM;
END;
$$;

-- get_document_version_graph: Returns version tree (FUNCTION, not PROCEDURE, since it returns data)
CREATE OR REPLACE FUNCTION "documents"."get_document_version_graph"(
    p_doc_id UUID
)
RETURNS TABLE (
    content TEXT,
    path_label TEXT
)
LANGUAGE plpgsql
AS $$
BEGIN
    RETURN QUERY
    WITH RECURSIVE VersionTree AS (
        -- Anchor: root versions (no parent)
        SELECT
            txt.content,
            txt.language_id,
            v.version_id,
            v.parent_version_id,
            1 AS depth,
            v.version_id::TEXT AS path
        FROM documents.versions v
        INNER JOIN documents.texts txt ON v.text_id = txt.text_id
        WHERE v.document_id = p_doc_id
          AND v.parent_version_id IS NULL

        UNION ALL

        -- Recursive: child versions
        SELECT
            txt.content,
            txt.language_id,
            v.version_id,
            v.parent_version_id,
            vt.depth + 1,
            vt.path || '>' || v.version_id::TEXT
        FROM documents.versions v
        INNER JOIN documents.texts txt ON v.text_id = txt.text_id
        INNER JOIN VersionTree vt ON v.parent_version_id = vt.version_id
        WHERE v.document_id = p_doc_id
    )
    SELECT
        vt2.content,
        CASE
            WHEN vt2.depth = 1 THEN 'Original Document'
            WHEN vt2.depth = 2 THEN 'Translated Document'
            WHEN vt2.depth = 3 THEN 'Parsed Document - JSON'
            ELSE 'Annotation ' || (vt2.depth - 3)::TEXT
        END AS path_label
    FROM VersionTree vt2
    ORDER BY vt2.path;
END;
$$;

-- delete_document_cascade: Complex cascade delete with dry-run support
CREATE OR REPLACE PROCEDURE "documents"."delete_document_cascade"(
    p_document_id UUID,
    INOUT p_deleted_rows_count INT DEFAULT 0,
    INOUT p_deleted_tables_info TEXT DEFAULT '',
    p_dry_run BOOLEAN DEFAULT FALSE
)
LANGUAGE plpgsql
AS $$
DECLARE
    v_current_rows INT;
    v_total_rows INT := 0;
    v_document_id_string TEXT := p_document_id::TEXT;
    v_table_info TEXT := '';
BEGIN
    -- Validate document exists
    IF NOT EXISTS (SELECT 1 FROM "documents"."documents" WHERE "document_id" = p_document_id) THEN
        RAISE EXCEPTION 'Document with ID % does not exist', v_document_id_string;
    END IF;

    RAISE NOTICE 'Starting deletion process for document: %', v_document_id_string;
    IF p_dry_run THEN
        RAISE NOTICE '*** DRY RUN MODE - No actual deletions will occur ***';
    END IF;

    -- 1. Inflections (depend on lemmas)
    IF p_dry_run THEN
        SELECT COUNT(*) INTO v_current_rows FROM "linguistics"."inflections"
        WHERE "lemma_id" IN (
            SELECT l."lemma_id" FROM "linguistics"."lemmas" l
            WHERE l."text_id" IN (
                SELECT DISTINCT v."text_id" FROM "documents"."versions" v
                WHERE v."document_id" = p_document_id
            )
        );
    ELSE
        DELETE FROM "linguistics"."inflections"
        WHERE "lemma_id" IN (
            SELECT l."lemma_id" FROM "linguistics"."lemmas" l
            WHERE l."text_id" IN (
                SELECT DISTINCT v."text_id" FROM "documents"."versions" v
                WHERE v."document_id" = p_document_id
            )
        );
        GET DIAGNOSTICS v_current_rows = ROW_COUNT;
    END IF;
    v_total_rows := v_total_rows + v_current_rows;
    v_table_info := v_table_info || 'linguistics.inflections: ' || v_current_rows || ' rows; ';
    RAISE NOTICE 'Inflections: % rows', v_current_rows;

    -- 2. Tokens (depend on sentences)
    IF p_dry_run THEN
        SELECT COUNT(*) INTO v_current_rows FROM "linguistics"."tokens"
        WHERE "sentence_id" IN (
            SELECT s."sentence_id" FROM "linguistics"."sentences" s
            INNER JOIN "documents"."versions" v ON s."document_version_id" = v."version_id"
            WHERE v."document_id" = p_document_id
        );
    ELSE
        DELETE FROM "linguistics"."tokens"
        WHERE "sentence_id" IN (
            SELECT s."sentence_id" FROM "linguistics"."sentences" s
            INNER JOIN "documents"."versions" v ON s."document_version_id" = v."version_id"
            WHERE v."document_id" = p_document_id
        );
        GET DIAGNOSTICS v_current_rows = ROW_COUNT;
    END IF;
    v_total_rows := v_total_rows + v_current_rows;
    v_table_info := v_table_info || 'linguistics.tokens: ' || v_current_rows || ' rows; ';
    RAISE NOTICE 'Tokens: % rows', v_current_rows;

    -- 3. Lemmas
    IF p_dry_run THEN
        SELECT COUNT(*) INTO v_current_rows FROM "linguistics"."lemmas"
        WHERE "text_id" IN (
            SELECT DISTINCT v."text_id" FROM "documents"."versions" v
            WHERE v."document_id" = p_document_id
        );
    ELSE
        DELETE FROM "linguistics"."lemmas"
        WHERE "text_id" IN (
            SELECT DISTINCT v."text_id" FROM "documents"."versions" v
            WHERE v."document_id" = p_document_id
        );
        GET DIAGNOSTICS v_current_rows = ROW_COUNT;
    END IF;
    v_total_rows := v_total_rows + v_current_rows;
    v_table_info := v_table_info || 'linguistics.lemmas: ' || v_current_rows || ' rows; ';
    RAISE NOTICE 'Lemmas: % rows', v_current_rows;

    -- 4. Sentences
    IF p_dry_run THEN
        SELECT COUNT(*) INTO v_current_rows FROM "linguistics"."sentences"
        WHERE "document_version_id" IN (
            SELECT v."version_id" FROM "documents"."versions" v
            WHERE v."document_id" = p_document_id
        );
    ELSE
        DELETE FROM "linguistics"."sentences"
        WHERE "document_version_id" IN (
            SELECT v."version_id" FROM "documents"."versions" v
            WHERE v."document_id" = p_document_id
        );
        GET DIAGNOSTICS v_current_rows = ROW_COUNT;
    END IF;
    v_total_rows := v_total_rows + v_current_rows;
    v_table_info := v_table_info || 'linguistics.sentences: ' || v_current_rows || ' rows; ';
    RAISE NOTICE 'Sentences: % rows', v_current_rows;

    -- 5. Document Analysis
    IF p_dry_run THEN
        SELECT COUNT(*) INTO v_current_rows FROM "linguistics"."document_analysis"
        WHERE "document_id" = p_document_id;
    ELSE
        DELETE FROM "linguistics"."document_analysis"
        WHERE "document_id" = p_document_id;
        GET DIAGNOSTICS v_current_rows = ROW_COUNT;
    END IF;
    v_total_rows := v_total_rows + v_current_rows;
    v_table_info := v_table_info || 'linguistics.document_analysis: ' || v_current_rows || ' rows; ';
    RAISE NOTICE 'Document analysis: % rows', v_current_rows;

    -- 6. Document Versions
    IF p_dry_run THEN
        SELECT COUNT(*) INTO v_current_rows FROM "documents"."versions"
        WHERE "document_id" = p_document_id;
    ELSE
        DELETE FROM "documents"."versions"
        WHERE "document_id" = p_document_id;
        GET DIAGNOSTICS v_current_rows = ROW_COUNT;
    END IF;
    v_total_rows := v_total_rows + v_current_rows;
    v_table_info := v_table_info || 'documents.versions: ' || v_current_rows || ' rows; ';
    RAISE NOTICE 'Document versions: % rows', v_current_rows;

    -- 7. Orphaned Texts
    IF p_dry_run THEN
        SELECT COUNT(*) INTO v_current_rows FROM "documents"."texts"
        WHERE "text_id" IN (
            SELECT DISTINCT v."text_id" FROM "documents"."versions" v
            WHERE v."document_id" = p_document_id
        )
        AND NOT EXISTS (
            SELECT 1 FROM "documents"."versions" v2
            WHERE v2."text_id" = "documents"."texts"."text_id"
        );
    ELSE
        DELETE FROM "documents"."texts"
        WHERE "text_id" IN (
            SELECT DISTINCT v."text_id" FROM "documents"."versions" v
            WHERE v."document_id" = p_document_id
        )
        AND NOT EXISTS (
            SELECT 1 FROM "documents"."versions" v2
            WHERE v2."text_id" = "documents"."texts"."text_id"
        );
        GET DIAGNOSTICS v_current_rows = ROW_COUNT;
    END IF;
    v_total_rows := v_total_rows + v_current_rows;
    v_table_info := v_table_info || 'documents.texts: ' || v_current_rows || ' rows; ';
    RAISE NOTICE 'Orphaned texts: % rows', v_current_rows;

    -- 8. Delete the document
    IF p_dry_run THEN
        SELECT COUNT(*) INTO v_current_rows FROM "documents"."documents"
        WHERE "document_id" = p_document_id;
    ELSE
        DELETE FROM "documents"."documents"
        WHERE "document_id" = p_document_id;
        GET DIAGNOSTICS v_current_rows = ROW_COUNT;
    END IF;
    v_total_rows := v_total_rows + v_current_rows;
    v_table_info := v_table_info || 'documents.documents: ' || v_current_rows || ' rows';
    RAISE NOTICE 'Document: % rows', v_current_rows;

    -- Set output parameters
    p_deleted_rows_count := v_total_rows;
    p_deleted_tables_info := v_table_info;

    IF p_dry_run THEN
        RAISE NOTICE '*** DRY RUN COMPLETED - Rolling back transaction ***';
        RAISE EXCEPTION 'DRY_RUN_ROLLBACK';
    ELSE
        RAISE NOTICE 'Transaction committed successfully';
    END IF;

    RAISE NOTICE 'Total rows affected: %', v_total_rows;

EXCEPTION
    WHEN OTHERS THEN
        IF SQLERRM = 'DRY_RUN_ROLLBACK' THEN
            -- Re-raise to allow caller to catch and handle dry run
            RAISE;
        ELSE
            RAISE EXCEPTION 'Error in delete_document_cascade: %', SQLERRM;
        END IF;
END;
$$;

-- ============================================================================
-- END OF SCHEMA
-- ============================================================================
