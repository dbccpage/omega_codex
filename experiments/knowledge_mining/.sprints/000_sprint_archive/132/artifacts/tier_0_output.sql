
CREATE DATABASE llangwire;

-- Object:  Schema "documents"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE SCHEMA "documents"

-- Object:  Schema "learning"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE SCHEMA "learning"

-- Object:  Schema "linguistics"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE SCHEMA "linguistics"

-- Object:  Schema "lookups"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE SCHEMA "lookups"

-- Object:  Schema "part_of_speech"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE SCHEMA "part_of_speech"

-- Object:  Schema "research"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE SCHEMA "research"

-- Object:  Table "part_of_speech"."key_phrases"    Script Date: 8/20/2025 9:01:03 PM *****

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

	"created_at_utc" TIMESTAMPTZ NOT NULL,

	"updated_at_utc" TIMESTAMPTZ NULL,

PRIMARY KEY

(

	"key_phrase_id"

)

)

-- Object:  View "part_of_speech"."vw_key_phrases_analysis"    Script Date: 8/20/2025 9:01:03 PM *****

-- Create view for enhanced key phrase analysis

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

-- Object:  Table "documents"."documents"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "documents"."documents"(

	"document_id" UUID NOT NULL,

	"created_date_utc" TIMESTAMPTZ NOT NULL,

	"parsed_date_utc" TIMESTAMPTZ NULL,

	"parsed_json_date_utc" TIMESTAMPTZ NULL,

PRIMARY KEY

(

	"document_id"

)

)

-- Object:  Table "documents"."texts"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "documents"."texts"(

	"text_id" UUID NOT NULL,

	"content" TEXT NOT NULL,

	"content_hash" VARCHAR(64) NOT NULL,

	"word_count" INT NOT NULL,

	"character_count" INT NOT NULL,

	"created_at_utc" TIMESTAMPTZ NOT NULL,

	"language_id" UUID NOT NULL,

PRIMARY KEY

(

	"text_id"

)

)

-- Object:  Table "documents"."versions"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "documents"."versions"(

	"version_id" UUID NOT NULL,

	"document_id" UUID NOT NULL,

	"text_id" UUID NOT NULL,

	"language_id" UUID NOT NULL,

	"created_date_utc" TIMESTAMPTZ NOT NULL,

	"parent_version_id" UUID NULL,

PRIMARY KEY

(

	"version_id"

)

)

-- Object:  Table "linguistics"."compound_words"    Script Date: 8/20/2025 9:01:03 PM *****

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

PRIMARY KEY

(

	"compound_id"

)

)

-- Object:  Table "linguistics"."coreference_chains"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "linguistics"."coreference_chains"(

	"chain_id" UUID NOT NULL,

	"document_id" UUID NOT NULL,

	"text_id" UUID NOT NULL,

	"entity_type" VARCHAR(50) NULL,

	"canonical_form" VARCHAR(200) NULL,

	"salience_score" DECIMAL(3, 2) NULL,

	"first_mention_position" INT NULL,

	"last_mention_position" INT NULL,

PRIMARY KEY

(

	"chain_id"

)

)

-- Object:  Table "linguistics"."coreference_mentions"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "linguistics"."coreference_mentions"(

	"mention_id" UUID NOT NULL,

	"chain_id" UUID NOT NULL,

	"token_id" UUID NOT NULL,

	"text_id" UUID NOT NULL,

	"mention_text" VARCHAR(200) NOT NULL,

	"mention_type" VARCHAR(30) NOT NULL,

	"position_start" INT NOT NULL,

	"position_end" INT NOT NULL,

	"is_canonical" BOOLEAN NULL,

	"accessibility_level" VARCHAR(20) NULL,

PRIMARY KEY

(

	"mention_id"

)

)

-- Object:  Table "linguistics"."document_analysis"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "linguistics"."document_analysis"(

	"analysis_id" UUID NOT NULL,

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

	"created_at_utc" TIMESTAMPTZ NOT NULL,

	"text_id" UUID NULL,

 CONSTRAINT "pk_document_analysis" PRIMARY KEY

(

	"analysis_id"

)

)

-- Object:  Table "linguistics"."inflections"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "linguistics"."inflections"(

	"inflection_id" UUID NOT NULL,

	"lemma_id" UUID NOT NULL,

	"surface" VARCHAR(256) NOT NULL,

	"phonetic_ipa" VARCHAR(128) NOT NULL,

	"feature_case" VARCHAR(16) NOT NULL,

	"feature_number" VARCHAR(16) NOT NULL,

	"feature_gender" VARCHAR(16) NOT NULL,

	"feature_person" VARCHAR(16) NOT NULL,

	"feature_tense" VARCHAR(16) NOT NULL,

	"feature_aspect" VARCHAR(16) NOT NULL,

	"feature_mood" VARCHAR(16) NOT NULL,

	"feature_voice" VARCHAR(16) NOT NULL,

	"feature_degree" VARCHAR(16) NOT NULL,

	"feature_animacy" VARCHAR(16) NOT NULL,

	"feature_polarity" VARCHAR(16) NOT NULL,

	"reflexive" BOOLEAN NOT NULL,

	"created_utc" TIMESTAMPTZ NOT NULL,

	"text_id" UUID NULL,

 CONSTRAINT "pk_inflections" PRIMARY KEY

(

	"inflection_id"

)

)

-- Object:  Table "linguistics"."lemmas"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "linguistics"."lemmas"(

	"lemma_id" UUID NOT NULL,

	"citation_form" VARCHAR(256) NOT NULL,

	"part_of_speech_id" INT NOT NULL,

	"language_id" UUID NOT NULL,

	"gender_code" VARCHAR(16) NOT NULL,

	"animacy_code" VARCHAR(16) NOT NULL,

	"is_reflexive_paradigm" BOOLEAN NOT NULL,

	"created_utc" TIMESTAMPTZ NOT NULL,

	"text_id" UUID NULL,

 CONSTRAINT "pk__lemmas" PRIMARY KEY

(

	"lemma_id"

)

)

-- Object:  Table "linguistics"."morphemes"    Script Date: 8/20/2025 9:01:03 PM *****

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

	"created_at_utc" TIMESTAMPTZ NOT NULL,

PRIMARY KEY

(

	"morpheme_id"

)

)

-- Object:  Table "linguistics"."named_entity_relations"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "linguistics"."named_entity_relations"(

	"relation_id" UUID NOT NULL,

	"entity1_id" UUID NOT NULL,

	"entity2_id" UUID NOT NULL,

	"relation_type" VARCHAR(50) NOT NULL,

	"confidence_score" DECIMAL(3, 2) NULL,

	"temporal_scope" VARCHAR(100) NULL,

	"source_span" VARCHAR(200) NULL,

PRIMARY KEY

(

	"relation_id"

)

)

-- Object:  Table "linguistics"."parse_tree_nodes"    Script Date: 8/20/2025 9:01:03 PM *****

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

PRIMARY KEY

(

	"node_id"

)

)

-- Object:  Table "linguistics"."semantic_roles"    Script Date: 8/20/2025 9:01:03 PM *****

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

PRIMARY KEY

(

	"semantic_role_id"

)

)

-- Object:  Table "linguistics"."semantic_similarity"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "linguistics"."semantic_similarity"(

	"similarity_id" UUID NOT NULL,

	"token1_id" UUID NOT NULL,

	"token2_id" UUID NOT NULL,

	"text_id" UUID NOT NULL,

	"similarity_type" VARCHAR(30) NOT NULL,

	"similarity_score" DECIMAL(3, 2) NOT NULL,

	"calculation_method" VARCHAR(50) NULL,

	"shared_features" TEXT NULL,

PRIMARY KEY

(

	"similarity_id"

)

)

-- Object:  Table "linguistics"."sentences"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "linguistics"."sentences"(

	"sentence_id" UUID NOT NULL,

	"document_version_id" UUID NOT NULL,

	"order_index" INT NOT NULL,

	"span_start" INT NOT NULL,

	"span_length" INT NOT NULL,

	"text_id" UUID NULL,

PRIMARY KEY

(

	"sentence_id"

)

)

-- Object:  Table "linguistics"."syntactic_roles"    Script Date: 8/20/2025 9:01:03 PM *****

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

	"extraction_site" BOOLEAN NULL,

	"filler_gap_relation" UUID NULL,

PRIMARY KEY

(

	"role_id"

)

)

-- Object:  Table "linguistics"."tokens"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "linguistics"."tokens"(

	"token_id" UUID NOT NULL,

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

PRIMARY KEY

(

	"token_id"

)

)

-- Object:  Table "linguistics"."transformations"    Script Date: 8/20/2025 9:01:03 PM *****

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

PRIMARY KEY

(

	"transformation_id"

)

)

-- Object:  Table "linguistics"."word_senses"    Script Date: 8/20/2025 9:01:03 PM *****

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

PRIMARY KEY

(

	"sense_id"

)

)

-- Object:  Table "lookups"."genders"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "lookups"."genders"(

	"gender_id" UUID NOT NULL,

	"gender_code" CHAR(1) NOT NULL,

	"gender_name" VARCHAR(20) NOT NULL,

	"language_id" UUID NOT NULL,

PRIMARY KEY

(

	"gender_id"

)

)

-- Object:  Table "lookups"."language_models"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "lookups"."language_models"(

	"model_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,

	"modelseries" VARCHAR(50) NOT NULL,

	"apimodelname" VARCHAR(50) NOT NULL,

	"description" VARCHAR(255) NOT NULL,

PRIMARY KEY

(

	"model_id"

)

)

-- Object:  Table "lookups"."languages"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "lookups"."languages"(

	"language_id" UUID NOT NULL,

	"name" VARCHAR(100) NOT NULL,

	"display_name" VARCHAR(100) NOT NULL,

	"code" INT NOT NULL,

	"iso_code" VARCHAR(10) NOT NULL,

	"is_active" BOOLEAN NOT NULL,

	"created_at_utc" TIMESTAMPTZ NOT NULL,

	"updated_at_utc" TIMESTAMPTZ NULL,

PRIMARY KEY

(

	"language_id"

)

)

-- Object:  Table "lookups"."part_of_speech"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "lookups"."part_of_speech"(

	"part_of_speech_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,

	"name" VARCHAR(50) NOT NULL,

	"abbreviation" VARCHAR(10) NOT NULL,

	"description" VARCHAR(255) NULL,

	"is_content_word" BOOLEAN NOT NULL,

	"is_function_word" BOOLEAN NOT NULL,

PRIMARY KEY

(

	"part_of_speech_id"

)

)

-- Object:  Table "lookups"."tenses"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "lookups"."tenses"(

	"tense_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,

	"tense_name" VARCHAR(50) NOT NULL,

PRIMARY KEY

(

	"tense_id"

)

)

-- Object:  Table "lookups"."translation_styles"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "lookups"."translation_styles"(

	"style_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,

	"style_name" VARCHAR(50) NOT NULL,

	"description" VARCHAR(255) NOT NULL,

	"target_audience" VARCHAR(100) NULL,

	"complexity_level" VARCHAR(20) NULL,

	"example_context" VARCHAR(500) NULL,

PRIMARY KEY

(

	"style_id"

)

)

-- Object:  Table "lookups"."ud_labels"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE TABLE "lookups"."ud_labels"(

	"ud_label_id" INT GENERATED ALWAYS AS IDENTITY NOT NULL,

	"code" VARCHAR(32) NOT NULL,

	"name" VARCHAR(64) NOT NULL,

PRIMARY KEY

(

	"ud_label_id"

)

)

INSERT "documents"."documents" ("document_id", "created_date_utc", "parsed_date_utc", "parsed_json_date_utc") VALUES (N'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', CAST(N'2025-08-20T18:35:37.7982459' AS TIMESTAMPTZ), CAST(N'2025-08-20T18:38:03.6903271' AS TIMESTAMPTZ), NULL)

INSERT "documents"."texts" ("text_id", "content", "content_hash", "word_count", "character_count", "created_at_utc", "language_id") VALUES (N'e6f8442c-4b27-4d6b-8c0c-3cc85476ba54', N'## Academic Translation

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

- "захватывающе" (exciting) – conveys the thrill and potential risks associated with the adventure.', N'87c617daa462b683fe791cc89b183c6bd12e01c7c3a18bdd0b344c72e6740cbd', 443, 3076, CAST(N'2025-08-20T18:35:38.2179523' AS TIMESTAMPTZ), N'92412bc1-c4b1-4c0c-ae35-ee6918833400')

INSERT "documents"."texts" ("text_id", "content", "content_hash", "word_count", "character_count", "created_at_utc", "language_id") VALUES (N'e0e61633-7146-4ccf-881e-69fa682b620b', N'English Text

The Quick Adventure

Oh! There are three brave explorers who quickly discovered an ancient map yesterday. They carefully examined it, but the mysterious symbols seemed foreign—like ancient hieroglyphs. "Wow!" exclaimed Sarah. The map showed $500 worth of treasure hidden somewhere. Because the weather was perfect, and since they had experience, the adventurers decided to search immediately. It was obviously dangerous, yet extremely exciting. The team prepared themselves well for this ad hoc expedition.', N'ac0b725ff5156063ee9b58c683b201733aee05e7d50369014bf562d8ed1f1cba', 75, 518, CAST(N'2025-08-20T18:35:38.0914306' AS TIMESTAMPTZ), N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

INSERT "documents"."texts" ("text_id", "content", "content_hash", "word_count", "character_count", "created_at_utc", "language_id") VALUES (N'ce82ae4d-4519-4f2f-8e5a-a9aed2af67fa', N'{

  "DocumentAnalysis": {

    "Language": "Russian",

    "Difficulty": "Intermediate",

    "Topics": "

      "exploration",

      "adventure",

      "treasure hunting"

    ",

    "Register": "Mixed",

    "TextType": "Narrative",

    "SentimentOverall": 0.5,

    "ComplexityScore": 0.6,

    "ReadabilityScore": 0.7

  },

  "Paragraphs": "

    {

      "id": "para-1",

      "text": "быстрая приключение\nо, есть три смелых исследователя, которые вчера быстро обнаружили древнюю карту. они тщательно изучили её, но таинственные символы казались незнакомыми — как древние иероглифы. \"вау!\" — воскликнула сара. карта показывала сокровище стоимостью в 500 долларов, спрятанное где-то. поскольку погода была идеальной, и поскольку у них был опыт, исследователи решили отправиться на поиски немедленно. это было, безусловно, опасно, но чрезвычайно захватывающе. команда хорошо подготовилась к этой экспедиции по случаю.",

      "translation": "fast adventure\noh, there are three brave explorers who quickly discovered an ancient map yesterday. they thoroughly studied it, but the mysterious symbols seemed unfamiliar — like ancient hieroglyphs. \"wow!\" exclaimed sarah. the map showed a treasure worth $500 hidden somewhere. since the weather was perfect, and since they had experience, the explorers decided to go on a quest immediately. it was certainly dangerous, but extremely exciting. the team prepared well for this occasion''s expedition.",

      "position": {

        "start": 0,

        "end": 420

      },

      "cohesion": [

        "pronouns",

        "conjunctions"

      ",

      "Topic": "Exploration",

      "Index": 0

    },

    {

      "Id": "para-2",

      "Text": "Быстрое Приключение\nО! Вчера трое смелых исследователей нашли древнюю карту. Они её внимательно посмотрели, но таинственные значки казались чужими — словно древние иероглифы. «Ух ты!» — воскликнула Сара. На карте было указано, что где-то спрятано сокровище на 500 долларов. Погода была идеальной, и они решили сразу отправиться на поиски, поскольку у них был опыт. Это, конечно, было опасно, но очень интересно. Команда хорошо подготовилась к этому случайному походу.",

      "Translation": "Quick Adventure\nOh! Yesterday, three brave explorers found an ancient map. They looked at it carefully, but the mysterious signs seemed foreign — like ancient hieroglyphs. \"Wow!\" exclaimed Sarah. The map indicated that a treasure worth $500 was hidden somewhere. The weather was perfect, and they decided to go on a search immediately since they had experience. It was, of course, dangerous, but very interesting. The team prepared well for this impromptu hike.",

      "Position": {

        "Start": 421,

        "End": 842

      },

      "Cohesion": "

        "pronouns",

        "conjunctions"

      ",

      "Topic": "Treasure Hunting",

      "Index": 1

    },

    {

      "Id": "para-3",

      "Text": "Приключение на Скорую Руку\nО! Вчера трое отважных искателей приключений нарыли древнюю карту. Они её внимательно глянули, только загадочные символы были какие-то левые — как древние иероглифы. «Вот это да!» — выпалила Сара. На карте было показано, что где-то зарыт клад на 500 баксов. Погода была просто огонь, и с их опытом команда решила быстро отправиться на поиски. Было, конечно, рискованно, но просто нереально круто. Ребята отлично подготовились к этому экспромту.",

      "Translation": "On-the-Fly Adventure\nOh! Yesterday, three daring adventurers unearthed an ancient map. They took a good look at it, but the mysterious symbols were kind of random — like ancient hieroglyphs. \"Wow!\" exclaimed Sarah. The map showed that a treasure worth $500 was buried somewhere. The weather was perfect, and with their experience, the team decided to quickly go on the search. It was, of course, risky, but simply incredibly cool. The guys prepared excellently for this impromptu trip.",

      "Position": {

        "Start": 843,

        "End": 1248

      },

      "Cohesion": "

        "pronouns",

        "conjunctions"

      ",

      "Topic": "Adventuring",

      "Index": 2

    }

  ],

  "Sentences": "

    {

      "id": "sent-1",

      "paragraphid": "para-1",

      "text": "о, есть три смелых исследователя, которые вчера быстро обнаружили древнюю карту.",

      "translation": "oh, there are three brave explorers who quickly discovered an ancient map yesterday.",

      "position": {

        "start": 19,

        "end": 89

      },

      "syntacticstructure": "svo",

      "sentiment": "neutral",

      "complexity": "compound",

      "dependencies": [

        {

          "type": "subject",

          "target": "word-2",

          "direction": "dependent->head"

        },

        {

          "type": "object",

          "target": "word-6",

          "direction": "dependent->head"

        }

      ",

      "Index": 0

    },

    {

      "Id": "sent-2",

      "ParagraphId": "para-1",

      "Text": "Они тщательно изучили её, но таинственные символы казались незнакомыми — как древние иероглифы.",

      "Translation": "They thoroughly studied it, but the mysterious symbols seemed unfamiliar — like ancient hieroglyphs.",

      "Position": {

        "Start": 90,

        "End": 192

      },

      "SyntacticStructure": "SVO",

      "Sentiment": "neutral",

      "Complexity": "compound",

      "Dependencies": "

        {

          "type": "subject",

          "target": "word-9",

          "direction": "dependent->head"

        },

        {

          "type": "conjunct",

          "target": "word-13",

          "direction": "head->dependent"

        }

      ",

      "Index": 1

    },

    {

      "Id": "sent-3",

      "ParagraphId": "para-1",

      "Text": "\"Вау!\" — воскликнула Сара.",

      "Translation": "\"Wow!\" exclaimed Sarah.",

      "Position": {

        "Start": 193,

        "End": 216

      },

      "SyntacticStructure": "VSO",

      "Sentiment": "positive",

      "Complexity": "simple",

      "Dependencies": "

        {

          "type": "subject",

          "target": "word-17",

          "direction": "dependent->head"

        }

      ",

      "Index": 2

    }

  ],

  "Words": "

    {

      "id": "word-1",

      "sentenceid": "sent-1",

      "original": "о",

      "lemma": "о",

      "translation": "oh",

      "partofspeech": "interjection",

      "position": {

        "start": 19,

        "end": 21,

        "insentence": 0

      },

      "morphology": {

        "person": null,

        "number": null,

        "gender": null,

        "case": null,

        "tense": null,

        "aspect": null,

        "mood": null,

        "voice": null,

        "animacy": null,

        "definiteness": null,

        "additionalfeatures": {}

      },

      "phonetics": {

        "ipa": "/o/",

        "stress": 1,

        "syllables": ["o"",

        "PhoneticFeatures": {

          "voice": "voiced"

        }

      },

      "Semantics": {

        "WordSense": "exclamation",

        "SemanticField": "expressions",

        "Polysemy": ""exclamation"",

        "Synonyms": [],

        "Antonyms": [],

        "ConnotativeFeatures": ""neutral""

      },

      "Syntax": {

        "Role": "discourse marker",

        "Dependencies": [],

        "Government": [],

        "Valency": null

      },

      "ConfidenceScore": 0.98

    },

    {

      "Id": "word-2",

      "SentenceId": "sent-1",

      "Original": "есть",

      "Lemma": "быть",

      "Translation": "are",

      "PartOfSpeech": "Verb",

      "Position": {

        "Start": 22,

        "End": 26,

        "InSentence": 1

      },

      "Morphology": {

        "Person": "3rd",

        "Number": "plural",

        "Gender": null,

        "Case": null,

        "Tense": "present",

        "Aspect": "imperfective",

        "Mood": "indicative",

        "Voice": "active",

        "Animacy": null,

        "Definiteness": null,

        "AdditionalFeatures": {}

      },

      "Phonetics": {

        "IPA": "/jestʲ/",

        "Stress": 1,

        "Syllables": ""jest"",

        "PhoneticFeatures": {

          "voice": "voiced"

        }

      },

      "Semantics": {

        "WordSense": "exist",

        "SemanticField": "existence",

        "Polysemy": ""exist"",

        "Synonyms": [],

        "Antonyms": [],

        "ConnotativeFeatures": ""neutral""

      },

      "Syntax": {

        "Role": "predicate",

        "Dependencies": "

          {

            "type": "subject",

            "target": "word-3",

            "direction": "head->dependent"

          }

        ",

        "Government": [],

        "Valency": 1

      },

      "ConfidenceScore": 0.89

    }

  ],

  "Phrases": "

    {

      "id": "phrase-1",

      "sentenceid": "sent-1",

      "text": "три смелых исследователя",

      "translation": "three brave explorers",

      "type": "nounphrase",

      "position": {

        "start": 27,

        "end": 52

      },

      "function": "subject",

      "components": ["word-3", "word-4", "word-5""

    }

  ],

  "NamedEntities": "

    {

      "text": "сара",

      "type": "person",

      "position": {

        "start": 203,

        "end": 207

      },

      "confidence": 0.95,

      "additionalinfo": {}

    }

  ",

  "Collocations": "

    {

      "pattern": "смелые исследователи",

      "exampletext": "три смелых исследователя",

      "translation": "brave explorers",

      "frequency": "medium",

      "register": "neutral",

      "usagenotes": "common expression for adventurers"

    }

  ",

  "Errors": [],

  "StyleTranslations": "

    {

      "stylename": "natural",

      "translatedtext": "естественный перевод",

      "qualityscore": 0.9,

      "styleadherence": 0.85,

      "notes": "conversational tone maintained"

    },

    {

      "stylename": "academic",

      "translatedtext": "академический перевод",

      "qualityscore": 0.88,

      "styleadherence": 0.92,

      "notes": "formal scholarly register"

    },

    {

      "stylename": "literary",

      "translatedtext": "литературный перевод",

      "qualityscore": 0.85,

      "styleadherence": 0.90,

      "notes": "artistic expression enhanced"

    },

    {

      "stylename": "technical",

      "translatedtext": "технический перевод",

      "qualityscore": 0.92,

      "styleadherence": 0.95,

      "notes": "precise terminology used"

    },

    {

      "stylename": "colloquial",

      "translatedtext": "разговорный перевод",

      "qualityscore": 0.82,

      "styleadherence": 0.88,

      "notes": "informal speech patterns"

    },

    {

      "stylename": "bureaucratic",

      "translatedtext": "бюрократический перевод",

      "qualityscore": 0.89,

      "styleadherence": 0.93,

      "notes": "official administrative tone"

    },

    {

      "stylename": "journalistic",

      "translatedtext": "журналистский перевод",

      "qualityscore": 0.87,

      "styleadherence": 0.91,

      "notes": "media reporting style"

    },

    {

      "stylename": "diplomatic",

      "translatedtext": "дипломатический перевод",

      "qualityscore": 0.90,

      "styleadherence": 0.94,

      "notes": "international relations formality"

    },

    {

      "stylename": "legal",

      "translatedtext": "юридический перевод",

      "qualityscore": 0.93,

      "styleadherence": 0.96,

      "notes": "legal terminology precision"

    },

    {

      "stylename": "poetic",

      "translatedtext": "поэтический перевод",

      "qualityscore": 0.80,

      "styleadherence": 0.85,

      "notes": "artistic meter and rhythm"

    }

  "

}', N'606e436b49e72c1c921ebc9e8b10aa6456cfc5593ddfd931c4660cb36b5a37ec', 1129, 11382, CAST(N'2025-08-20T18:38:03.6478034' AS TIMESTAMPTZ), N'92412bc1-c4b1-4c0c-ae35-ee6918833400')

INSERT "documents"."versions" ("version_id", "document_id", "text_id", "language_id", "created_date_utc", "parent_version_id") VALUES (N'd73bee9c-5ce4-4062-9f2c-139a2e3b4240', N'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', N'ce82ae4d-4519-4f2f-8e5a-a9aed2af67fa', N'92412bc1-c4b1-4c0c-ae35-ee6918833400', CAST(N'2025-08-20T18:38:03.6713444' AS TIMESTAMPTZ), N'394731b7-11f5-4edc-b313-5e9cd43af1dd')

INSERT "documents"."versions" ("version_id", "document_id", "text_id", "language_id", "created_date_utc", "parent_version_id") VALUES (N'394731b7-11f5-4edc-b313-5e9cd43af1dd', N'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', N'e6f8442c-4b27-4d6b-8c0c-3cc85476ba54', N'92412bc1-c4b1-4c0c-ae35-ee6918833400', CAST(N'2025-08-20T18:35:38.2228952' AS TIMESTAMPTZ), N'dd63f66e-7cf4-496d-a392-78eed5d9bf7a')

INSERT "documents"."versions" ("version_id", "document_id", "text_id", "language_id", "created_date_utc", "parent_version_id") VALUES (N'dd63f66e-7cf4-496d-a392-78eed5d9bf7a', N'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', N'e0e61633-7146-4ccf-881e-69fa682b620b', N'a31069b3-9e4d-4fcd-b636-bcbd41965767', CAST(N'2025-08-20T18:35:38.1554037' AS TIMESTAMPTZ), NULL)

INSERT "linguistics"."inflections" ("inflection_id", "lemma_id", "surface", "phonetic_ipa", "feature_case", "feature_number", "feature_gender", "feature_person", "feature_tense", "feature_aspect", "feature_mood", "feature_voice", "feature_degree", "feature_animacy", "feature_polarity", "reflexive", "created_utc", "text_id") VALUES (N'18e15818-01a4-45ea-8397-3acc37506f73', N'7df3b690-457e-4903-82ee-ff394cada1ed', N'Быстрое', N'/bɨˈstrojə/', N'NOM', N'SG', N'N', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'INAN', N'Aff', 0, CAST(N'2025-08-18T04:15:13.6000000' AS TIMESTAMPTZ), NULL)

INSERT "linguistics"."inflections" ("inflection_id", "lemma_id", "surface", "phonetic_ipa", "feature_case", "feature_number", "feature_gender", "feature_person", "feature_tense", "feature_aspect", "feature_mood", "feature_voice", "feature_degree", "feature_animacy", "feature_polarity", "reflexive", "created_utc", "text_id") VALUES (N'3816e6b5-2f74-4e3b-b21f-7957d525f87a', N'05a0bb8d-fa0a-48d9-be93-dfb4406630db', N'О!', N'/o/', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'Aff', 0, CAST(N'2025-08-18T04:02:48.1950000' AS TIMESTAMPTZ), NULL)

INSERT "linguistics"."lemmas" ("lemma_id", "citation_form", "part_of_speech_id", "language_id", "gender_code", "animacy_code", "is_reflexive_paradigm", "created_utc", "text_id") VALUES (N'85da9fb3-cf81-4f7f-bdb3-4314830d337d', N'ah', 10, N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'NA', N'NA', 0, CAST(N'2025-08-18T04:02:53.0430000' AS TIMESTAMPTZ), NULL)

INSERT "linguistics"."lemmas" ("lemma_id", "citation_form", "part_of_speech_id", "language_id", "gender_code", "animacy_code", "is_reflexive_paradigm", "created_utc", "text_id") VALUES (N'399e2f7b-1988-403d-b957-8a7edb53360f', N'приключение', 1, N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'N', N'INAN', 0, CAST(N'2025-08-18T04:15:13.6640000' AS TIMESTAMPTZ), NULL)

INSERT "linguistics"."lemmas" ("lemma_id", "citation_form", "part_of_speech_id", "language_id", "gender_code", "animacy_code", "is_reflexive_paradigm", "created_utc", "text_id") VALUES (N'05a0bb8d-fa0a-48d9-be93-dfb4406630db', N'о', 10, N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'NA', N'NA', 0, CAST(N'2025-08-18T03:46:28.9590000' AS TIMESTAMPTZ), NULL)

INSERT "linguistics"."lemmas" ("lemma_id", "citation_form", "part_of_speech_id", "language_id", "gender_code", "animacy_code", "is_reflexive_paradigm", "created_utc", "text_id") VALUES (N'7df3b690-457e-4903-82ee-ff394cada1ed', N'быстрый', 3, N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'N', N'INAN', 0, CAST(N'2025-08-18T04:15:13.5060000' AS TIMESTAMPTZ), NULL)

INSERT "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id") VALUES (N'338e7a37-210c-4363-a636-0981ddcef76e', N'C', N'Common', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

INSERT "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id") VALUES (N'66cef811-a278-45ee-9de4-22ecf9bee979', N'G', N'Grammatical', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

INSERT "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id") VALUES (N'eb302f1c-b5f0-4a12-8b39-455882d1e21c', N'M', N'Masculine', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

INSERT "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id") VALUES (N'7df33337-1979-4e32-9dc1-5f311f6a86fc', N'T', N'Natural', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

INSERT "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id") VALUES (N'556ee8f0-355d-407f-abad-84780044c122', N'F', N'Feminine', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

INSERT "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id") VALUES (N'76af2890-fc81-42ed-b856-8fafb9b534e6', N'N', N'Neuter', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

INSERT "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id") VALUES (N'8c4ce5d9-8c38-4bd4-8dbf-c4309c78fd99', N'I', N'Inanimate', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

INSERT "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id") VALUES (N'de5f38af-eab1-4146-b905-d7a7ff273046', N'E', N'Epicene', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

INSERT "lookups"."genders" ("gender_id", "gender_code", "gender_name", "language_id") VALUES (N'3a860c20-2364-4219-8f6e-df2ddb46ce9a', N'A', N'Animate', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')

SET IDENTITY_INSERT "lookups"."language_models" ON

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (1, N'GPT-4.1', N'gpt-4.1', N'General-purpose GPT-4 series model, good balance of speed and quality.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (2, N'GPT-4.1', N'gpt-4.1-mini', N'Smaller GPT-4.1 variant, faster and cheaper than full version.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (3, N'GPT-4.1', N'gpt-4.1-nano', N'Ultra-light GPT-4.1 variant for minimal compute and latency needs.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (4, N'GPT-4.5', N'gpt-4.5', N'High-performance successor to GPT-4, strong reasoning and coding abilities.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (5, N'GPT-4o mini', N'gpt-4o-mini', N'Multimodal GPT-4o variant, good at text+BYTEA tasks, older but still available.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (6, N'GPT-5', N'gpt-5', N'Latest flagship GPT model, highest quality reasoning, multimodal, best for complex tasks.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (7, N'GPT-5', N'gpt-5-mini', N'Smaller, faster, and cheaper variant of GPT-5 with reduced latency and cost.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (8, N'GPT-5', N'gpt-5-nano', N'Lightweight GPT-5 variant optimized for very low latency and minimal cost.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (9, N'o1 (Reasoning)', N'o1', N'Reasoning-optimized model, excels at multi-step logical and analytical tasks.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (10, N'o1 (Reasoning)', N'o1-mini', N'Smaller reasoning-optimized variant for faster turnaround at lower cost.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (11, N'o1 (Reasoning)', N'o1-pro', N'Enhanced reasoning model with greater depth and accuracy than base o1.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (12, N'o3 (Reasoning)', N'o3', N'Next-gen reasoning model, improved over o1 for complex problem-solving.')

INSERT "lookups"."language_models" ("model_id", "modelseries", "apimodelname", "description") VALUES (13, N'o3 (Reasoning)', N'o3-mini', N'Lighter o3 variant for faster reasoning with slightly reduced complexity handling.')

SET IDENTITY_INSERT "lookups"."language_models" OFF

INSERT "lookups"."languages" ("language_id", "name", "display_name", "code", "iso_code", "is_active", "created_at_utc", "updated_at_utc") VALUES (N'9d754b77-3341-47a9-a6bc-790be099d043', N'Ukrainian', N'українська', 14, N'uk', 1, CAST(N'2025-08-13T02:02:22.5300000' AS TIMESTAMPTZ), NULL)

INSERT "lookups"."languages" ("language_id", "name", "display_name", "code", "iso_code", "is_active", "created_at_utc", "updated_at_utc") VALUES (N'd9bfffc4-ad70-4471-a5f3-a3d8c4a22648', N'French', N'Français', 4, N'fr', 1, CAST(N'2025-08-13T02:02:22.5300000' AS TIMESTAMPTZ), NULL)

INSERT "lookups"."languages" ("language_id", "name", "display_name", "code", "iso_code", "is_active", "created_at_utc", "updated_at_utc") VALUES (N'a31069b3-9e4d-4fcd-b636-bcbd41965767', N'English', N'English', 1, N'en', 1, CAST(N'2025-08-13T02:02:22.5300000' AS TIMESTAMPTZ), NULL)

INSERT "lookups"."languages" ("language_id", "name", "display_name", "code", "iso_code", "is_active", "created_at_utc", "updated_at_utc") VALUES (N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'Russian', N'Русский', 2, N'ru', 1, CAST(N'2025-08-13T02:02:22.5300000' AS TIMESTAMPTZ), NULL)

SET IDENTITY_INSERT "lookups"."part_of_speech" ON

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (1, N'Noun', N'NOUN', N'Person, place, thing, or concept', 1, 0)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (2, N'Verb', N'VERB', N'Action or state of being', 1, 0)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (3, N'Adjective', N'ADJ', N'Describes or modifies nouns', 1, 0)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (4, N'Adverb', N'ADV', N'Modifies verbs, adjectives, or other adverbs', 1, 0)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (5, N'Pronoun', N'PRON', N'Replaces or refers to nouns', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (6, N'Determiner', N'DET', N'Specifies nouns (articles, demonstratives)', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (8, N'Conjunction', N'CONJ', N'Connects words, phrases, or clauses', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (9, N'Particle', N'PART', N'Function words with grammatical meaning', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (10, N'Interjection', N'INTJ', N'Expressive words or phrases', 1, 0)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (11, N'Auxiliary', N'AUX', N'Helping verbs', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (12, N'Numeral', N'NUM', N'Numbers and quantifiers', 1, 0)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (13, N'Punctuation', N'PUNCT', N'Punctuation marks', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (14, N'Symbol', N'SYM', N'Mathematical symbols, currency', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (15, N'ProperNoun', N'PROPN', N'Names of specific entities', 1, 0)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (16, N'Unknown', N'X', N'Unclassified or unclear category', 0, 0)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (17, N'Adposition', N'ADP', N'Prepositions and postpositions', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (18, N'Subordinating Conjunction', N'SCONJ', N'Subordinating conjunctions', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (19, N'Predicative', N'PRED', N'Russian predicative words (?????, ?????)', 1, 0)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (20, N'Parenthetical', N'PARENTH', N'Parenthetical expressions', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (21, N'Reflexive Pronoun', N'REFL', N'Russian reflexive ????', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (22, N'Existential there', N'EX', N'The word "there" used to assert existence, not location (e.g., "There is a cat").', 0, 1)

INSERT "lookups"."part_of_speech" ("part_of_speech_id", "name", "abbreviation", "description", "is_content_word", "is_function_word") VALUES (23, N'Foreign Word', N'FW', N'A word from another language used in the text without being fully assimilated (e.g., "ad hoc", "déjà vu").', 1, 0)

SET IDENTITY_INSERT "lookups"."part_of_speech" OFF

SET IDENTITY_INSERT "lookups"."translation_styles" ON

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (1, N'Natural', N'Flows like native Russian speech', N'General learners', N'Medium', N'Everyday conversation')

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (2, N'Academic', N'Formal, scholarly tone with complex syntax', N'University students', N'High', N'Research papers, lectures')

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (3, N'Literary', N'Artistic, expressive, preserving aesthetic qualities', N'Literature enthusiasts', N'High', N'Novels, poetry, creative writing')

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (4, N'Technical', N'Precise terminology, clarity over elegance', N'Professionals', N'Medium', N'Manuals, specifications')

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (5, N'Colloquial', N'Informal, conversational, using slang/idioms', N'Casual learners', N'Low', N'Friends, family conversations')

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (6, N'Bureaucratic', N'Official government/administrative style', N'Civil servants', N'Medium', N'Forms, official documents')

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (7, N'Journalistic', N'News media style, clear and informative', N'General public', N'Medium', N'News articles, reports')

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (8, N'Diplomatic', N'Formal, careful, politically sensitive language', N'International relations', N'High', N'Treaties, formal communications')

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (9, N'Legal', N'Precise legal terminology and formal structure', N'Legal professionals', N'High', N'Contracts, court documents')

INSERT "lookups"."translation_styles" ("style_id", "style_name", "description", "target_audience", "complexity_level", "example_context") VALUES (10, N'Poetic', N'Rhythmic, metaphorical, preserving meter/rhyme', N'Poetry lovers', N'High', N'Poems, songs, artistic expression')

SET IDENTITY_INSERT "lookups"."translation_styles" OFF

SET IDENTITY_INSERT "lookups"."ud_labels" ON

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (143, N'ADJ', N'Adjective')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (144, N'ADV', N'Adverb')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (145, N'INTJ', N'Interjection')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (146, N'NOUN', N'Noun')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (147, N'PROPN', N'Proper Noun')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (148, N'VERB', N'Verb')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (149, N'ADP', N'Adposition')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (150, N'AUX', N'Auxiliary')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (151, N'CCONJ', N'Coordinating Conjunction')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (152, N'SCONJ', N'Subordinating Conjunction')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (153, N'DET', N'Determiner')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (154, N'NUM', N'Numeral')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (155, N'PART', N'Particle')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (156, N'PRON', N'Pronoun')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (157, N'PUNCT', N'Punctuation')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (158, N'SYM', N'Symbol')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (159, N'X', N'Other')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (160, N'nsubj', N'Nominal Subject')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (161, N'nsubj:pass', N'Passive Nominal Subject')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (162, N'dobj', N'Direct Object')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (163, N'iobj', N'Indirect Object')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (164, N'csubj', N'Clausal Subject')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (165, N'csubj:pass', N'Passive Clausal Subject')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (166, N'obl', N'Oblique Nominal')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (167, N'vocative', N'Vocative')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (168, N'expl', N'Expletive')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (169, N'dislocated', N'Dislocated Elements')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (170, N'aux:pass', N'Passive Auxiliary')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (171, N'cop', N'Copula')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (172, N'arg', N'Argument')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (173, N'agent', N'Agent')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (174, N'comp', N'Complement')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (175, N'nmod', N'Nominal Modifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (176, N'nmod:poss', N'Possessive Nominal Modifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (177, N'amod', N'Adjectival Modifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (178, N'advcl', N'Adverbial Clause Modifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (179, N'advmod', N'Adverbial Modifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (180, N'clf', N'Classifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (181, N'case', N'Case Marking')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (182, N'conj', N'Conjunct')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (183, N'cc', N'Coordinating Conjunction')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (184, N'parataxis', N'Parataxis')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (185, N'acl', N'Adnominal Clausal Modifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (186, N'acl:relcl', N'Relative Clause Modifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (187, N'xcomp', N'Open Clausal Complement')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (188, N'ccomp', N'Clausal Complement')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (189, N'compound', N'Compound')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (190, N'fixed', N'Fixed Multiword Expression')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (191, N'flat', N'Flat Multiword Expression')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (192, N'flat:name', N'Names')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (193, N'list', N'List')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (194, N'orphan', N'Orphan')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (195, N'goeswith', N'Goes With')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (196, N'reparandum', N'Reparandum')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (197, N'root', N'Root')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (198, N'dep', N'Unspecified Dependency')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (199, N'appos', N'Appositional Modifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (200, N'nummod', N'Numeric Modifier')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (201, N'discourse', N'Discourse Element')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (202, N'expl:pv', N'Passive Expletive')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (203, N'expl:subj', N'Subject Expletive')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (204, N'dislocated:nsubj', N'Dislocated Nominal Subject')

INSERT "lookups"."ud_labels" ("ud_label_id", "code", "name") VALUES (205, N'dislocated:obj', N'Dislocated Object')

SET IDENTITY_INSERT "lookups"."ud_labels" OFF

-- Object:  Index "ix_texts_text_id"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_texts_text_id" ON "documents"."texts"

(

	"text_id"

)

-- Object:  Index "ix_versions_document_id_parent_version_id"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_versions_document_id_parent_version_id" ON "documents"."versions"

(

	"document_id",

	"parent_version_id",

	"version_id",

	"text_id"

)

-- Object:  Index "ix_compoundwords_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_compoundwords_text" ON "linguistics"."compound_words"

(

	"text_id"

)

-- Object:  Index "ix_compoundwords_token"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_compoundwords_token" ON "linguistics"."compound_words"

(

	"token_id"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_compoundwords_type"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_compoundwords_type" ON "linguistics"."compound_words"

(

	"compound_type"

)

-- Object:  Index "ix_coreferencechains_document"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_coreferencechains_document" ON "linguistics"."coreference_chains"

(

	"document_id"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_coreferencechains_entitytype"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_coreferencechains_entitytype" ON "linguistics"."coreference_chains"

(

	"entity_type"

)

-- Object:  Index "ix_coreferencechains_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_coreferencechains_text" ON "linguistics"."coreference_chains"

(

	"text_id"

)

-- Object:  Index "ix_coreferencementions_chain"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_coreferencementions_chain" ON "linguistics"."coreference_mentions"

(

	"chain_id"

)

-- Object:  Index "ix_coreferencementions_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_coreferencementions_text" ON "linguistics"."coreference_mentions"

(

	"text_id"

)

-- Object:  Index "ix_coreferencementions_token"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_coreferencementions_token" ON "linguistics"."coreference_mentions"

(

	"token_id"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_coreferencementions_type"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_coreferencementions_type" ON "linguistics"."coreference_mentions"

(

	"mention_type"

)

-- Object:  Index "ix_documentanalysis_textid"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_documentanalysis_textid" ON "linguistics"."document_analysis"

(

	"text_id"

)

SET ANSI_PADDING ON

-- Object:  Index "uq_inflections"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "linguistics"."inflections" ADD  CONSTRAINT "uq_inflections" UNIQUE

(

	"lemma_id",

	"surface"

)

-- Object:  Index "ix_inflections_textid"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_inflections_textid" ON "linguistics"."inflections"

(

	"text_id"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__lemmas__9465131b410a9abf"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "linguistics"."lemmas" ADD UNIQUE

(

	"language_id",

	"citation_form",

	"part_of_speech_id"

)

-- Object:  Index "ix_morphemes_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_morphemes_text" ON "linguistics"."morphemes"

(

	"text_id"

)

-- Object:  Index "ix_morphemes_token"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_morphemes_token" ON "linguistics"."morphemes"

(

	"token_id"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_morphemes_type"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_morphemes_type" ON "linguistics"."morphemes"

(

	"morpheme_type",

	"morphology_type"

)

-- Object:  Index "ix_entityrelations_entity1"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_entityrelations_entity1" ON "linguistics"."named_entity_relations"

(

	"entity1_id"

)

-- Object:  Index "ix_entityrelations_entity2"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_entityrelations_entity2" ON "linguistics"."named_entity_relations"

(

	"entity2_id"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_entityrelations_type"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_entityrelations_type" ON "linguistics"."named_entity_relations"

(

	"relation_type"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_parsetreenodes_label"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_parsetreenodes_label" ON "linguistics"."parse_tree_nodes"

(

	"node_label"

)

-- Object:  Index "ix_parsetreenodes_parent"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_parsetreenodes_parent" ON "linguistics"."parse_tree_nodes"

(

	"parent_node_id"

)

-- Object:  Index "ix_parsetreenodes_sentence"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_parsetreenodes_sentence" ON "linguistics"."parse_tree_nodes"

(

	"sentence_id"

)

-- Object:  Index "ix_parsetreenodes_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_parsetreenodes_text" ON "linguistics"."parse_tree_nodes"

(

	"text_id"

)

-- Object:  Index "ix_semanticroles_predicate"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_semanticroles_predicate" ON "linguistics"."semantic_roles"

(

	"predicate_token_id"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_semanticroles_roletype"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_semanticroles_roletype" ON "linguistics"."semantic_roles"

(

	"role_type"

)

-- Object:  Index "ix_semanticroles_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_semanticroles_text" ON "linguistics"."semantic_roles"

(

	"text_id"

)

-- Object:  Index "ix_semanticroles_token"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_semanticroles_token" ON "linguistics"."semantic_roles"

(

	"token_id"

)

-- Object:  Index "ix_semanticsimilarity_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_semanticsimilarity_text" ON "linguistics"."semantic_similarity"

(

	"text_id"

)

-- Object:  Index "ix_semanticsimilarity_token1"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_semanticsimilarity_token1" ON "linguistics"."semantic_similarity"

(

	"token1_id"

)

-- Object:  Index "ix_semanticsimilarity_token2"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_semanticsimilarity_token2" ON "linguistics"."semantic_similarity"

(

	"token2_id"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_semanticsimilarity_type"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_semanticsimilarity_type" ON "linguistics"."semantic_similarity"

(

	"similarity_type"

)

-- Object:  Index "uq__sentence__7e5d561213b1be7b"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "linguistics"."sentences" ADD UNIQUE

(

	"document_version_id",

	"order_index"

)

-- Object:  Index "ix_sentences_textid"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_sentences_textid" ON "linguistics"."sentences"

(

	"text_id"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_syntacticroles_grammaticalrole"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_syntacticroles_grammaticalrole" ON "linguistics"."syntactic_roles"

(

	"grammatical_role"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_syntacticroles_semanticrole"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_syntacticroles_semanticrole" ON "linguistics"."syntactic_roles"

(

	"semantic_role"

)

-- Object:  Index "ix_syntacticroles_sentence"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_syntacticroles_sentence" ON "linguistics"."syntactic_roles"

(

	"sentence_id"

)

-- Object:  Index "ix_syntacticroles_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_syntacticroles_text" ON "linguistics"."syntactic_roles"

(

	"text_id"

)

-- Object:  Index "ix_syntacticroles_token"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_syntacticroles_token" ON "linguistics"."syntactic_roles"

(

	"token_id"

)

-- Object:  Index "uq__tokens__b254e6aefcafaa28"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "linguistics"."tokens" ADD UNIQUE

(

	"sentence_id",

	"token_index"

)

-- Object:  Index "ix_tokens_textid"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_tokens_textid" ON "linguistics"."tokens"

(

	"text_id"

)

-- Object:  Index "ix_transformations_sentence"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_transformations_sentence" ON "linguistics"."transformations"

(

	"sentence_id"

)

-- Object:  Index "ix_transformations_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_transformations_text" ON "linguistics"."transformations"

(

	"text_id"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_transformations_type"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_transformations_type" ON "linguistics"."transformations"

(

	"transformation_type"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_wordsenses_domain"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_wordsenses_domain" ON "linguistics"."word_senses"

(

	"semantic_domain"

)

-- Object:  Index "ix_wordsenses_text"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_wordsenses_text" ON "linguistics"."word_senses"

(

	"text_id"

)

-- Object:  Index "ix_wordsenses_token"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_wordsenses_token" ON "linguistics"."word_senses"

(

	"token_id"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__genders__9d9c6ef0d44c7e70"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "lookups"."genders" ADD UNIQUE

(

	"language_id",

	"gender_code"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__language__a8189d780155b8ad"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "lookups"."language_models" ADD UNIQUE

(

	"apimodelname"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__language__153dd4a6f63843a4"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "lookups"."languages" ADD UNIQUE

(

	"iso_code"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__language__72e12f1b651af638"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "lookups"."languages" ADD UNIQUE

(

	"name"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__part_of___496a048469f09a70"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "lookups"."part_of_speech" ADD UNIQUE

(

	"abbreviation"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__part_of___72e12f1b23b96721"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "lookups"."part_of_speech" ADD UNIQUE

(

	"name"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__tenses__d52eb3036ebf38f1"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "lookups"."tenses" ADD UNIQUE

(

	"tense_name"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__translat__feccf5011c6fbe28"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "lookups"."translation_styles" ADD UNIQUE

(

	"style_name"

)

SET ANSI_PADDING ON

-- Object:  Index "uq__ud_label__357d4cf967998084"    Script Date: 8/20/2025 9:01:03 PM *****

ALTER TABLE "lookups"."ud_labels" ADD UNIQUE

(

	"code"

)

-- Object:  Index "ix_keyphrases_cultural"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_keyphrases_cultural" ON "part_of_speech"."key_phrases"

(

	"cultural_specificity"

)

-- Object:  Index "ix_keyphrases_document"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_keyphrases_document" ON "part_of_speech"."key_phrases"

(

	"document_id"

)

-- Object:  Index "ix_keyphrases_frequency"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_keyphrases_frequency" ON "part_of_speech"."key_phrases"

(

	"frequency_score" DESC

)

-- Object:  Index "ix_keyphrases_position"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_keyphrases_position" ON "part_of_speech"."key_phrases"

(

	"position_start",

	"position_end"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_keyphrases_register"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_keyphrases_register" ON "part_of_speech"."key_phrases"

(

	"register_level"

)

-- Object:  Index "ix_keyphrases_transparency"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_keyphrases_transparency" ON "part_of_speech"."key_phrases"

(

	"semantic_transparency"

)

SET ANSI_PADDING ON

-- Object:  Index "ix_keyphrases_type"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE  INDEX "ix_keyphrases_type" ON "part_of_speech"."key_phrases"

(

	"phrase_type"

)

ALTER TABLE "documents"."documents" ADD  DEFAULT (NOW() AT TIME ZONE 'UTC') FOR "created_date_utc"

ALTER TABLE "documents"."versions" ADD  DEFAULT (newsequentialid()) FOR "version_id"

ALTER TABLE "documents"."versions" ADD  DEFAULT (NOW() AT TIME ZONE 'UTC') FOR "created_date_utc"

ALTER TABLE "linguistics"."coreference_mentions" ADD  DEFAULT ((0)) FOR "is_canonical"

ALTER TABLE "linguistics"."document_analysis" ADD  DEFAULT (newsequentialid()) FOR "analysis_id"

ALTER TABLE "linguistics"."document_analysis" ADD  DEFAULT (NOW() AT TIME ZONE 'UTC') FOR "created_at_utc"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT (newsequentialid()) FOR "inflection_id"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('') FOR "phonetic_ipa"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_case"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_number"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_gender"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_person"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_tense"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_aspect"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_mood"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_voice"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_degree"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('NA') FOR "feature_animacy"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ('Aff') FOR "feature_polarity"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT ((0)) FOR "reflexive"

ALTER TABLE "linguistics"."inflections" ADD  DEFAULT (NOW() AT TIME ZONE 'UTC') FOR "created_utc"

ALTER TABLE "linguistics"."lemmas" ADD  DEFAULT (newsequentialid()) FOR "lemma_id"

ALTER TABLE "linguistics"."lemmas" ADD  DEFAULT ('NA') FOR "gender_code"

ALTER TABLE "linguistics"."lemmas" ADD  DEFAULT ('NA') FOR "animacy_code"

ALTER TABLE "linguistics"."lemmas" ADD  DEFAULT ((0)) FOR "is_reflexive_paradigm"

ALTER TABLE "linguistics"."lemmas" ADD  DEFAULT (NOW() AT TIME ZONE 'UTC') FOR "created_utc"

ALTER TABLE "linguistics"."morphemes" ADD  DEFAULT (NOW() AT TIME ZONE 'UTC') FOR "created_at_utc"

ALTER TABLE "linguistics"."sentences" ADD  DEFAULT (newsequentialid()) FOR "sentence_id"

ALTER TABLE "linguistics"."syntactic_roles" ADD  DEFAULT ((0)) FOR "extraction_site"

ALTER TABLE "linguistics"."tokens" ADD  DEFAULT (newsequentialid()) FOR "token_id"

ALTER TABLE "lookups"."languages" ADD  DEFAULT ((1)) FOR "is_active"

ALTER TABLE "lookups"."languages" ADD  DEFAULT (NOW() AT TIME ZONE 'UTC') FOR "created_at_utc"

ALTER TABLE "lookups"."part_of_speech" ADD  DEFAULT ((1)) FOR "is_content_word"

ALTER TABLE "lookups"."part_of_speech" ADD  DEFAULT ((0)) FOR "is_function_word"

ALTER TABLE "part_of_speech"."key_phrases" ADD  DEFAULT (NOW() AT TIME ZONE 'UTC') FOR "created_at_utc"

ALTER TABLE "documents"."texts"  WITH CHECK ADD  CONSTRAINT "fk_texts_languages" FOREIGN KEY("language_id")

REFERENCES "lookups"."languages" ("language_id")

ALTER TABLE "documents"."texts" CHECK CONSTRAINT "fk_texts_languages"

ALTER TABLE "documents"."versions"  WITH CHECK ADD  CONSTRAINT "fk_versions_document" FOREIGN KEY("document_id")

REFERENCES "documents"."documents" ("document_id")

ALTER TABLE "documents"."versions" CHECK CONSTRAINT "fk_versions_document"

ALTER TABLE "documents"."versions"  WITH CHECK ADD  CONSTRAINT "fk_versions_language" FOREIGN KEY("language_id")

REFERENCES "lookups"."languages" ("language_id")

ALTER TABLE "documents"."versions" CHECK CONSTRAINT "fk_versions_language"

ALTER TABLE "documents"."versions"  WITH CHECK ADD  CONSTRAINT "fk_versions_parentversion" FOREIGN KEY("parent_version_id")

REFERENCES "documents"."versions" ("version_id")

ALTER TABLE "documents"."versions" CHECK CONSTRAINT "fk_versions_parentversion"

ALTER TABLE "documents"."versions"  WITH CHECK ADD  CONSTRAINT "fk_versions_text" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ALTER TABLE "documents"."versions" CHECK CONSTRAINT "fk_versions_text"

ALTER TABLE "linguistics"."compound_words"  WITH CHECK ADD  CONSTRAINT "fk_compoundwords_texts" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."compound_words" CHECK CONSTRAINT "fk_compoundwords_texts"

ALTER TABLE "linguistics"."compound_words"  WITH CHECK ADD  CONSTRAINT "fk_compoundwords_tokens" FOREIGN KEY("token_id")

REFERENCES "linguistics"."tokens" ("token_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."compound_words" CHECK CONSTRAINT "fk_compoundwords_tokens"

ALTER TABLE "linguistics"."coreference_chains"  WITH CHECK ADD  CONSTRAINT "fk_coreferencechains_documents" FOREIGN KEY("document_id")

REFERENCES "documents"."documents" ("document_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."coreference_chains" CHECK CONSTRAINT "fk_coreferencechains_documents"

ALTER TABLE "linguistics"."coreference_chains"  WITH CHECK ADD  CONSTRAINT "fk_coreferencechains_texts" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."coreference_chains" CHECK CONSTRAINT "fk_coreferencechains_texts"

ALTER TABLE "linguistics"."coreference_mentions"  WITH CHECK ADD  CONSTRAINT "fk_coreferencementions_chains" FOREIGN KEY("chain_id")

REFERENCES "linguistics"."coreference_chains" ("chain_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."coreference_mentions" CHECK CONSTRAINT "fk_coreferencementions_chains"

ALTER TABLE "linguistics"."coreference_mentions"  WITH CHECK ADD  CONSTRAINT "fk_coreferencementions_tokens" FOREIGN KEY("token_id")

REFERENCES "linguistics"."tokens" ("token_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."coreference_mentions" CHECK CONSTRAINT "fk_coreferencementions_tokens"

ALTER TABLE "linguistics"."document_analysis"  WITH CHECK ADD  CONSTRAINT "fk_documentanalysis_documents" FOREIGN KEY("document_id")

REFERENCES "documents"."documents" ("document_id")

ALTER TABLE "linguistics"."document_analysis" CHECK CONSTRAINT "fk_documentanalysis_documents"

ALTER TABLE "linguistics"."document_analysis"  WITH CHECK ADD  CONSTRAINT "fk_documentanalysis_text" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ALTER TABLE "linguistics"."document_analysis" CHECK CONSTRAINT "fk_documentanalysis_text"

ALTER TABLE "linguistics"."inflections"  WITH CHECK ADD  CONSTRAINT "fk_inflections_lemmas" FOREIGN KEY("lemma_id")

REFERENCES "linguistics"."lemmas" ("lemma_id")

ALTER TABLE "linguistics"."inflections" CHECK CONSTRAINT "fk_inflections_lemmas"

ALTER TABLE "linguistics"."inflections"  WITH CHECK ADD  CONSTRAINT "fk_inflections_text" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ALTER TABLE "linguistics"."inflections" CHECK CONSTRAINT "fk_inflections_text"

ALTER TABLE "linguistics"."lemmas"  WITH CHECK ADD  CONSTRAINT "fk_lemmas_languages" FOREIGN KEY("language_id")

REFERENCES "lookups"."languages" ("language_id")

ALTER TABLE "linguistics"."lemmas" CHECK CONSTRAINT "fk_lemmas_languages"

ALTER TABLE "linguistics"."lemmas"  WITH CHECK ADD  CONSTRAINT "fk_lemmas_partofspeech" FOREIGN KEY("part_of_speech_id")

REFERENCES "lookups"."part_of_speech" ("part_of_speech_id")

ALTER TABLE "linguistics"."lemmas" CHECK CONSTRAINT "fk_lemmas_partofspeech"

ALTER TABLE "linguistics"."lemmas"  WITH CHECK ADD  CONSTRAINT "fk_lemmas_text" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ALTER TABLE "linguistics"."lemmas" CHECK CONSTRAINT "fk_lemmas_text"

ALTER TABLE "linguistics"."morphemes"  WITH CHECK ADD  CONSTRAINT "fk_morphemes_texts" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."morphemes" CHECK CONSTRAINT "fk_morphemes_texts"

ALTER TABLE "linguistics"."morphemes"  WITH CHECK ADD  CONSTRAINT "fk_morphemes_tokens" FOREIGN KEY("token_id")

REFERENCES "linguistics"."tokens" ("token_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."morphemes" CHECK CONSTRAINT "fk_morphemes_tokens"

ALTER TABLE "linguistics"."parse_tree_nodes"  WITH CHECK ADD  CONSTRAINT "fk_parsetreenodes_head" FOREIGN KEY("head_token_id")

REFERENCES "linguistics"."tokens" ("token_id")

ALTER TABLE "linguistics"."parse_tree_nodes" CHECK CONSTRAINT "fk_parsetreenodes_head"

ALTER TABLE "linguistics"."parse_tree_nodes"  WITH CHECK ADD  CONSTRAINT "fk_parsetreenodes_parent" FOREIGN KEY("parent_node_id")

REFERENCES "linguistics"."parse_tree_nodes" ("node_id")

ALTER TABLE "linguistics"."parse_tree_nodes" CHECK CONSTRAINT "fk_parsetreenodes_parent"

ALTER TABLE "linguistics"."parse_tree_nodes"  WITH CHECK ADD  CONSTRAINT "fk_parsetreenodes_sentences" FOREIGN KEY("sentence_id")

REFERENCES "linguistics"."sentences" ("sentence_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."parse_tree_nodes" CHECK CONSTRAINT "fk_parsetreenodes_sentences"

ALTER TABLE "linguistics"."parse_tree_nodes"  WITH CHECK ADD  CONSTRAINT "fk_parsetreenodes_texts" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."parse_tree_nodes" CHECK CONSTRAINT "fk_parsetreenodes_texts"

ALTER TABLE "linguistics"."semantic_roles"  WITH CHECK ADD  CONSTRAINT "fk_semanticroles_predicates" FOREIGN KEY("predicate_token_id")

REFERENCES "linguistics"."tokens" ("token_id")

ALTER TABLE "linguistics"."semantic_roles" CHECK CONSTRAINT "fk_semanticroles_predicates"

ALTER TABLE "linguistics"."semantic_roles"  WITH CHECK ADD  CONSTRAINT "fk_semanticroles_texts" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."semantic_roles" CHECK CONSTRAINT "fk_semanticroles_texts"

ALTER TABLE "linguistics"."semantic_roles"  WITH CHECK ADD  CONSTRAINT "fk_semanticroles_tokens" FOREIGN KEY("token_id")

REFERENCES "linguistics"."tokens" ("token_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."semantic_roles" CHECK CONSTRAINT "fk_semanticroles_tokens"

ALTER TABLE "linguistics"."semantic_similarity"  WITH CHECK ADD  CONSTRAINT "fk_semanticsimilarity_texts" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."semantic_similarity" CHECK CONSTRAINT "fk_semanticsimilarity_texts"

ALTER TABLE "linguistics"."semantic_similarity"  WITH CHECK ADD  CONSTRAINT "fk_semanticsimilarity_token1" FOREIGN KEY("token1_id")

REFERENCES "linguistics"."tokens" ("token_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."semantic_similarity" CHECK CONSTRAINT "fk_semanticsimilarity_token1"

ALTER TABLE "linguistics"."semantic_similarity"  WITH CHECK ADD  CONSTRAINT "fk_semanticsimilarity_token2" FOREIGN KEY("token2_id")

REFERENCES "linguistics"."tokens" ("token_id")

ALTER TABLE "linguistics"."semantic_similarity" CHECK CONSTRAINT "fk_semanticsimilarity_token2"

ALTER TABLE "linguistics"."sentences"  WITH CHECK ADD  CONSTRAINT "fk_sentences_text" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ALTER TABLE "linguistics"."sentences" CHECK CONSTRAINT "fk_sentences_text"

ALTER TABLE "linguistics"."sentences"  WITH CHECK ADD  CONSTRAINT "fk_sentences_versions" FOREIGN KEY("document_version_id")

REFERENCES "documents"."versions" ("version_id")

ALTER TABLE "linguistics"."sentences" CHECK CONSTRAINT "fk_sentences_versions"

ALTER TABLE "linguistics"."syntactic_roles"  WITH CHECK ADD  CONSTRAINT "fk_syntacticroles_fillergap" FOREIGN KEY("filler_gap_relation")

REFERENCES "linguistics"."syntactic_roles" ("role_id")

ALTER TABLE "linguistics"."syntactic_roles" CHECK CONSTRAINT "fk_syntacticroles_fillergap"

ALTER TABLE "linguistics"."syntactic_roles"  WITH CHECK ADD  CONSTRAINT "fk_syntacticroles_sentences" FOREIGN KEY("sentence_id")

REFERENCES "linguistics"."sentences" ("sentence_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."syntactic_roles" CHECK CONSTRAINT "fk_syntacticroles_sentences"

ALTER TABLE "linguistics"."syntactic_roles"  WITH CHECK ADD  CONSTRAINT "fk_syntacticroles_texts" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."syntactic_roles" CHECK CONSTRAINT "fk_syntacticroles_texts"

ALTER TABLE "linguistics"."syntactic_roles"  WITH CHECK ADD  CONSTRAINT "fk_syntacticroles_tokens" FOREIGN KEY("token_id")

REFERENCES "linguistics"."tokens" ("token_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."syntactic_roles" CHECK CONSTRAINT "fk_syntacticroles_tokens"

ALTER TABLE "linguistics"."tokens"  WITH CHECK ADD  CONSTRAINT "fk_tokens_partofspeech" FOREIGN KEY("part_of_speech_id")

REFERENCES "lookups"."part_of_speech" ("part_of_speech_id")

ALTER TABLE "linguistics"."tokens" CHECK CONSTRAINT "fk_tokens_partofspeech"

ALTER TABLE "linguistics"."tokens"  WITH CHECK ADD  CONSTRAINT "fk_tokens_sentences" FOREIGN KEY("sentence_id")

REFERENCES "linguistics"."sentences" ("sentence_id")

ALTER TABLE "linguistics"."tokens" CHECK CONSTRAINT "fk_tokens_sentences"

ALTER TABLE "linguistics"."tokens"  WITH CHECK ADD  CONSTRAINT "fk_tokens_text" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ALTER TABLE "linguistics"."tokens" CHECK CONSTRAINT "fk_tokens_text"

ALTER TABLE "linguistics"."transformations"  WITH CHECK ADD  CONSTRAINT "fk_transformations_sentences" FOREIGN KEY("sentence_id")

REFERENCES "linguistics"."sentences" ("sentence_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."transformations" CHECK CONSTRAINT "fk_transformations_sentences"

ALTER TABLE "linguistics"."transformations"  WITH CHECK ADD  CONSTRAINT "fk_transformations_texts" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."transformations" CHECK CONSTRAINT "fk_transformations_texts"

ALTER TABLE "linguistics"."word_senses"  WITH CHECK ADD  CONSTRAINT "fk_wordsenses_texts" FOREIGN KEY("text_id")

REFERENCES "documents"."texts" ("text_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."word_senses" CHECK CONSTRAINT "fk_wordsenses_texts"

ALTER TABLE "linguistics"."word_senses"  WITH CHECK ADD  CONSTRAINT "fk_wordsenses_tokens" FOREIGN KEY("token_id")

REFERENCES "linguistics"."tokens" ("token_id")

ON DELETE CASCADE

ALTER TABLE "linguistics"."word_senses" CHECK CONSTRAINT "fk_wordsenses_tokens"

ALTER TABLE "lookups"."genders"  WITH CHECK ADD  CONSTRAINT "fk_genders_languages" FOREIGN KEY("language_id")

REFERENCES "lookups"."languages" ("language_id")

ALTER TABLE "lookups"."genders" CHECK CONSTRAINT "fk_genders_languages"

ALTER TABLE "part_of_speech"."key_phrases"  WITH CHECK ADD  CONSTRAINT "fk_keyphrases_documents" FOREIGN KEY("document_id")

REFERENCES "documents"."documents" ("document_id")

ON DELETE CASCADE

ALTER TABLE "part_of_speech"."key_phrases" CHECK CONSTRAINT "fk_keyphrases_documents"

ALTER TABLE "part_of_speech"."key_phrases"  WITH CHECK ADD  CONSTRAINT "ck_keyphrases_culturalspecificity" CHECK  (("cultural_specificity" IS NULL OR "cultural_specificity">=(0.0) AND "cultural_specificity"<=(1.0)))

ALTER TABLE "part_of_speech"."key_phrases" CHECK CONSTRAINT "ck_keyphrases_culturalspecificity"

ALTER TABLE "part_of_speech"."key_phrases"  WITH CHECK ADD  CONSTRAINT "ck_keyphrases_frequencyscore" CHECK  (("frequency_score" IS NULL OR "frequency_score">=(0.0) AND "frequency_score"<=(1.0)))

ALTER TABLE "part_of_speech"."key_phrases" CHECK CONSTRAINT "ck_keyphrases_frequencyscore"

ALTER TABLE "part_of_speech"."key_phrases"  WITH CHECK ADD  CONSTRAINT "ck_keyphrases_phrasetype" CHECK  (("phrase_type" IS NULL OR ("phrase_type"='phrasal_verb' OR "phrase_type"='multi_word_expression' OR "phrase_type"='fixed_expression' OR "phrase_type"='compound_term' OR "phrase_type"='collocation' OR "phrase_type"='idiom')))

ALTER TABLE "part_of_speech"."key_phrases" CHECK CONSTRAINT "ck_keyphrases_phrasetype"

ALTER TABLE "part_of_speech"."key_phrases"  WITH CHECK ADD  CONSTRAINT "ck_keyphrases_registerlevel" CHECK  (("register_level" IS NULL OR ("register_level"='medical' OR "register_level"='legal' OR "register_level"='bureaucratic' OR "register_level"='literary' OR "register_level"='neutral' OR "register_level"='technical' OR "register_level"='colloquial' OR "register_level"='academic' OR "register_level"='informal' OR "register_level"='formal')))

ALTER TABLE "part_of_speech"."key_phrases" CHECK CONSTRAINT "ck_keyphrases_registerlevel"

ALTER TABLE "part_of_speech"."key_phrases"  WITH CHECK ADD  CONSTRAINT "ck_keyphrases_semantictransparency" CHECK  (("semantic_transparency" IS NULL OR "semantic_transparency">=(0.0) AND "semantic_transparency"<=(1.0)))

ALTER TABLE "part_of_speech"."key_phrases" CHECK CONSTRAINT "ck_keyphrases_semantictransparency"

-- Object:  StoredProcedure "documents"."delete_document"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE PROCEDURE "documents"."delete_document"

    @doc_id UUID

AS

BEGIN

    SET NOCOUNT ON;

    SET XACT_ABORT ON;

    BEGIN TRY

        BEGIN TRANSACTION;

        -- Delete all texts associated with the document's versions

        DELETE t

        FROM documents.texts t

        INNER JOIN documents.versions v ON t.text_id = v.text_id

        WHERE v.document_id = @doc_id;

        -- Delete all versions for the document

        DELETE FROM documents.versions

        WHERE document_id = @doc_id;

        -- Delete the document itself

        DELETE FROM documents.documents

        WHERE document_id = @doc_id;

        COMMIT TRANSACTION;

    END TRY

    BEGIN CATCH

        IF @@TRANCOUNT > 0

            ROLLBACK TRANSACTION;

        DECLARE @ErrorMessage VARCHAR(4000);

        DECLARE @ErrorSeverity INT;

        DECLARE @ErrorState INT;

        SELECT

            @ErrorMessage = ERROR_MESSAGE(),

            @ErrorSeverity = ERROR_SEVERITY(),

            @ErrorState = ERROR_STATE();

        RAISERROR (@ErrorMessage, @ErrorSeverity, @ErrorState);

    END CATCH

    SET NOCOUNT OFF;

END

-- Object:  StoredProcedure "documents"."delete_document_cascade"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE PROCEDURE "documents"."delete_document_cascade"

    @DocumentId UUID,

    @DeletedRowsCount INT OUTPUT,

    @DeletedTablesInfo TEXT OUTPUT,

    @DryRun BOOLEAN = 0

AS

BEGIN

    SET NOCOUNT ON;

    SET XACT_ABORT ON;



    DECLARE @RowsDeleted TABLE (

        TableName VARCHAR(100),

        DeletedRows INT,

        DeletionOrder INT

    );



    DECLARE @TotalRows INT = 0;

    DECLARE @CurrentRows INT;

    DECLARE @DocumentIdString VARCHAR(36) = CAST(@DocumentId AS VARCHAR(36));



    BEGIN TRY

        BEGIN TRANSACTION;



        -- Validate document exists

        IF NOT EXISTS (SELECT 1 FROM "documents"."documents" WHERE "document_id" = @DocumentId)

        BEGIN

            RAISERROR('Document with ID %s does not exist', 16, 1, @DocumentIdString);

            RETURN;

        END



        PRINT 'Starting deletion process for document: ' + @DocumentIdString;

        IF @DryRun = 1

        BEGIN

            PRINT '*** DRY RUN MODE - No actual deletions will occur ***';

        END



        -- Delete in correct FK dependency order

        -- Only including tables that actually exist based on EF configuration



        -- === LINGUISTIC ANALYSIS TABLES (depend on tokens) ===



        -- 1. Inflections (depend on lemmas)

        IF @DryRun = 0

            DELETE FROM "linguistics"."inflections"

            WHERE "lemma_id" IN (

                SELECT l."lemma_id" FROM "linguistics"."lemmas" l

                WHERE l."text_id" IN (

                    SELECT DISTINCT v."text_id" FROM "documents"."versions" v

                    WHERE v."document_id" = @DocumentId

                )

            );

        ELSE

            SELECT @CurrentRows = COUNT(*) FROM "linguistics"."inflections"

            WHERE "lemma_id" IN (

                SELECT l."lemma_id" FROM "linguistics"."lemmas" l

                WHERE l."text_id" IN (

                    SELECT DISTINCT v."text_id" FROM "documents"."versions" v

                    WHERE v."document_id" = @DocumentId

                )

            );



        SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

        INSERT INTO @RowsDeleted VALUES ('linguistics.inflections', @CurrentRows, 1);

        SET @TotalRows += @CurrentRows;

        PRINT 'Inflections: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';



        -- 2. Tokens (depend on sentences) - MUST be before sentences

        IF @DryRun = 0

            DELETE FROM "linguistics"."tokens"

            WHERE "sentence_id" IN (

                SELECT s."sentence_id" FROM "linguistics"."sentences" s

                INNER JOIN "documents"."versions" v ON s."document_version_id" = v."version_id"

                WHERE v."document_id" = @DocumentId

            );

        ELSE

            SELECT @CurrentRows = COUNT(*) FROM "linguistics"."tokens"

            WHERE "sentence_id" IN (

                SELECT s."sentence_id" FROM "linguistics"."sentences" s

                INNER JOIN "documents"."versions" v ON s."document_version_id" = v."version_id"

                WHERE v."document_id" = @DocumentId

            );



        SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

        INSERT INTO @RowsDeleted VALUES ('linguistics.tokens', @CurrentRows, 2);

        SET @TotalRows += @CurrentRows;

        PRINT 'Tokens: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';



        -- 3. Lemmas (reference text_id)

        IF @DryRun = 0

            DELETE FROM "linguistics"."lemmas"

            WHERE "text_id" IN (

                SELECT DISTINCT v."text_id" FROM "documents"."versions" v

                WHERE v."document_id" = @DocumentId

            );

        ELSE

            SELECT @CurrentRows = COUNT(*) FROM "linguistics"."lemmas"

            WHERE "text_id" IN (

                SELECT DISTINCT v."text_id" FROM "documents"."versions" v

                WHERE v."document_id" = @DocumentId

            );



        SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

        INSERT INTO @RowsDeleted VALUES ('linguistics.lemmas', @CurrentRows, 3);

        SET @TotalRows += @CurrentRows;

        PRINT 'Lemmas: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';



        -- 4. Sentences

        IF @DryRun = 0

            DELETE FROM "linguistics"."sentences"

            WHERE "document_version_id" IN (

                SELECT v."version_id" FROM "documents"."versions" v

                WHERE v."document_id" = @DocumentId

            );

        ELSE

            SELECT @CurrentRows = COUNT(*) FROM "linguistics"."sentences"

            WHERE "document_version_id" IN (

                SELECT v."version_id" FROM "documents"."versions" v

                WHERE v."document_id" = @DocumentId

            );



        SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

        INSERT INTO @RowsDeleted VALUES ('linguistics.sentences', @CurrentRows, 4);

        SET @TotalRows += @CurrentRows;

        PRINT 'Sentences: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';



        -- 5. Document Analysis

        IF @DryRun = 0

            DELETE FROM "linguistics"."document_analysis" WHERE "document_id" = @DocumentId;

        ELSE

            SELECT @CurrentRows = COUNT(*) FROM "linguistics"."document_analysis" WHERE "document_id" = @DocumentId;



        SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

        INSERT INTO @RowsDeleted VALUES ('linguistics.document_analysis', @CurrentRows, 5);

        SET @TotalRows += @CurrentRows;

        PRINT 'Document analysis: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';



        -- === TRANSLATION DATA ===



        -- 6. Translations (references text through foreign keys)

        --IF @DryRun = 0

        --    DELETE FROM "dbo"."translations"

        --    WHERE "source_text_id" IN (

        --        SELECT DISTINCT v."text_id" FROM "documents"."versions" v

        --        WHERE v."document_id" = @DocumentId

        --    ) OR "translated_text_id" IN (

        --        SELECT DISTINCT v."text_id" FROM "documents"."versions" v

        --        WHERE v."document_id" = @DocumentId

        --    );

        --ELSE

        --    SELECT @CurrentRows = COUNT(*) FROM "dbo"."translations"

        --    WHERE "source_text_id" IN (

        --        SELECT DISTINCT v."text_id" FROM "documents"."versions" v

        --        WHERE v."document_id" = @DocumentId

        --    ) OR "translated_text_id" IN (

        --        SELECT DISTINCT v."text_id" FROM "documents"."versions" v

        --        WHERE v."document_id" = @DocumentId

        --    );



        SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

        INSERT INTO @RowsDeleted VALUES ('dbo.translations', @CurrentRows, 6);

        SET @TotalRows += @CurrentRows;

        PRINT 'Translations: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';



        -- 7. Translated Documents (if exists)

        IF EXISTS (SELECT 1 FROM INFORMATION_SCHEMA.TABLES WHERE TABLE_SCHEMA = 'documents' AND TABLE_NAME = 'translated')

        BEGIN

            IF @DryRun = 0

                DELETE FROM "documents"."translated" WHERE "document_id" = @DocumentId;

            ELSE

                SELECT @CurrentRows = COUNT(*) FROM "documents"."translated" WHERE "document_id" = @DocumentId;



            SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

            INSERT INTO @RowsDeleted VALUES ('documents.translated', @CurrentRows, 7);

            SET @TotalRows += @CurrentRows;

            PRINT 'Translated documents: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';

        END



        -- 8. Document Languages (if exists)

        IF EXISTS (SELECT 1 FROM INFORMATION_SCHEMA.TABLES WHERE TABLE_SCHEMA = 'dbo' AND TABLE_NAME = 'document_languages')

        BEGIN

            IF @DryRun = 0

                DELETE FROM "dbo"."document_languages" WHERE "document_id" = @DocumentId;

            ELSE

                SELECT @CurrentRows = COUNT(*) FROM "dbo"."document_languages" WHERE "document_id" = @DocumentId;



            SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

            INSERT INTO @RowsDeleted VALUES ('dbo.document_languages', @CurrentRows, 8);

            SET @TotalRows += @CurrentRows;

            PRINT 'Document languages: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';

        END



        -- === DOCUMENT STRUCTURE ===



        -- 9. Document Versions

        IF @DryRun = 0

            DELETE FROM "documents"."versions" WHERE "document_id" = @DocumentId;

        ELSE

            SELECT @CurrentRows = COUNT(*) FROM "documents"."versions" WHERE "document_id" = @DocumentId;



        SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

        INSERT INTO @RowsDeleted VALUES ('documents.versions', @CurrentRows, 9);

        SET @TotalRows += @CurrentRows;

        PRINT 'Document versions: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';



        -- 10. Orphaned Texts (only delete texts that are no longer referenced)

        IF @DryRun = 0

            DELETE FROM "documents"."texts"

            WHERE "text_id" IN (

                SELECT DISTINCT v."text_id" FROM "documents"."versions" v

                WHERE v."document_id" = @DocumentId

            )

            AND NOT EXISTS (

                SELECT 1 FROM "documents"."versions" v2

                WHERE v2."text_id" = "documents"."texts"."text_id"

            );

        ELSE

            SELECT @CurrentRows = COUNT(*) FROM "documents"."texts"

            WHERE "text_id" IN (

                SELECT DISTINCT v."text_id" FROM "documents"."versions" v

                WHERE v."document_id" = @DocumentId

            )

            AND NOT EXISTS (

                SELECT 1 FROM "documents"."versions" v2

                WHERE v2."text_id" = "documents"."texts"."text_id"

            );



        SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

        INSERT INTO @RowsDeleted VALUES ('documents.texts', @CurrentRows, 10);

        SET @TotalRows += @CurrentRows;

        PRINT 'Orphaned texts: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';



        -- 11. Finally, delete the document itself

        IF @DryRun = 0

            DELETE FROM "documents"."documents" WHERE "document_id" = @DocumentId;

        ELSE

            SELECT @CurrentRows = COUNT(*) FROM "documents"."documents" WHERE "document_id" = @DocumentId;



        SET @CurrentRows = COALESCE(@@ROWCOUNT, COALESCE(@CurrentRows, 0));

        INSERT INTO @RowsDeleted VALUES ('documents.documents', @CurrentRows, 11);

        SET @TotalRows += @CurrentRows;

        PRINT 'Document: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';



        -- Prepare output summary

        SET @DeletedRowsCount = @TotalRows;



        SELECT @DeletedTablesInfo = STRING_AGG(

            CONCAT(TableName, ': ', DeletedRows, ' rows'),

            '; '

        ) WITHIN GROUP (ORDER BY DeletionOrder)

        FROM @RowsDeleted

        WHERE DeletedRows > 0;



        IF @DryRun = 1

        BEGIN

            PRINT '*** DRY RUN COMPLETED - Rolling back transaction ***';

            ROLLBACK TRANSACTION;

        END

        ELSE

        BEGIN

            COMMIT TRANSACTION;

            PRINT 'Transaction committed successfully';

        END



        -- Return detailed summary of deletions

        SELECT

            ROW_NUMBER() OVER (ORDER BY DeletionOrder) as "order",

            TableName,

            DeletedRows,

            CASE

                WHEN DeletedRows = 0 THEN 'No data found'

                WHEN DeletedRows = 1 THEN '1 row ' + CASE WHEN @DryRun = 1 THEN 'would be deleted' ELSE 'deleted' END

                ELSE CONCAT(DeletedRows, ' rows ', CASE WHEN @DryRun = 1 THEN 'would be deleted' ELSE 'deleted' END)

            END AS Status

        FROM @RowsDeleted

        ORDER BY DeletionOrder;



        PRINT 'Total rows affected: ' + CAST(@TotalRows AS VARCHAR(10));

        IF @DryRun = 1

            PRINT 'No actual changes made - this was a dry run';



    END TRY

    BEGIN CATCH

        ROLLBACK TRANSACTION;



        DECLARE @ErrorMessage VARCHAR(4000) = ERROR_MESSAGE();

        DECLARE @ErrorSeverity INT = ERROR_SEVERITY();

        DECLARE @ErrorState INT = ERROR_STATE();

        DECLARE @ErrorLine INT = ERROR_LINE();



        PRINT 'Error occurred at line: ' + CAST(@ErrorLine AS VARCHAR(10));

        RAISERROR(@ErrorMessage, @ErrorSeverity, @ErrorState);

    END CATCH

END;

-- Object:  StoredProcedure "documents"."get_document_version_graph"    Script Date: 8/20/2025 9:01:03 PM *****

CREATE PROCEDURE "documents"."get_document_version_graph"

    @doc_id UUID

AS

BEGIN

    SET NOCOUNT ON;

    WITH VersionTree AS (

        -- Anchor: root versions (no parent)

        SELECT

            txt.content,

            txt.language_id,

            v.version_id,

            v.parent_version_id,

            1 AS depth,

            CAST(v.version_id AS TEXT) AS path

        FROM documents.versions v

        INNER JOIN documents.texts txt ON v.text_id = txt.text_id

        WHERE v.document_id = @doc_id

          AND v.parent_version_id IS NULL

        UNION ALL

        -- Recursive: child versions

        SELECT

            txt.content,

            txt.language_id,

            v.version_id,

            v.parent_version_id,

            vt.depth + 1,

            vt.path + '>' + CAST(v.version_id AS TEXT)

        FROM documents.versions v

        INNER JOIN documents.texts txt ON v.text_id = txt.text_id

        INNER JOIN VersionTree vt ON v.parent_version_id = vt.version_id

        WHERE v.document_id = @doc_id

    )

    SELECT

        content,

        --language_id,

        --version_id,

        --parent_version_id,

        CASE

            WHEN depth = 1 THEN 'Original Document'

            WHEN depth = 2 THEN 'Translated Document'

            WHEN depth = 3 THEN 'Parsed Document - JSON'

            ELSE 'Annotation ' + CAST(depth - 3 AS VARCHAR)

        END AS path_label

    FROM VersionTree

    ORDER BY path;

END

-- Object:  StoredProcedure "documents"."single_delete_document"    Script Date: 8/20/2025 9:01:03 PM *****

-- =============================================

-- Author:      Jeremy Carroll

-- Create date: 2025-08-15

-- Description: Deletes a single document only from  the table documents.documents

-- Parameters:

--   @doc_id - The unique identifier (GUID) for the document to be deleted.

-- =============================================

CREATE   PROCEDURE "documents"."single_delete_document"

    @doc_id UUID

AS

BEGIN

    -- SET NOCOUNT ON prevents the sending of DONE_IN_PROC messages for each statement

    -- in a stored procedure. This reduces network traffic.

    SET NOCOUNT ON;

    -- XACT_ABORT ON specifies that if a Transact-SQL statement raises a run-time error,

    -- the entire transaction is terminated and rolled back.

    SET XACT_ABORT ON;

    -- Begin the transaction. If any part fails, the whole operation will be rolled back.

    BEGIN TRY

        BEGIN TRANSACTION;

        DELETE FROM documents.documents

        WHERE document_id = @doc_id;

        -- If all delete statements were successful, commit the transaction.

        COMMIT TRANSACTION;

    END TRY

    BEGIN CATCH

        -- If an error occurs at any point in the TRY block,

        -- check if there is an open transaction.

        IF @@TRANCOUNT > 0

        BEGIN

            -- Roll back the transaction to undo any changes.

            ROLLBACK TRANSACTION;

        END

        -- Capture the error details from the system functions.

        DECLARE @ErrorMessage VARCHAR(4000);

        DECLARE @ErrorSeverity INT;

        DECLARE @ErrorState INT;

        SELECT

            @ErrorMessage = ERROR_MESSAGE(),

            @ErrorSeverity = ERROR_SEVERITY(),

            @ErrorState = ERROR_STATE();

        -- Re-throw the original error to the calling application

        -- using the older RAISERROR statement for compatibility.

        RAISERROR (@ErrorMessage, @ErrorSeverity, @ErrorState);

    END CATCH

    -- Re-enable the count messages.

    SET NOCOUNT OFF;

END

-- Object:  StoredProcedure "documents"."single_delete_text"    Script Date: 8/20/2025 9:01:03 PM *****

-- =============================================

-- Author:      Jeremy Carroll

-- Create date: 2025-08-15

-- Description: Deletes a single text only from  the table documents.texts

-- Parameters:

--   @doc_id - The unique identifier (GUID) for the document to be deleted.

-- =============================================

CREATE   PROCEDURE "documents"."single_delete_text"

    @text_id UUID

AS

BEGIN

    -- SET NOCOUNT ON prevents the sending of DONE_IN_PROC messages for each statement

    -- in a stored procedure. This reduces network traffic.

    SET NOCOUNT ON;

    -- XACT_ABORT ON specifies that if a Transact-SQL statement raises a run-time error,

    -- the entire transaction is terminated and rolled back.

    SET XACT_ABORT ON;

    -- Begin the transaction. If any part fails, the whole operation will be rolled back.

    BEGIN TRY

        BEGIN TRANSACTION;

        DELETE FROM documents.texts

        WHERE text_id = @text_id;

        -- If all delete statements were successful, commit the transaction.

        COMMIT TRANSACTION;

    END TRY

    BEGIN CATCH

        -- If an error occurs at any point in the TRY block,

        -- check if there is an open transaction.

        IF @@TRANCOUNT > 0

        BEGIN

            -- Roll back the transaction to undo any changes.

            ROLLBACK TRANSACTION;

        END

        -- Capture the error details from the system functions.

        DECLARE @ErrorMessage VARCHAR(4000);

        DECLARE @ErrorSeverity INT;

        DECLARE @ErrorState INT;

        SELECT

            @ErrorMessage = ERROR_MESSAGE(),

            @ErrorSeverity = ERROR_SEVERITY(),

            @ErrorState = ERROR_STATE();

        -- Re-throw the original error to the calling application

        -- using the older RAISERROR statement for compatibility.

        RAISERROR (@ErrorMessage, @ErrorSeverity, @ErrorState);

    END CATCH

    -- Re-enable the count messages.

    SET NOCOUNT OFF;

END
