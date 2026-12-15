USE [master];
GO

CREATE DATABASE llangwire;
GO

USE llangwire;
GO
/****** Object:  Schema [documents]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE SCHEMA [documents]
GO
/****** Object:  Schema [learning]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE SCHEMA [learning]
GO
/****** Object:  Schema [linguistics]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE SCHEMA [linguistics]
GO
/****** Object:  Schema [lookups]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE SCHEMA [lookups]
GO
/****** Object:  Schema [part_of_speech]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE SCHEMA [part_of_speech]
GO
/****** Object:  Schema [research]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE SCHEMA [research]
GO
/****** Object:  Table [part_of_speech].[key_phrases]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [part_of_speech].[key_phrases](
	[key_phrase_id] [uniqueidentifier] NOT NULL,
	[document_id] [uniqueidentifier] NOT NULL,
	[original_phrase] [nvarchar](500) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[translation] [nvarchar](500) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[context_description] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[usage_description] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[position_start] [int] NULL,
	[position_end] [int] NULL,
	[phrase_type] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[syntactic_pattern] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[semantic_transparency] [decimal](3, 2) NULL,
	[frequency_score] [decimal](3, 2) NULL,
	[register_level] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[cultural_specificity] [decimal](3, 2) NULL,
	[created_at_utc] [datetime2](7) NOT NULL,
	[updated_at_utc] [datetime2](7) NULL,
PRIMARY KEY CLUSTERED 
(
	[key_phrase_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  View [part_of_speech].[vw_key_phrases_analysis]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO

-- Create view for enhanced key phrase analysis
CREATE VIEW [part_of_speech].[vw_key_phrases_analysis] AS
SELECT 
    kp.[key_phrase_id],
    kp.[document_id],
    kp.[original_phrase],
    kp.[translation],
    kp.[phrase_type],
    kp.[syntactic_pattern],
    kp.[semantic_transparency],
    kp.[frequency_score],
    kp.[register_level],
    kp.[cultural_specificity],
    kp.[context_description],
    kp.[usage_description],
    -- Computed analysis columns
    CASE 
        WHEN kp.[semantic_transparency] >= 0.7 THEN 'Transparent'
        WHEN kp.[semantic_transparency] <= 0.3 THEN 'Opaque'
        ELSE 'Semi-transparent'
    END AS [transparency_category],
    
    CASE 
        WHEN kp.[frequency_score] >= 0.7 THEN 'High'
        WHEN kp.[frequency_score] >= 0.4 THEN 'Medium'
        ELSE 'Low'
    END AS [frequency_category],
    
    CASE 
        WHEN kp.[cultural_specificity] >= 0.7 THEN 'Culture-specific'
        WHEN kp.[cultural_specificity] <= 0.3 THEN 'Universal'
        ELSE 'Moderately culture-bound'
    END AS [cultural_category],
    
    -- Text span length
    CASE 
        WHEN kp.[position_start] IS NOT NULL AND kp.[position_end] IS NOT NULL 
        THEN kp.[position_end] - kp.[position_start]
        ELSE LEN(kp.[original_phrase])
    END AS [phrase_length],
    
    kp.[created_at_utc],
    kp.[updated_at_utc]
FROM [part_of_speech].[key_phrases] kp;

GO
/****** Object:  Table [documents].[documents]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [documents].[documents](
	[document_id] [uniqueidentifier] NOT NULL,
	[created_date_utc] [datetime2](7) NOT NULL,
	[parsed_date_utc] [datetime2](7) NULL,
	[parsed_json_date_utc] [datetime2](7) NULL,
PRIMARY KEY CLUSTERED 
(
	[document_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [documents].[texts]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [documents].[texts](
	[text_id] [uniqueidentifier] NOT NULL,
	[content] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[content_hash] [nvarchar](64) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[word_count] [int] NOT NULL,
	[character_count] [int] NOT NULL,
	[created_at_utc] [datetime2](7) NOT NULL,
	[language_id] [uniqueidentifier] NOT NULL,
PRIMARY KEY CLUSTERED 
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [documents].[versions]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [documents].[versions](
	[version_id] [uniqueidentifier] NOT NULL,
	[document_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[language_id] [uniqueidentifier] NOT NULL,
	[created_date_utc] [datetime2](7) NOT NULL,
	[parent_version_id] [uniqueidentifier] NULL,
PRIMARY KEY CLUSTERED 
(
	[version_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [linguistics].[compound_words]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[compound_words](
	[compound_id] [uniqueidentifier] NOT NULL,
	[token_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[compound_type] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[head_morpheme] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[modifier_morphemes] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[semantic_relationship] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[compositionality_score] [decimal](3, 2) NULL,
	[productivity_score] [decimal](3, 2) NULL,
	[formation_pattern] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
PRIMARY KEY CLUSTERED 
(
	[compound_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [linguistics].[coreference_chains]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[coreference_chains](
	[chain_id] [uniqueidentifier] NOT NULL,
	[document_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[entity_type] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[canonical_form] [nvarchar](200) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[salience_score] [decimal](3, 2) NULL,
	[first_mention_position] [int] NULL,
	[last_mention_position] [int] NULL,
PRIMARY KEY CLUSTERED 
(
	[chain_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [linguistics].[coreference_mentions]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[coreference_mentions](
	[mention_id] [uniqueidentifier] NOT NULL,
	[chain_id] [uniqueidentifier] NOT NULL,
	[token_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[mention_text] [nvarchar](200) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[mention_type] [nvarchar](30) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[position_start] [int] NOT NULL,
	[position_end] [int] NOT NULL,
	[is_canonical] [bit] NULL,
	[accessibility_level] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
PRIMARY KEY CLUSTERED 
(
	[mention_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [linguistics].[document_analysis]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[document_analysis](
	[analysis_id] [uniqueidentifier] NOT NULL,
	[document_id] [uniqueidentifier] NOT NULL,
	[primary_language] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[difficulty_level] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[text_type] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[register] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[topics] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[sentiment_overall] [decimal](3, 2) NULL,
	[complexity_score] [decimal](3, 2) NULL,
	[readability_score] [decimal](3, 2) NULL,
	[analysis_metadata] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[created_at_utc] [datetime2](7) NOT NULL,
	[text_id] [uniqueidentifier] NULL,
 CONSTRAINT [PK_document_analysis] PRIMARY KEY CLUSTERED 
(
	[analysis_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [linguistics].[inflections]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[inflections](
	[inflection_id] [uniqueidentifier] NOT NULL,
	[lemma_id] [uniqueidentifier] NOT NULL,
	[surface] [nvarchar](256) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[phonetic_ipa] [nvarchar](128) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_case] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_number] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_gender] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_person] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_tense] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_aspect] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_mood] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_voice] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_degree] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_animacy] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[feature_polarity] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[reflexive] [bit] NOT NULL,
	[created_utc] [datetime2](3) NOT NULL,
	[text_id] [uniqueidentifier] NULL,
 CONSTRAINT [PK_Inflections] PRIMARY KEY CLUSTERED 
(
	[inflection_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [linguistics].[lemmas]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[lemmas](
	[lemma_id] [uniqueidentifier] NOT NULL,
	[citation_form] [nvarchar](256) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[part_of_speech_id] [int] NOT NULL,
	[language_id] [uniqueidentifier] NOT NULL,
	[gender_code] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[animacy_code] [nvarchar](16) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[is_reflexive_paradigm] [bit] NOT NULL,
	[created_utc] [datetime2](3) NOT NULL,
	[text_id] [uniqueidentifier] NULL,
 CONSTRAINT [PK__lemmas] PRIMARY KEY CLUSTERED 
(
	[lemma_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [linguistics].[morphemes]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[morphemes](
	[morpheme_id] [uniqueidentifier] NOT NULL,
	[token_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[morpheme_text] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[morpheme_type] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[morphology_type] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[position_start] [int] NOT NULL,
	[position_end] [int] NOT NULL,
	[semantic_contribution] [nvarchar](500) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[productivity_score] [decimal](3, 2) NULL,
	[allomorph_variants] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[created_at_utc] [datetime2](7) NOT NULL,
PRIMARY KEY CLUSTERED 
(
	[morpheme_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [linguistics].[named_entity_relations]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[named_entity_relations](
	[relation_id] [uniqueidentifier] NOT NULL,
	[entity1_id] [uniqueidentifier] NOT NULL,
	[entity2_id] [uniqueidentifier] NOT NULL,
	[relation_type] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[confidence_score] [decimal](3, 2) NULL,
	[temporal_scope] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[source_span] [nvarchar](200) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
PRIMARY KEY CLUSTERED 
(
	[relation_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [linguistics].[parse_tree_nodes]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[parse_tree_nodes](
	[node_id] [uniqueidentifier] NOT NULL,
	[sentence_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[parent_node_id] [uniqueidentifier] NULL,
	[node_label] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[node_type] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[span_start] [int] NOT NULL,
	[span_end] [int] NOT NULL,
	[head_token_id] [uniqueidentifier] NULL,
	[syntactic_features] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[confidence_score] [decimal](3, 2) NULL,
PRIMARY KEY CLUSTERED 
(
	[node_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [linguistics].[semantic_roles]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[semantic_roles](
	[semantic_role_id] [uniqueidentifier] NOT NULL,
	[token_id] [uniqueidentifier] NOT NULL,
	[predicate_token_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[role_type] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[animacy] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[volitionality] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[thematic_hierarchy_rank] [int] NULL,
	[case_realization] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[semantic_features] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
PRIMARY KEY CLUSTERED 
(
	[semantic_role_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [linguistics].[semantic_similarity]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[semantic_similarity](
	[similarity_id] [uniqueidentifier] NOT NULL,
	[token1_id] [uniqueidentifier] NOT NULL,
	[token2_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[similarity_type] [nvarchar](30) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[similarity_score] [decimal](3, 2) NOT NULL,
	[calculation_method] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[shared_features] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
PRIMARY KEY CLUSTERED 
(
	[similarity_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [linguistics].[sentences]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[sentences](
	[sentence_id] [uniqueidentifier] NOT NULL,
	[document_version_id] [uniqueidentifier] NOT NULL,
	[order_index] [int] NOT NULL,
	[span_start] [int] NOT NULL,
	[span_length] [int] NOT NULL,
	[text_id] [uniqueidentifier] NULL,
PRIMARY KEY CLUSTERED 
(
	[sentence_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [linguistics].[syntactic_roles]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[syntactic_roles](
	[role_id] [uniqueidentifier] NOT NULL,
	[token_id] [uniqueidentifier] NOT NULL,
	[sentence_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[grammatical_role] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[semantic_role] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[syntactic_position] [int] NULL,
	[case_marking] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[agreement_features] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[extraction_site] [bit] NULL,
	[filler_gap_relation] [uniqueidentifier] NULL,
PRIMARY KEY CLUSTERED 
(
	[role_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [linguistics].[tokens]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[tokens](
	[token_id] [uniqueidentifier] NOT NULL,
	[sentence_id] [uniqueidentifier] NOT NULL,
	[token_index] [int] NOT NULL,
	[part_of_speech_id] [int] NOT NULL,
	[surface] [nvarchar](256) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[normalized] [nvarchar](256) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[translation] [nvarchar](256) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[is_punctuation] [bit] NOT NULL,
	[is_whitespace] [bit] NOT NULL,
	[span_start] [int] NOT NULL,
	[span_length] [int] NOT NULL,
	[text_id] [uniqueidentifier] NULL,
PRIMARY KEY CLUSTERED 
(
	[token_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [linguistics].[transformations]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[transformations](
	[transformation_id] [uniqueidentifier] NOT NULL,
	[sentence_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[transformation_type] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[base_order] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[derived_order] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[trigger_elements] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[semantic_effect] [nvarchar](500) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[pragmatic_function] [nvarchar](200) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
PRIMARY KEY CLUSTERED 
(
	[transformation_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [linguistics].[word_senses]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [linguistics].[word_senses](
	[sense_id] [uniqueidentifier] NOT NULL,
	[token_id] [uniqueidentifier] NOT NULL,
	[text_id] [uniqueidentifier] NOT NULL,
	[sense_number] [int] NOT NULL,
	[definition] [nvarchar](1000) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[example_usage] [nvarchar](500) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[frequency_rank] [int] NULL,
	[semantic_domain] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[hypernyms] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[hyponyms] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[synonyms] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[antonyms] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[collocational_preferences] [nvarchar](max) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[register_restrictions] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[confidence_score] [decimal](3, 2) NULL,
PRIMARY KEY CLUSTERED 
(
	[sense_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA] TEXTIMAGE_ON [DATA]
GO
/****** Object:  Table [lookups].[genders]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [lookups].[genders](
	[gender_id] [uniqueidentifier] NOT NULL,
	[gender_code] [char](1) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[gender_name] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[language_id] [uniqueidentifier] NOT NULL,
PRIMARY KEY CLUSTERED 
(
	[gender_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [lookups].[language_models]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [lookups].[language_models](
	[model_id] [int] IDENTITY(1,1) NOT NULL,
	[ModelSeries] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[ApiModelName] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[Description] [nvarchar](255) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
PRIMARY KEY CLUSTERED 
(
	[model_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [lookups].[languages]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [lookups].[languages](
	[language_id] [uniqueidentifier] NOT NULL,
	[name] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[display_name] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[code] [int] NOT NULL,
	[iso_code] [nvarchar](10) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[is_active] [bit] NOT NULL,
	[created_at_utc] [datetime2](7) NOT NULL,
	[updated_at_utc] [datetime2](7) NULL,
PRIMARY KEY CLUSTERED 
(
	[language_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [lookups].[part_of_speech]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [lookups].[part_of_speech](
	[part_of_speech_id] [int] IDENTITY(1,1) NOT NULL,
	[name] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[abbreviation] [nvarchar](10) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[description] [nvarchar](255) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[is_content_word] [bit] NOT NULL,
	[is_function_word] [bit] NOT NULL,
PRIMARY KEY CLUSTERED 
(
	[part_of_speech_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [lookups].[tenses]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [lookups].[tenses](
	[tense_id] [int] IDENTITY(1,1) NOT NULL,
	[tense_name] [varchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
PRIMARY KEY CLUSTERED 
(
	[tense_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [lookups].[translation_styles]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [lookups].[translation_styles](
	[style_id] [int] IDENTITY(1,1) NOT NULL,
	[style_name] [nvarchar](50) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[description] [nvarchar](255) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[target_audience] [nvarchar](100) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[complexity_level] [nvarchar](20) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
	[example_context] [nvarchar](500) COLLATE SQL_Latin1_General_CP1_CI_AS NULL,
PRIMARY KEY CLUSTERED 
(
	[style_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
/****** Object:  Table [lookups].[ud_labels]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE TABLE [lookups].[ud_labels](
	[ud_label_id] [int] IDENTITY(1,1) NOT NULL,
	[code] [nvarchar](32) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
	[name] [nvarchar](64) COLLATE SQL_Latin1_General_CP1_CI_AS NOT NULL,
PRIMARY KEY CLUSTERED 
(
	[ud_label_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, IGNORE_DUP_KEY = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
) ON [DATA]
GO
INSERT [documents].[documents] ([document_id], [created_date_utc], [parsed_date_utc], [parsed_json_date_utc]) VALUES (N'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', CAST(N'2025-08-20T18:35:37.7982459' AS DateTime2), CAST(N'2025-08-20T18:38:03.6903271' AS DateTime2), NULL)
GO
INSERT [documents].[texts] ([text_id], [content], [content_hash], [word_count], [character_count], [created_at_utc], [language_id]) VALUES (N'e6f8442c-4b27-4d6b-8c0c-3cc85476ba54', N'## Academic Translation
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
- "захватывающе" (exciting) – conveys the thrill and potential risks associated with the adventure.', N'87c617daa462b683fe791cc89b183c6bd12e01c7c3a18bdd0b344c72e6740cbd', 443, 3076, CAST(N'2025-08-20T18:35:38.2179523' AS DateTime2), N'92412bc1-c4b1-4c0c-ae35-ee6918833400')
INSERT [documents].[texts] ([text_id], [content], [content_hash], [word_count], [character_count], [created_at_utc], [language_id]) VALUES (N'e0e61633-7146-4ccf-881e-69fa682b620b', N'English Text
The Quick Adventure
Oh! There are three brave explorers who quickly discovered an ancient map yesterday. They carefully examined it, but the mysterious symbols seemed foreign—like ancient hieroglyphs. "Wow!" exclaimed Sarah. The map showed $500 worth of treasure hidden somewhere. Because the weather was perfect, and since they had experience, the adventurers decided to search immediately. It was obviously dangerous, yet extremely exciting. The team prepared themselves well for this ad hoc expedition.', N'ac0b725ff5156063ee9b58c683b201733aee05e7d50369014bf562d8ed1f1cba', 75, 518, CAST(N'2025-08-20T18:35:38.0914306' AS DateTime2), N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
INSERT [documents].[texts] ([text_id], [content], [content_hash], [word_count], [character_count], [created_at_utc], [language_id]) VALUES (N'ce82ae4d-4519-4f2f-8e5a-a9aed2af67fa', N'{
  "DocumentAnalysis": {
    "Language": "Russian",
    "Difficulty": "Intermediate",
    "Topics": [
      "Exploration",
      "Adventure",
      "Treasure Hunting"
    ],
    "Register": "Mixed",
    "TextType": "Narrative",
    "SentimentOverall": 0.5,
    "ComplexityScore": 0.6,
    "ReadabilityScore": 0.7
  },
  "Paragraphs": [
    {
      "Id": "para-1",
      "Text": "Быстрая Приключение\nО, есть три смелых исследователя, которые вчера быстро обнаружили древнюю карту. Они тщательно изучили её, но таинственные символы казались незнакомыми — как древние иероглифы. \"Вау!\" — воскликнула Сара. Карта показывала сокровище стоимостью в 500 долларов, спрятанное где-то. Поскольку погода была идеальной, и поскольку у них был опыт, исследователи решили отправиться на поиски немедленно. Это было, безусловно, опасно, но чрезвычайно захватывающе. Команда хорошо подготовилась к этой экспедиции по случаю.",
      "Translation": "Fast Adventure\nOh, there are three brave explorers who quickly discovered an ancient map yesterday. They thoroughly studied it, but the mysterious symbols seemed unfamiliar — like ancient hieroglyphs. \"Wow!\" exclaimed Sarah. The map showed a treasure worth $500 hidden somewhere. Since the weather was perfect, and since they had experience, the explorers decided to go on a quest immediately. It was certainly dangerous, but extremely exciting. The team prepared well for this occasion''s expedition.",
      "Position": {
        "Start": 0,
        "End": 420
      },
      "Cohesion": [
        "pronouns",
        "conjunctions"
      ],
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
      "Cohesion": [
        "pronouns",
        "conjunctions"
      ],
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
      "Cohesion": [
        "pronouns",
        "conjunctions"
      ],
      "Topic": "Adventuring",
      "Index": 2
    }
  ],
  "Sentences": [
    {
      "Id": "sent-1",
      "ParagraphId": "para-1",
      "Text": "О, есть три смелых исследователя, которые вчера быстро обнаружили древнюю карту.",
      "Translation": "Oh, there are three brave explorers who quickly discovered an ancient map yesterday.",
      "Position": {
        "Start": 19,
        "End": 89
      },
      "SyntacticStructure": "SVO",
      "Sentiment": "neutral",
      "Complexity": "compound",
      "Dependencies": [
        {
          "Type": "subject",
          "Target": "word-2",
          "Direction": "dependent->head"
        },
        {
          "Type": "object",
          "Target": "word-6",
          "Direction": "dependent->head"
        }
      ],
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
      "Dependencies": [
        {
          "Type": "subject",
          "Target": "word-9",
          "Direction": "dependent->head"
        },
        {
          "Type": "conjunct",
          "Target": "word-13",
          "Direction": "head->dependent"
        }
      ],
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
      "Dependencies": [
        {
          "Type": "subject",
          "Target": "word-17",
          "Direction": "dependent->head"
        }
      ],
      "Index": 2
    }
  ],
  "Words": [
    {
      "Id": "word-1",
      "SentenceId": "sent-1",
      "Original": "О",
      "Lemma": "о",
      "Translation": "Oh",
      "PartOfSpeech": "Interjection",
      "Position": {
        "Start": 19,
        "End": 21,
        "InSentence": 0
      },
      "Morphology": {
        "Person": null,
        "Number": null,
        "Gender": null,
        "Case": null,
        "Tense": null,
        "Aspect": null,
        "Mood": null,
        "Voice": null,
        "Animacy": null,
        "Definiteness": null,
        "AdditionalFeatures": {}
      },
      "Phonetics": {
        "IPA": "/o/",
        "Stress": 1,
        "Syllables": ["o"],
        "PhoneticFeatures": {
          "voice": "voiced"
        }
      },
      "Semantics": {
        "WordSense": "exclamation",
        "SemanticField": "expressions",
        "Polysemy": ["exclamation"],
        "Synonyms": [],
        "Antonyms": [],
        "ConnotativeFeatures": ["neutral"]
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
        "Syllables": ["jest"],
        "PhoneticFeatures": {
          "voice": "voiced"
        }
      },
      "Semantics": {
        "WordSense": "exist",
        "SemanticField": "existence",
        "Polysemy": ["exist"],
        "Synonyms": [],
        "Antonyms": [],
        "ConnotativeFeatures": ["neutral"]
      },
      "Syntax": {
        "Role": "predicate",
        "Dependencies": [
          {
            "Type": "subject",
            "Target": "word-3",
            "Direction": "head->dependent"
          }
        ],
        "Government": [],
        "Valency": 1
      },
      "ConfidenceScore": 0.89
    }
  ],
  "Phrases": [
    {
      "Id": "phrase-1",
      "SentenceId": "sent-1",
      "Text": "три смелых исследователя",
      "Translation": "three brave explorers",
      "Type": "NounPhrase",
      "Position": {
        "Start": 27,
        "End": 52
      },
      "Function": "subject",
      "Components": ["word-3", "word-4", "word-5"]
    }
  ],
  "NamedEntities": [
    {
      "Text": "Сара",
      "Type": "PERSON",
      "Position": {
        "Start": 203,
        "End": 207
      },
      "Confidence": 0.95,
      "AdditionalInfo": {}
    }
  ],
  "Collocations": [
    {
      "Pattern": "смелые исследователи",
      "ExampleText": "три смелых исследователя",
      "Translation": "brave explorers",
      "Frequency": "medium",
      "Register": "neutral",
      "UsageNotes": "Common expression for adventurers"
    }
  ],
  "Errors": [],
  "StyleTranslations": [
    {
      "StyleName": "Natural",
      "TranslatedText": "естественный перевод",
      "QualityScore": 0.9,
      "StyleAdherence": 0.85,
      "Notes": "Conversational tone maintained"
    },
    {
      "StyleName": "Academic",
      "TranslatedText": "академический перевод",
      "QualityScore": 0.88,
      "StyleAdherence": 0.92,
      "Notes": "Formal scholarly register"
    },
    {
      "StyleName": "Literary",
      "TranslatedText": "литературный перевод",
      "QualityScore": 0.85,
      "StyleAdherence": 0.90,
      "Notes": "Artistic expression enhanced"
    },
    {
      "StyleName": "Technical",
      "TranslatedText": "технический перевод",
      "QualityScore": 0.92,
      "StyleAdherence": 0.95,
      "Notes": "Precise terminology used"
    },
    {
      "StyleName": "Colloquial",
      "TranslatedText": "разговорный перевод",
      "QualityScore": 0.82,
      "StyleAdherence": 0.88,
      "Notes": "Informal speech patterns"
    },
    {
      "StyleName": "Bureaucratic",
      "TranslatedText": "бюрократический перевод",
      "QualityScore": 0.89,
      "StyleAdherence": 0.93,
      "Notes": "Official administrative tone"
    },
    {
      "StyleName": "Journalistic",
      "TranslatedText": "журналистский перевод",
      "QualityScore": 0.87,
      "StyleAdherence": 0.91,
      "Notes": "Media reporting style"
    },
    {
      "StyleName": "Diplomatic",
      "TranslatedText": "дипломатический перевод",
      "QualityScore": 0.90,
      "StyleAdherence": 0.94,
      "Notes": "International relations formality"
    },
    {
      "StyleName": "Legal",
      "TranslatedText": "юридический перевод",
      "QualityScore": 0.93,
      "StyleAdherence": 0.96,
      "Notes": "Legal terminology precision"
    },
    {
      "StyleName": "Poetic",
      "TranslatedText": "поэтический перевод",
      "QualityScore": 0.80,
      "StyleAdherence": 0.85,
      "Notes": "Artistic meter and rhythm"
    }
  ]
}', N'606e436b49e72c1c921ebc9e8b10aa6456cfc5593ddfd931c4660cb36b5a37ec', 1129, 11382, CAST(N'2025-08-20T18:38:03.6478034' AS DateTime2), N'92412bc1-c4b1-4c0c-ae35-ee6918833400')
GO
INSERT [documents].[versions] ([version_id], [document_id], [text_id], [language_id], [created_date_utc], [parent_version_id]) VALUES (N'd73bee9c-5ce4-4062-9f2c-139a2e3b4240', N'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', N'ce82ae4d-4519-4f2f-8e5a-a9aed2af67fa', N'92412bc1-c4b1-4c0c-ae35-ee6918833400', CAST(N'2025-08-20T18:38:03.6713444' AS DateTime2), N'394731b7-11f5-4edc-b313-5e9cd43af1dd')
INSERT [documents].[versions] ([version_id], [document_id], [text_id], [language_id], [created_date_utc], [parent_version_id]) VALUES (N'394731b7-11f5-4edc-b313-5e9cd43af1dd', N'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', N'e6f8442c-4b27-4d6b-8c0c-3cc85476ba54', N'92412bc1-c4b1-4c0c-ae35-ee6918833400', CAST(N'2025-08-20T18:35:38.2228952' AS DateTime2), N'dd63f66e-7cf4-496d-a392-78eed5d9bf7a')
INSERT [documents].[versions] ([version_id], [document_id], [text_id], [language_id], [created_date_utc], [parent_version_id]) VALUES (N'dd63f66e-7cf4-496d-a392-78eed5d9bf7a', N'ef9c14ea-2c6e-42bc-b947-b281984ed6a5', N'e0e61633-7146-4ccf-881e-69fa682b620b', N'a31069b3-9e4d-4fcd-b636-bcbd41965767', CAST(N'2025-08-20T18:35:38.1554037' AS DateTime2), NULL)
GO
INSERT [linguistics].[inflections] ([inflection_id], [lemma_id], [surface], [phonetic_ipa], [feature_case], [feature_number], [feature_gender], [feature_person], [feature_tense], [feature_aspect], [feature_mood], [feature_voice], [feature_degree], [feature_animacy], [feature_polarity], [reflexive], [created_utc], [text_id]) VALUES (N'18e15818-01a4-45ea-8397-3acc37506f73', N'7df3b690-457e-4903-82ee-ff394cada1ed', N'Быстрое', N'/bɨˈstrojə/', N'NOM', N'SG', N'N', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'INAN', N'Aff', 0, CAST(N'2025-08-18T04:15:13.6000000' AS DateTime2), NULL)
INSERT [linguistics].[inflections] ([inflection_id], [lemma_id], [surface], [phonetic_ipa], [feature_case], [feature_number], [feature_gender], [feature_person], [feature_tense], [feature_aspect], [feature_mood], [feature_voice], [feature_degree], [feature_animacy], [feature_polarity], [reflexive], [created_utc], [text_id]) VALUES (N'3816e6b5-2f74-4e3b-b21f-7957d525f87a', N'05a0bb8d-fa0a-48d9-be93-dfb4406630db', N'О!', N'/o/', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'NA', N'Aff', 0, CAST(N'2025-08-18T04:02:48.1950000' AS DateTime2), NULL)
GO
INSERT [linguistics].[lemmas] ([lemma_id], [citation_form], [part_of_speech_id], [language_id], [gender_code], [animacy_code], [is_reflexive_paradigm], [created_utc], [text_id]) VALUES (N'85da9fb3-cf81-4f7f-bdb3-4314830d337d', N'ah', 10, N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'NA', N'NA', 0, CAST(N'2025-08-18T04:02:53.0430000' AS DateTime2), NULL)
INSERT [linguistics].[lemmas] ([lemma_id], [citation_form], [part_of_speech_id], [language_id], [gender_code], [animacy_code], [is_reflexive_paradigm], [created_utc], [text_id]) VALUES (N'399e2f7b-1988-403d-b957-8a7edb53360f', N'приключение', 1, N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'N', N'INAN', 0, CAST(N'2025-08-18T04:15:13.6640000' AS DateTime2), NULL)
INSERT [linguistics].[lemmas] ([lemma_id], [citation_form], [part_of_speech_id], [language_id], [gender_code], [animacy_code], [is_reflexive_paradigm], [created_utc], [text_id]) VALUES (N'05a0bb8d-fa0a-48d9-be93-dfb4406630db', N'о', 10, N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'NA', N'NA', 0, CAST(N'2025-08-18T03:46:28.9590000' AS DateTime2), NULL)
INSERT [linguistics].[lemmas] ([lemma_id], [citation_form], [part_of_speech_id], [language_id], [gender_code], [animacy_code], [is_reflexive_paradigm], [created_utc], [text_id]) VALUES (N'7df3b690-457e-4903-82ee-ff394cada1ed', N'быстрый', 3, N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'N', N'INAN', 0, CAST(N'2025-08-18T04:15:13.5060000' AS DateTime2), NULL)
GO
INSERT [lookups].[genders] ([gender_id], [gender_code], [gender_name], [language_id]) VALUES (N'338e7a37-210c-4363-a636-0981ddcef76e', N'C', N'Common', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
INSERT [lookups].[genders] ([gender_id], [gender_code], [gender_name], [language_id]) VALUES (N'66cef811-a278-45ee-9de4-22ecf9bee979', N'G', N'Grammatical', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
INSERT [lookups].[genders] ([gender_id], [gender_code], [gender_name], [language_id]) VALUES (N'eb302f1c-b5f0-4a12-8b39-455882d1e21c', N'M', N'Masculine', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
INSERT [lookups].[genders] ([gender_id], [gender_code], [gender_name], [language_id]) VALUES (N'7df33337-1979-4e32-9dc1-5f311f6a86fc', N'T', N'Natural', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
INSERT [lookups].[genders] ([gender_id], [gender_code], [gender_name], [language_id]) VALUES (N'556ee8f0-355d-407f-abad-84780044c122', N'F', N'Feminine', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
INSERT [lookups].[genders] ([gender_id], [gender_code], [gender_name], [language_id]) VALUES (N'76af2890-fc81-42ed-b856-8fafb9b534e6', N'N', N'Neuter', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
INSERT [lookups].[genders] ([gender_id], [gender_code], [gender_name], [language_id]) VALUES (N'8c4ce5d9-8c38-4bd4-8dbf-c4309c78fd99', N'I', N'Inanimate', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
INSERT [lookups].[genders] ([gender_id], [gender_code], [gender_name], [language_id]) VALUES (N'de5f38af-eab1-4146-b905-d7a7ff273046', N'E', N'Epicene', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
INSERT [lookups].[genders] ([gender_id], [gender_code], [gender_name], [language_id]) VALUES (N'3a860c20-2364-4219-8f6e-df2ddb46ce9a', N'A', N'Animate', N'a31069b3-9e4d-4fcd-b636-bcbd41965767')
GO
SET IDENTITY_INSERT [lookups].[language_models] ON 

INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (1, N'GPT-4.1', N'gpt-4.1', N'General-purpose GPT-4 series model, good balance of speed and quality.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (2, N'GPT-4.1', N'gpt-4.1-mini', N'Smaller GPT-4.1 variant, faster and cheaper than full version.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (3, N'GPT-4.1', N'gpt-4.1-nano', N'Ultra-light GPT-4.1 variant for minimal compute and latency needs.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (4, N'GPT-4.5', N'gpt-4.5', N'High-performance successor to GPT-4, strong reasoning and coding abilities.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (5, N'GPT-4o mini', N'gpt-4o-mini', N'Multimodal GPT-4o variant, good at text+image tasks, older but still available.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (6, N'GPT-5', N'gpt-5', N'Latest flagship GPT model, highest quality reasoning, multimodal, best for complex tasks.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (7, N'GPT-5', N'gpt-5-mini', N'Smaller, faster, and cheaper variant of GPT-5 with reduced latency and cost.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (8, N'GPT-5', N'gpt-5-nano', N'Lightweight GPT-5 variant optimized for very low latency and minimal cost.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (9, N'o1 (Reasoning)', N'o1', N'Reasoning-optimized model, excels at multi-step logical and analytical tasks.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (10, N'o1 (Reasoning)', N'o1-mini', N'Smaller reasoning-optimized variant for faster turnaround at lower cost.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (11, N'o1 (Reasoning)', N'o1-pro', N'Enhanced reasoning model with greater depth and accuracy than base o1.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (12, N'o3 (Reasoning)', N'o3', N'Next-gen reasoning model, improved over o1 for complex problem-solving.')
INSERT [lookups].[language_models] ([model_id], [ModelSeries], [ApiModelName], [Description]) VALUES (13, N'o3 (Reasoning)', N'o3-mini', N'Lighter o3 variant for faster reasoning with slightly reduced complexity handling.')
SET IDENTITY_INSERT [lookups].[language_models] OFF
GO
INSERT [lookups].[languages] ([language_id], [name], [display_name], [code], [iso_code], [is_active], [created_at_utc], [updated_at_utc]) VALUES (N'9d754b77-3341-47a9-a6bc-790be099d043', N'Ukrainian', N'українська', 14, N'uk', 1, CAST(N'2025-08-13T02:02:22.5300000' AS DateTime2), NULL)
INSERT [lookups].[languages] ([language_id], [name], [display_name], [code], [iso_code], [is_active], [created_at_utc], [updated_at_utc]) VALUES (N'd9bfffc4-ad70-4471-a5f3-a3d8c4a22648', N'French', N'Français', 4, N'fr', 1, CAST(N'2025-08-13T02:02:22.5300000' AS DateTime2), NULL)
INSERT [lookups].[languages] ([language_id], [name], [display_name], [code], [iso_code], [is_active], [created_at_utc], [updated_at_utc]) VALUES (N'a31069b3-9e4d-4fcd-b636-bcbd41965767', N'English', N'English', 1, N'en', 1, CAST(N'2025-08-13T02:02:22.5300000' AS DateTime2), NULL)
INSERT [lookups].[languages] ([language_id], [name], [display_name], [code], [iso_code], [is_active], [created_at_utc], [updated_at_utc]) VALUES (N'92412bc1-c4b1-4c0c-ae35-ee6918833400', N'Russian', N'Русский', 2, N'ru', 1, CAST(N'2025-08-13T02:02:22.5300000' AS DateTime2), NULL)
GO
SET IDENTITY_INSERT [lookups].[part_of_speech] ON 

INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (1, N'Noun', N'NOUN', N'Person, place, thing, or concept', 1, 0)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (2, N'Verb', N'VERB', N'Action or state of being', 1, 0)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (3, N'Adjective', N'ADJ', N'Describes or modifies nouns', 1, 0)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (4, N'Adverb', N'ADV', N'Modifies verbs, adjectives, or other adverbs', 1, 0)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (5, N'Pronoun', N'PRON', N'Replaces or refers to nouns', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (6, N'Determiner', N'DET', N'Specifies nouns (articles, demonstratives)', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (8, N'Conjunction', N'CONJ', N'Connects words, phrases, or clauses', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (9, N'Particle', N'PART', N'Function words with grammatical meaning', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (10, N'Interjection', N'INTJ', N'Expressive words or phrases', 1, 0)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (11, N'Auxiliary', N'AUX', N'Helping verbs', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (12, N'Numeral', N'NUM', N'Numbers and quantifiers', 1, 0)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (13, N'Punctuation', N'PUNCT', N'Punctuation marks', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (14, N'Symbol', N'SYM', N'Mathematical symbols, currency', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (15, N'ProperNoun', N'PROPN', N'Names of specific entities', 1, 0)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (16, N'Unknown', N'X', N'Unclassified or unclear category', 0, 0)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (17, N'Adposition', N'ADP', N'Prepositions and postpositions', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (18, N'Subordinating Conjunction', N'SCONJ', N'Subordinating conjunctions', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (19, N'Predicative', N'PRED', N'Russian predicative words (?????, ?????)', 1, 0)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (20, N'Parenthetical', N'PARENTH', N'Parenthetical expressions', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (21, N'Reflexive Pronoun', N'REFL', N'Russian reflexive ????', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (22, N'Existential there', N'EX', N'The word "there" used to assert existence, not location (e.g., "There is a cat").', 0, 1)
INSERT [lookups].[part_of_speech] ([part_of_speech_id], [name], [abbreviation], [description], [is_content_word], [is_function_word]) VALUES (23, N'Foreign Word', N'FW', N'A word from another language used in the text without being fully assimilated (e.g., "ad hoc", "déjà vu").', 1, 0)
SET IDENTITY_INSERT [lookups].[part_of_speech] OFF
GO
SET IDENTITY_INSERT [lookups].[translation_styles] ON 

INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (1, N'Natural', N'Flows like native Russian speech', N'General learners', N'Medium', N'Everyday conversation')
INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (2, N'Academic', N'Formal, scholarly tone with complex syntax', N'University students', N'High', N'Research papers, lectures')
INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (3, N'Literary', N'Artistic, expressive, preserving aesthetic qualities', N'Literature enthusiasts', N'High', N'Novels, poetry, creative writing')
INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (4, N'Technical', N'Precise terminology, clarity over elegance', N'Professionals', N'Medium', N'Manuals, specifications')
INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (5, N'Colloquial', N'Informal, conversational, using slang/idioms', N'Casual learners', N'Low', N'Friends, family conversations')
INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (6, N'Bureaucratic', N'Official government/administrative style', N'Civil servants', N'Medium', N'Forms, official documents')
INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (7, N'Journalistic', N'News media style, clear and informative', N'General public', N'Medium', N'News articles, reports')
INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (8, N'Diplomatic', N'Formal, careful, politically sensitive language', N'International relations', N'High', N'Treaties, formal communications')
INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (9, N'Legal', N'Precise legal terminology and formal structure', N'Legal professionals', N'High', N'Contracts, court documents')
INSERT [lookups].[translation_styles] ([style_id], [style_name], [description], [target_audience], [complexity_level], [example_context]) VALUES (10, N'Poetic', N'Rhythmic, metaphorical, preserving meter/rhyme', N'Poetry lovers', N'High', N'Poems, songs, artistic expression')
SET IDENTITY_INSERT [lookups].[translation_styles] OFF
GO
SET IDENTITY_INSERT [lookups].[ud_labels] ON 

INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (143, N'ADJ', N'Adjective')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (144, N'ADV', N'Adverb')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (145, N'INTJ', N'Interjection')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (146, N'NOUN', N'Noun')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (147, N'PROPN', N'Proper Noun')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (148, N'VERB', N'Verb')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (149, N'ADP', N'Adposition')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (150, N'AUX', N'Auxiliary')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (151, N'CCONJ', N'Coordinating Conjunction')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (152, N'SCONJ', N'Subordinating Conjunction')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (153, N'DET', N'Determiner')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (154, N'NUM', N'Numeral')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (155, N'PART', N'Particle')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (156, N'PRON', N'Pronoun')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (157, N'PUNCT', N'Punctuation')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (158, N'SYM', N'Symbol')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (159, N'X', N'Other')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (160, N'nsubj', N'Nominal Subject')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (161, N'nsubj:pass', N'Passive Nominal Subject')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (162, N'dobj', N'Direct Object')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (163, N'iobj', N'Indirect Object')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (164, N'csubj', N'Clausal Subject')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (165, N'csubj:pass', N'Passive Clausal Subject')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (166, N'obl', N'Oblique Nominal')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (167, N'vocative', N'Vocative')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (168, N'expl', N'Expletive')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (169, N'dislocated', N'Dislocated Elements')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (170, N'aux:pass', N'Passive Auxiliary')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (171, N'cop', N'Copula')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (172, N'arg', N'Argument')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (173, N'agent', N'Agent')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (174, N'comp', N'Complement')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (175, N'nmod', N'Nominal Modifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (176, N'nmod:poss', N'Possessive Nominal Modifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (177, N'amod', N'Adjectival Modifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (178, N'advcl', N'Adverbial Clause Modifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (179, N'advmod', N'Adverbial Modifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (180, N'clf', N'Classifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (181, N'case', N'Case Marking')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (182, N'conj', N'Conjunct')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (183, N'cc', N'Coordinating Conjunction')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (184, N'parataxis', N'Parataxis')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (185, N'acl', N'Adnominal Clausal Modifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (186, N'acl:relcl', N'Relative Clause Modifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (187, N'xcomp', N'Open Clausal Complement')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (188, N'ccomp', N'Clausal Complement')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (189, N'compound', N'Compound')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (190, N'fixed', N'Fixed Multiword Expression')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (191, N'flat', N'Flat Multiword Expression')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (192, N'flat:name', N'Names')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (193, N'list', N'List')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (194, N'orphan', N'Orphan')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (195, N'goeswith', N'Goes With')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (196, N'reparandum', N'Reparandum')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (197, N'root', N'Root')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (198, N'dep', N'Unspecified Dependency')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (199, N'appos', N'Appositional Modifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (200, N'nummod', N'Numeric Modifier')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (201, N'discourse', N'Discourse Element')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (202, N'expl:pv', N'Passive Expletive')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (203, N'expl:subj', N'Subject Expletive')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (204, N'dislocated:nsubj', N'Dislocated Nominal Subject')
INSERT [lookups].[ud_labels] ([ud_label_id], [code], [name]) VALUES (205, N'dislocated:obj', N'Dislocated Object')
SET IDENTITY_INSERT [lookups].[ud_labels] OFF
GO
/****** Object:  Index [IX_texts_text_id]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_texts_text_id] ON [documents].[texts]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_versions_document_id_parent_version_id]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_versions_document_id_parent_version_id] ON [documents].[versions]
(
	[document_id] ASC,
	[parent_version_id] ASC,
	[version_id] ASC,
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_CompoundWords_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CompoundWords_Text] ON [linguistics].[compound_words]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_CompoundWords_Token]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CompoundWords_Token] ON [linguistics].[compound_words]
(
	[token_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_CompoundWords_Type]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CompoundWords_Type] ON [linguistics].[compound_words]
(
	[compound_type] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_CoreferenceChains_Document]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CoreferenceChains_Document] ON [linguistics].[coreference_chains]
(
	[document_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_CoreferenceChains_EntityType]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CoreferenceChains_EntityType] ON [linguistics].[coreference_chains]
(
	[entity_type] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_CoreferenceChains_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CoreferenceChains_Text] ON [linguistics].[coreference_chains]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_CoreferenceMentions_Chain]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CoreferenceMentions_Chain] ON [linguistics].[coreference_mentions]
(
	[chain_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_CoreferenceMentions_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CoreferenceMentions_Text] ON [linguistics].[coreference_mentions]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_CoreferenceMentions_Token]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CoreferenceMentions_Token] ON [linguistics].[coreference_mentions]
(
	[token_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_CoreferenceMentions_Type]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_CoreferenceMentions_Type] ON [linguistics].[coreference_mentions]
(
	[mention_type] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_DocumentAnalysis_TextId]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_DocumentAnalysis_TextId] ON [linguistics].[document_analysis]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ_Inflections]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [linguistics].[inflections] ADD  CONSTRAINT [UQ_Inflections] UNIQUE NONCLUSTERED 
(
	[lemma_id] ASC,
	[surface] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_Inflections_TextId]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_Inflections_TextId] ON [linguistics].[inflections]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__lemmas__9465131B410A9ABF]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [linguistics].[lemmas] ADD UNIQUE NONCLUSTERED 
(
	[language_id] ASC,
	[citation_form] ASC,
	[part_of_speech_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_Morphemes_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_Morphemes_Text] ON [linguistics].[morphemes]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_Morphemes_Token]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_Morphemes_Token] ON [linguistics].[morphemes]
(
	[token_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_Morphemes_Type]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_Morphemes_Type] ON [linguistics].[morphemes]
(
	[morpheme_type] ASC,
	[morphology_type] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_EntityRelations_Entity1]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_EntityRelations_Entity1] ON [linguistics].[named_entity_relations]
(
	[entity1_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_EntityRelations_Entity2]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_EntityRelations_Entity2] ON [linguistics].[named_entity_relations]
(
	[entity2_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_EntityRelations_Type]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_EntityRelations_Type] ON [linguistics].[named_entity_relations]
(
	[relation_type] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_ParseTreeNodes_Label]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_ParseTreeNodes_Label] ON [linguistics].[parse_tree_nodes]
(
	[node_label] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_ParseTreeNodes_Parent]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_ParseTreeNodes_Parent] ON [linguistics].[parse_tree_nodes]
(
	[parent_node_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_ParseTreeNodes_Sentence]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_ParseTreeNodes_Sentence] ON [linguistics].[parse_tree_nodes]
(
	[sentence_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_ParseTreeNodes_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_ParseTreeNodes_Text] ON [linguistics].[parse_tree_nodes]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_SemanticRoles_Predicate]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SemanticRoles_Predicate] ON [linguistics].[semantic_roles]
(
	[predicate_token_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_SemanticRoles_RoleType]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SemanticRoles_RoleType] ON [linguistics].[semantic_roles]
(
	[role_type] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_SemanticRoles_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SemanticRoles_Text] ON [linguistics].[semantic_roles]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_SemanticRoles_Token]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SemanticRoles_Token] ON [linguistics].[semantic_roles]
(
	[token_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_SemanticSimilarity_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SemanticSimilarity_Text] ON [linguistics].[semantic_similarity]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_SemanticSimilarity_Token1]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SemanticSimilarity_Token1] ON [linguistics].[semantic_similarity]
(
	[token1_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_SemanticSimilarity_Token2]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SemanticSimilarity_Token2] ON [linguistics].[semantic_similarity]
(
	[token2_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_SemanticSimilarity_Type]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SemanticSimilarity_Type] ON [linguistics].[semantic_similarity]
(
	[similarity_type] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [UQ__sentence__7E5D561213B1BE7B]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [linguistics].[sentences] ADD UNIQUE NONCLUSTERED 
(
	[document_version_id] ASC,
	[order_index] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_Sentences_TextId]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_Sentences_TextId] ON [linguistics].[sentences]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_SyntacticRoles_GrammaticalRole]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SyntacticRoles_GrammaticalRole] ON [linguistics].[syntactic_roles]
(
	[grammatical_role] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_SyntacticRoles_SemanticRole]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SyntacticRoles_SemanticRole] ON [linguistics].[syntactic_roles]
(
	[semantic_role] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_SyntacticRoles_Sentence]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SyntacticRoles_Sentence] ON [linguistics].[syntactic_roles]
(
	[sentence_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_SyntacticRoles_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SyntacticRoles_Text] ON [linguistics].[syntactic_roles]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_SyntacticRoles_Token]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_SyntacticRoles_Token] ON [linguistics].[syntactic_roles]
(
	[token_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [UQ__tokens__B254E6AEFCAFAA28]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [linguistics].[tokens] ADD UNIQUE NONCLUSTERED 
(
	[sentence_id] ASC,
	[token_index] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_Tokens_TextId]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_Tokens_TextId] ON [linguistics].[tokens]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_Transformations_Sentence]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_Transformations_Sentence] ON [linguistics].[transformations]
(
	[sentence_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_Transformations_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_Transformations_Text] ON [linguistics].[transformations]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_Transformations_Type]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_Transformations_Type] ON [linguistics].[transformations]
(
	[transformation_type] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_WordSenses_Domain]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_WordSenses_Domain] ON [linguistics].[word_senses]
(
	[semantic_domain] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_WordSenses_Text]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_WordSenses_Text] ON [linguistics].[word_senses]
(
	[text_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_WordSenses_Token]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_WordSenses_Token] ON [linguistics].[word_senses]
(
	[token_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__genders__9D9C6EF0D44C7E70]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [lookups].[genders] ADD UNIQUE NONCLUSTERED 
(
	[language_id] ASC,
	[gender_code] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__language__A8189D780155B8AD]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [lookups].[language_models] ADD UNIQUE NONCLUSTERED 
(
	[ApiModelName] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__language__153DD4A6F63843A4]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [lookups].[languages] ADD UNIQUE NONCLUSTERED 
(
	[iso_code] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__language__72E12F1B651AF638]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [lookups].[languages] ADD UNIQUE NONCLUSTERED 
(
	[name] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__part_of___496A048469F09A70]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [lookups].[part_of_speech] ADD UNIQUE NONCLUSTERED 
(
	[abbreviation] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__part_of___72E12F1B23B96721]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [lookups].[part_of_speech] ADD UNIQUE NONCLUSTERED 
(
	[name] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__tenses__D52EB3036EBF38F1]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [lookups].[tenses] ADD UNIQUE NONCLUSTERED 
(
	[tense_name] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__translat__FECCF5011C6FBE28]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [lookups].[translation_styles] ADD UNIQUE NONCLUSTERED 
(
	[style_name] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [UQ__ud_label__357D4CF967998084]    Script Date: 8/20/2025 9:01:03 PM ******/
ALTER TABLE [lookups].[ud_labels] ADD UNIQUE NONCLUSTERED 
(
	[code] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, IGNORE_DUP_KEY = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_KeyPhrases_Cultural]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_KeyPhrases_Cultural] ON [part_of_speech].[key_phrases]
(
	[cultural_specificity] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_KeyPhrases_Document]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_KeyPhrases_Document] ON [part_of_speech].[key_phrases]
(
	[document_id] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_KeyPhrases_Frequency]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_KeyPhrases_Frequency] ON [part_of_speech].[key_phrases]
(
	[frequency_score] DESC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_KeyPhrases_Position]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_KeyPhrases_Position] ON [part_of_speech].[key_phrases]
(
	[position_start] ASC,
	[position_end] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_KeyPhrases_Register]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_KeyPhrases_Register] ON [part_of_speech].[key_phrases]
(
	[register_level] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
/****** Object:  Index [IX_KeyPhrases_Transparency]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_KeyPhrases_Transparency] ON [part_of_speech].[key_phrases]
(
	[semantic_transparency] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
SET ANSI_PADDING ON
GO
/****** Object:  Index [IX_KeyPhrases_Type]    Script Date: 8/20/2025 9:01:03 PM ******/
CREATE NONCLUSTERED INDEX [IX_KeyPhrases_Type] ON [part_of_speech].[key_phrases]
(
	[phrase_type] ASC
)WITH (PAD_INDEX = OFF, STATISTICS_NORECOMPUTE = OFF, SORT_IN_TEMPDB = OFF, DROP_EXISTING = OFF, ONLINE = OFF, ALLOW_ROW_LOCKS = ON, ALLOW_PAGE_LOCKS = ON, OPTIMIZE_FOR_SEQUENTIAL_KEY = OFF) ON [DATA]
GO
ALTER TABLE [documents].[documents] ADD  DEFAULT (getutcdate()) FOR [created_date_utc]
GO
ALTER TABLE [documents].[versions] ADD  DEFAULT (newsequentialid()) FOR [version_id]
GO
ALTER TABLE [documents].[versions] ADD  DEFAULT (getutcdate()) FOR [created_date_utc]
GO
ALTER TABLE [linguistics].[coreference_mentions] ADD  DEFAULT ((0)) FOR [is_canonical]
GO
ALTER TABLE [linguistics].[document_analysis] ADD  DEFAULT (newsequentialid()) FOR [analysis_id]
GO
ALTER TABLE [linguistics].[document_analysis] ADD  DEFAULT (getutcdate()) FOR [created_at_utc]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT (newsequentialid()) FOR [inflection_id]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('') FOR [phonetic_ipa]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_case]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_number]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_gender]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_person]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_tense]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_aspect]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_mood]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_voice]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_degree]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('NA') FOR [feature_animacy]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ('Aff') FOR [feature_polarity]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT ((0)) FOR [reflexive]
GO
ALTER TABLE [linguistics].[inflections] ADD  DEFAULT (sysutcdatetime()) FOR [created_utc]
GO
ALTER TABLE [linguistics].[lemmas] ADD  DEFAULT (newsequentialid()) FOR [lemma_id]
GO
ALTER TABLE [linguistics].[lemmas] ADD  DEFAULT ('NA') FOR [gender_code]
GO
ALTER TABLE [linguistics].[lemmas] ADD  DEFAULT ('NA') FOR [animacy_code]
GO
ALTER TABLE [linguistics].[lemmas] ADD  DEFAULT ((0)) FOR [is_reflexive_paradigm]
GO
ALTER TABLE [linguistics].[lemmas] ADD  DEFAULT (sysutcdatetime()) FOR [created_utc]
GO
ALTER TABLE [linguistics].[morphemes] ADD  DEFAULT (getutcdate()) FOR [created_at_utc]
GO
ALTER TABLE [linguistics].[sentences] ADD  DEFAULT (newsequentialid()) FOR [sentence_id]
GO
ALTER TABLE [linguistics].[syntactic_roles] ADD  DEFAULT ((0)) FOR [extraction_site]
GO
ALTER TABLE [linguistics].[tokens] ADD  DEFAULT (newsequentialid()) FOR [token_id]
GO
ALTER TABLE [lookups].[languages] ADD  DEFAULT ((1)) FOR [is_active]
GO
ALTER TABLE [lookups].[languages] ADD  DEFAULT (getutcdate()) FOR [created_at_utc]
GO
ALTER TABLE [lookups].[part_of_speech] ADD  DEFAULT ((1)) FOR [is_content_word]
GO
ALTER TABLE [lookups].[part_of_speech] ADD  DEFAULT ((0)) FOR [is_function_word]
GO
ALTER TABLE [part_of_speech].[key_phrases] ADD  DEFAULT (getutcdate()) FOR [created_at_utc]
GO
ALTER TABLE [documents].[texts]  WITH CHECK ADD  CONSTRAINT [FK_Texts_Languages] FOREIGN KEY([language_id])
REFERENCES [lookups].[languages] ([language_id])
GO
ALTER TABLE [documents].[texts] CHECK CONSTRAINT [FK_Texts_Languages]
GO
ALTER TABLE [documents].[versions]  WITH CHECK ADD  CONSTRAINT [FK_Versions_Document] FOREIGN KEY([document_id])
REFERENCES [documents].[documents] ([document_id])
GO
ALTER TABLE [documents].[versions] CHECK CONSTRAINT [FK_Versions_Document]
GO
ALTER TABLE [documents].[versions]  WITH CHECK ADD  CONSTRAINT [FK_Versions_Language] FOREIGN KEY([language_id])
REFERENCES [lookups].[languages] ([language_id])
GO
ALTER TABLE [documents].[versions] CHECK CONSTRAINT [FK_Versions_Language]
GO
ALTER TABLE [documents].[versions]  WITH CHECK ADD  CONSTRAINT [FK_Versions_ParentVersion] FOREIGN KEY([parent_version_id])
REFERENCES [documents].[versions] ([version_id])
GO
ALTER TABLE [documents].[versions] CHECK CONSTRAINT [FK_Versions_ParentVersion]
GO
ALTER TABLE [documents].[versions]  WITH CHECK ADD  CONSTRAINT [FK_Versions_Text] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
GO
ALTER TABLE [documents].[versions] CHECK CONSTRAINT [FK_Versions_Text]
GO
ALTER TABLE [linguistics].[compound_words]  WITH CHECK ADD  CONSTRAINT [FK_CompoundWords_Texts] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[compound_words] CHECK CONSTRAINT [FK_CompoundWords_Texts]
GO
ALTER TABLE [linguistics].[compound_words]  WITH CHECK ADD  CONSTRAINT [FK_CompoundWords_Tokens] FOREIGN KEY([token_id])
REFERENCES [linguistics].[tokens] ([token_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[compound_words] CHECK CONSTRAINT [FK_CompoundWords_Tokens]
GO
ALTER TABLE [linguistics].[coreference_chains]  WITH CHECK ADD  CONSTRAINT [FK_CoreferenceChains_Documents] FOREIGN KEY([document_id])
REFERENCES [documents].[documents] ([document_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[coreference_chains] CHECK CONSTRAINT [FK_CoreferenceChains_Documents]
GO
ALTER TABLE [linguistics].[coreference_chains]  WITH CHECK ADD  CONSTRAINT [FK_CoreferenceChains_Texts] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[coreference_chains] CHECK CONSTRAINT [FK_CoreferenceChains_Texts]
GO
ALTER TABLE [linguistics].[coreference_mentions]  WITH CHECK ADD  CONSTRAINT [FK_CoreferenceMentions_Chains] FOREIGN KEY([chain_id])
REFERENCES [linguistics].[coreference_chains] ([chain_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[coreference_mentions] CHECK CONSTRAINT [FK_CoreferenceMentions_Chains]
GO
ALTER TABLE [linguistics].[coreference_mentions]  WITH CHECK ADD  CONSTRAINT [FK_CoreferenceMentions_Tokens] FOREIGN KEY([token_id])
REFERENCES [linguistics].[tokens] ([token_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[coreference_mentions] CHECK CONSTRAINT [FK_CoreferenceMentions_Tokens]
GO
ALTER TABLE [linguistics].[document_analysis]  WITH CHECK ADD  CONSTRAINT [FK_DocumentAnalysis_Documents] FOREIGN KEY([document_id])
REFERENCES [documents].[documents] ([document_id])
GO
ALTER TABLE [linguistics].[document_analysis] CHECK CONSTRAINT [FK_DocumentAnalysis_Documents]
GO
ALTER TABLE [linguistics].[document_analysis]  WITH CHECK ADD  CONSTRAINT [FK_DocumentAnalysis_Text] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
GO
ALTER TABLE [linguistics].[document_analysis] CHECK CONSTRAINT [FK_DocumentAnalysis_Text]
GO
ALTER TABLE [linguistics].[inflections]  WITH CHECK ADD  CONSTRAINT [FK_Inflections_Lemmas] FOREIGN KEY([lemma_id])
REFERENCES [linguistics].[lemmas] ([lemma_id])
GO
ALTER TABLE [linguistics].[inflections] CHECK CONSTRAINT [FK_Inflections_Lemmas]
GO
ALTER TABLE [linguistics].[inflections]  WITH CHECK ADD  CONSTRAINT [FK_Inflections_Text] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
GO
ALTER TABLE [linguistics].[inflections] CHECK CONSTRAINT [FK_Inflections_Text]
GO
ALTER TABLE [linguistics].[lemmas]  WITH CHECK ADD  CONSTRAINT [FK_Lemmas_Languages] FOREIGN KEY([language_id])
REFERENCES [lookups].[languages] ([language_id])
GO
ALTER TABLE [linguistics].[lemmas] CHECK CONSTRAINT [FK_Lemmas_Languages]
GO
ALTER TABLE [linguistics].[lemmas]  WITH CHECK ADD  CONSTRAINT [FK_Lemmas_PartOfSpeech] FOREIGN KEY([part_of_speech_id])
REFERENCES [lookups].[part_of_speech] ([part_of_speech_id])
GO
ALTER TABLE [linguistics].[lemmas] CHECK CONSTRAINT [FK_Lemmas_PartOfSpeech]
GO
ALTER TABLE [linguistics].[lemmas]  WITH CHECK ADD  CONSTRAINT [FK_Lemmas_Text] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
GO
ALTER TABLE [linguistics].[lemmas] CHECK CONSTRAINT [FK_Lemmas_Text]
GO
ALTER TABLE [linguistics].[morphemes]  WITH CHECK ADD  CONSTRAINT [FK_Morphemes_Texts] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[morphemes] CHECK CONSTRAINT [FK_Morphemes_Texts]
GO
ALTER TABLE [linguistics].[morphemes]  WITH CHECK ADD  CONSTRAINT [FK_Morphemes_Tokens] FOREIGN KEY([token_id])
REFERENCES [linguistics].[tokens] ([token_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[morphemes] CHECK CONSTRAINT [FK_Morphemes_Tokens]
GO
ALTER TABLE [linguistics].[parse_tree_nodes]  WITH CHECK ADD  CONSTRAINT [FK_ParseTreeNodes_Head] FOREIGN KEY([head_token_id])
REFERENCES [linguistics].[tokens] ([token_id])
GO
ALTER TABLE [linguistics].[parse_tree_nodes] CHECK CONSTRAINT [FK_ParseTreeNodes_Head]
GO
ALTER TABLE [linguistics].[parse_tree_nodes]  WITH CHECK ADD  CONSTRAINT [FK_ParseTreeNodes_Parent] FOREIGN KEY([parent_node_id])
REFERENCES [linguistics].[parse_tree_nodes] ([node_id])
GO
ALTER TABLE [linguistics].[parse_tree_nodes] CHECK CONSTRAINT [FK_ParseTreeNodes_Parent]
GO
ALTER TABLE [linguistics].[parse_tree_nodes]  WITH CHECK ADD  CONSTRAINT [FK_ParseTreeNodes_Sentences] FOREIGN KEY([sentence_id])
REFERENCES [linguistics].[sentences] ([sentence_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[parse_tree_nodes] CHECK CONSTRAINT [FK_ParseTreeNodes_Sentences]
GO
ALTER TABLE [linguistics].[parse_tree_nodes]  WITH CHECK ADD  CONSTRAINT [FK_ParseTreeNodes_Texts] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[parse_tree_nodes] CHECK CONSTRAINT [FK_ParseTreeNodes_Texts]
GO
ALTER TABLE [linguistics].[semantic_roles]  WITH CHECK ADD  CONSTRAINT [FK_SemanticRoles_Predicates] FOREIGN KEY([predicate_token_id])
REFERENCES [linguistics].[tokens] ([token_id])
GO
ALTER TABLE [linguistics].[semantic_roles] CHECK CONSTRAINT [FK_SemanticRoles_Predicates]
GO
ALTER TABLE [linguistics].[semantic_roles]  WITH CHECK ADD  CONSTRAINT [FK_SemanticRoles_Texts] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[semantic_roles] CHECK CONSTRAINT [FK_SemanticRoles_Texts]
GO
ALTER TABLE [linguistics].[semantic_roles]  WITH CHECK ADD  CONSTRAINT [FK_SemanticRoles_Tokens] FOREIGN KEY([token_id])
REFERENCES [linguistics].[tokens] ([token_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[semantic_roles] CHECK CONSTRAINT [FK_SemanticRoles_Tokens]
GO
ALTER TABLE [linguistics].[semantic_similarity]  WITH CHECK ADD  CONSTRAINT [FK_SemanticSimilarity_Texts] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[semantic_similarity] CHECK CONSTRAINT [FK_SemanticSimilarity_Texts]
GO
ALTER TABLE [linguistics].[semantic_similarity]  WITH CHECK ADD  CONSTRAINT [FK_SemanticSimilarity_Token1] FOREIGN KEY([token1_id])
REFERENCES [linguistics].[tokens] ([token_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[semantic_similarity] CHECK CONSTRAINT [FK_SemanticSimilarity_Token1]
GO
ALTER TABLE [linguistics].[semantic_similarity]  WITH CHECK ADD  CONSTRAINT [FK_SemanticSimilarity_Token2] FOREIGN KEY([token2_id])
REFERENCES [linguistics].[tokens] ([token_id])
GO
ALTER TABLE [linguistics].[semantic_similarity] CHECK CONSTRAINT [FK_SemanticSimilarity_Token2]
GO
ALTER TABLE [linguistics].[sentences]  WITH CHECK ADD  CONSTRAINT [FK_Sentences_Text] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
GO
ALTER TABLE [linguistics].[sentences] CHECK CONSTRAINT [FK_Sentences_Text]
GO
ALTER TABLE [linguistics].[sentences]  WITH CHECK ADD  CONSTRAINT [FK_Sentences_Versions] FOREIGN KEY([document_version_id])
REFERENCES [documents].[versions] ([version_id])
GO
ALTER TABLE [linguistics].[sentences] CHECK CONSTRAINT [FK_Sentences_Versions]
GO
ALTER TABLE [linguistics].[syntactic_roles]  WITH CHECK ADD  CONSTRAINT [FK_SyntacticRoles_FillerGap] FOREIGN KEY([filler_gap_relation])
REFERENCES [linguistics].[syntactic_roles] ([role_id])
GO
ALTER TABLE [linguistics].[syntactic_roles] CHECK CONSTRAINT [FK_SyntacticRoles_FillerGap]
GO
ALTER TABLE [linguistics].[syntactic_roles]  WITH CHECK ADD  CONSTRAINT [FK_SyntacticRoles_Sentences] FOREIGN KEY([sentence_id])
REFERENCES [linguistics].[sentences] ([sentence_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[syntactic_roles] CHECK CONSTRAINT [FK_SyntacticRoles_Sentences]
GO
ALTER TABLE [linguistics].[syntactic_roles]  WITH CHECK ADD  CONSTRAINT [FK_SyntacticRoles_Texts] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[syntactic_roles] CHECK CONSTRAINT [FK_SyntacticRoles_Texts]
GO
ALTER TABLE [linguistics].[syntactic_roles]  WITH CHECK ADD  CONSTRAINT [FK_SyntacticRoles_Tokens] FOREIGN KEY([token_id])
REFERENCES [linguistics].[tokens] ([token_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[syntactic_roles] CHECK CONSTRAINT [FK_SyntacticRoles_Tokens]
GO
ALTER TABLE [linguistics].[tokens]  WITH CHECK ADD  CONSTRAINT [FK_Tokens_PartOfSpeech] FOREIGN KEY([part_of_speech_id])
REFERENCES [lookups].[part_of_speech] ([part_of_speech_id])
GO
ALTER TABLE [linguistics].[tokens] CHECK CONSTRAINT [FK_Tokens_PartOfSpeech]
GO
ALTER TABLE [linguistics].[tokens]  WITH CHECK ADD  CONSTRAINT [FK_Tokens_Sentences] FOREIGN KEY([sentence_id])
REFERENCES [linguistics].[sentences] ([sentence_id])
GO
ALTER TABLE [linguistics].[tokens] CHECK CONSTRAINT [FK_Tokens_Sentences]
GO
ALTER TABLE [linguistics].[tokens]  WITH CHECK ADD  CONSTRAINT [FK_Tokens_Text] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
GO
ALTER TABLE [linguistics].[tokens] CHECK CONSTRAINT [FK_Tokens_Text]
GO
ALTER TABLE [linguistics].[transformations]  WITH CHECK ADD  CONSTRAINT [FK_Transformations_Sentences] FOREIGN KEY([sentence_id])
REFERENCES [linguistics].[sentences] ([sentence_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[transformations] CHECK CONSTRAINT [FK_Transformations_Sentences]
GO
ALTER TABLE [linguistics].[transformations]  WITH CHECK ADD  CONSTRAINT [FK_Transformations_Texts] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[transformations] CHECK CONSTRAINT [FK_Transformations_Texts]
GO
ALTER TABLE [linguistics].[word_senses]  WITH CHECK ADD  CONSTRAINT [FK_WordSenses_Texts] FOREIGN KEY([text_id])
REFERENCES [documents].[texts] ([text_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[word_senses] CHECK CONSTRAINT [FK_WordSenses_Texts]
GO
ALTER TABLE [linguistics].[word_senses]  WITH CHECK ADD  CONSTRAINT [FK_WordSenses_Tokens] FOREIGN KEY([token_id])
REFERENCES [linguistics].[tokens] ([token_id])
ON DELETE CASCADE
GO
ALTER TABLE [linguistics].[word_senses] CHECK CONSTRAINT [FK_WordSenses_Tokens]
GO
ALTER TABLE [lookups].[genders]  WITH CHECK ADD  CONSTRAINT [FK_Genders_Languages] FOREIGN KEY([language_id])
REFERENCES [lookups].[languages] ([language_id])
GO
ALTER TABLE [lookups].[genders] CHECK CONSTRAINT [FK_Genders_Languages]
GO
ALTER TABLE [part_of_speech].[key_phrases]  WITH CHECK ADD  CONSTRAINT [FK_KeyPhrases_Documents] FOREIGN KEY([document_id])
REFERENCES [documents].[documents] ([document_id])
ON DELETE CASCADE
GO
ALTER TABLE [part_of_speech].[key_phrases] CHECK CONSTRAINT [FK_KeyPhrases_Documents]
GO
ALTER TABLE [part_of_speech].[key_phrases]  WITH CHECK ADD  CONSTRAINT [CK_KeyPhrases_CulturalSpecificity] CHECK  (([cultural_specificity] IS NULL OR [cultural_specificity]>=(0.0) AND [cultural_specificity]<=(1.0)))
GO
ALTER TABLE [part_of_speech].[key_phrases] CHECK CONSTRAINT [CK_KeyPhrases_CulturalSpecificity]
GO
ALTER TABLE [part_of_speech].[key_phrases]  WITH CHECK ADD  CONSTRAINT [CK_KeyPhrases_FrequencyScore] CHECK  (([frequency_score] IS NULL OR [frequency_score]>=(0.0) AND [frequency_score]<=(1.0)))
GO
ALTER TABLE [part_of_speech].[key_phrases] CHECK CONSTRAINT [CK_KeyPhrases_FrequencyScore]
GO
ALTER TABLE [part_of_speech].[key_phrases]  WITH CHECK ADD  CONSTRAINT [CK_KeyPhrases_PhraseType] CHECK  (([phrase_type] IS NULL OR ([phrase_type]='phrasal_verb' OR [phrase_type]='multi_word_expression' OR [phrase_type]='fixed_expression' OR [phrase_type]='compound_term' OR [phrase_type]='collocation' OR [phrase_type]='idiom')))
GO
ALTER TABLE [part_of_speech].[key_phrases] CHECK CONSTRAINT [CK_KeyPhrases_PhraseType]
GO
ALTER TABLE [part_of_speech].[key_phrases]  WITH CHECK ADD  CONSTRAINT [CK_KeyPhrases_RegisterLevel] CHECK  (([register_level] IS NULL OR ([register_level]='medical' OR [register_level]='legal' OR [register_level]='bureaucratic' OR [register_level]='literary' OR [register_level]='neutral' OR [register_level]='technical' OR [register_level]='colloquial' OR [register_level]='academic' OR [register_level]='informal' OR [register_level]='formal')))
GO
ALTER TABLE [part_of_speech].[key_phrases] CHECK CONSTRAINT [CK_KeyPhrases_RegisterLevel]
GO
ALTER TABLE [part_of_speech].[key_phrases]  WITH CHECK ADD  CONSTRAINT [CK_KeyPhrases_SemanticTransparency] CHECK  (([semantic_transparency] IS NULL OR [semantic_transparency]>=(0.0) AND [semantic_transparency]<=(1.0)))
GO
ALTER TABLE [part_of_speech].[key_phrases] CHECK CONSTRAINT [CK_KeyPhrases_SemanticTransparency]
GO
/****** Object:  StoredProcedure [documents].[delete_document]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE PROCEDURE [documents].[delete_document]
    @doc_id UNIQUEIDENTIFIER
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

        DECLARE @ErrorMessage NVARCHAR(4000);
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

GO
/****** Object:  StoredProcedure [documents].[delete_document_cascade]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO

CREATE PROCEDURE [documents].[delete_document_cascade]
    @DocumentId UNIQUEIDENTIFIER,
    @DeletedRowsCount INT OUTPUT,
    @DeletedTablesInfo NVARCHAR(MAX) OUTPUT,
    @DryRun BIT = 0
AS
BEGIN
    SET NOCOUNT ON;
    SET XACT_ABORT ON;
    
    DECLARE @RowsDeleted TABLE (
        TableName NVARCHAR(100),
        DeletedRows INT,
        DeletionOrder INT
    );
    
    DECLARE @TotalRows INT = 0;
    DECLARE @CurrentRows INT;
    DECLARE @DocumentIdString VARCHAR(36) = CAST(@DocumentId AS VARCHAR(36));
    
    BEGIN TRY
        BEGIN TRANSACTION;
        
        -- Validate document exists
        IF NOT EXISTS (SELECT 1 FROM [documents].[documents] WHERE [document_id] = @DocumentId)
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
            DELETE FROM [linguistics].[inflections] 
            WHERE [lemma_id] IN (
                SELECT l.[lemma_id] FROM [linguistics].[lemmas] l
                WHERE l.[text_id] IN (
                    SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
                    WHERE v.[document_id] = @DocumentId
                )
            );
        ELSE
            SELECT @CurrentRows = COUNT(*) FROM [linguistics].[inflections] 
            WHERE [lemma_id] IN (
                SELECT l.[lemma_id] FROM [linguistics].[lemmas] l
                WHERE l.[text_id] IN (
                    SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
                    WHERE v.[document_id] = @DocumentId
                )
            );
        
        SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
        INSERT INTO @RowsDeleted VALUES ('linguistics.inflections', @CurrentRows, 1);
        SET @TotalRows += @CurrentRows;
        PRINT 'Inflections: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        
        -- 2. Tokens (depend on sentences) - MUST be before sentences
        IF @DryRun = 0
            DELETE FROM [linguistics].[tokens] 
            WHERE [sentence_id] IN (
                SELECT s.[sentence_id] FROM [linguistics].[sentences] s
                INNER JOIN [documents].[versions] v ON s.[document_version_id] = v.[version_id]
                WHERE v.[document_id] = @DocumentId
            );
        ELSE
            SELECT @CurrentRows = COUNT(*) FROM [linguistics].[tokens] 
            WHERE [sentence_id] IN (
                SELECT s.[sentence_id] FROM [linguistics].[sentences] s
                INNER JOIN [documents].[versions] v ON s.[document_version_id] = v.[version_id]
                WHERE v.[document_id] = @DocumentId
            );
        
        SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
        INSERT INTO @RowsDeleted VALUES ('linguistics.tokens', @CurrentRows, 2);
        SET @TotalRows += @CurrentRows;
        PRINT 'Tokens: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        
        -- 3. Lemmas (reference text_id)
        IF @DryRun = 0
            DELETE FROM [linguistics].[lemmas] 
            WHERE [text_id] IN (
                SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
                WHERE v.[document_id] = @DocumentId
            );
        ELSE
            SELECT @CurrentRows = COUNT(*) FROM [linguistics].[lemmas] 
            WHERE [text_id] IN (
                SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
                WHERE v.[document_id] = @DocumentId
            );
        
        SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
        INSERT INTO @RowsDeleted VALUES ('linguistics.lemmas', @CurrentRows, 3);
        SET @TotalRows += @CurrentRows;
        PRINT 'Lemmas: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        
        -- 4. Sentences
        IF @DryRun = 0
            DELETE FROM [linguistics].[sentences] 
            WHERE [document_version_id] IN (
                SELECT v.[version_id] FROM [documents].[versions] v 
                WHERE v.[document_id] = @DocumentId
            );
        ELSE
            SELECT @CurrentRows = COUNT(*) FROM [linguistics].[sentences] 
            WHERE [document_version_id] IN (
                SELECT v.[version_id] FROM [documents].[versions] v 
                WHERE v.[document_id] = @DocumentId
            );
        
        SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
        INSERT INTO @RowsDeleted VALUES ('linguistics.sentences', @CurrentRows, 4);
        SET @TotalRows += @CurrentRows;
        PRINT 'Sentences: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        
        -- 5. Document Analysis
        IF @DryRun = 0
            DELETE FROM [linguistics].[document_analysis] WHERE [document_id] = @DocumentId;
        ELSE
            SELECT @CurrentRows = COUNT(*) FROM [linguistics].[document_analysis] WHERE [document_id] = @DocumentId;
        
        SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
        INSERT INTO @RowsDeleted VALUES ('linguistics.document_analysis', @CurrentRows, 5);
        SET @TotalRows += @CurrentRows;
        PRINT 'Document analysis: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        
        -- === TRANSLATION DATA ===
        
        -- 6. Translations (references text through foreign keys)
        --IF @DryRun = 0
        --    DELETE FROM [dbo].[translations] 
        --    WHERE [source_text_id] IN (
        --        SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
        --        WHERE v.[document_id] = @DocumentId
        --    ) OR [translated_text_id] IN (
        --        SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
        --        WHERE v.[document_id] = @DocumentId
        --    );
        --ELSE
        --    SELECT @CurrentRows = COUNT(*) FROM [dbo].[translations] 
        --    WHERE [source_text_id] IN (
        --        SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
        --        WHERE v.[document_id] = @DocumentId
        --    ) OR [translated_text_id] IN (
        --        SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
        --        WHERE v.[document_id] = @DocumentId
        --    );
        
        SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
        INSERT INTO @RowsDeleted VALUES ('dbo.translations', @CurrentRows, 6);
        SET @TotalRows += @CurrentRows;
        PRINT 'Translations: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        
        -- 7. Translated Documents (if exists)
        IF EXISTS (SELECT 1 FROM INFORMATION_SCHEMA.TABLES WHERE TABLE_SCHEMA = 'documents' AND TABLE_NAME = 'translated')
        BEGIN
            IF @DryRun = 0
                DELETE FROM [documents].[translated] WHERE [document_id] = @DocumentId;
            ELSE
                SELECT @CurrentRows = COUNT(*) FROM [documents].[translated] WHERE [document_id] = @DocumentId;
            
            SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
            INSERT INTO @RowsDeleted VALUES ('documents.translated', @CurrentRows, 7);
            SET @TotalRows += @CurrentRows;
            PRINT 'Translated documents: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        END
        
        -- 8. Document Languages (if exists)
        IF EXISTS (SELECT 1 FROM INFORMATION_SCHEMA.TABLES WHERE TABLE_SCHEMA = 'dbo' AND TABLE_NAME = 'document_languages')
        BEGIN
            IF @DryRun = 0
                DELETE FROM [dbo].[document_languages] WHERE [document_id] = @DocumentId;
            ELSE
                SELECT @CurrentRows = COUNT(*) FROM [dbo].[document_languages] WHERE [document_id] = @DocumentId;
            
            SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
            INSERT INTO @RowsDeleted VALUES ('dbo.document_languages', @CurrentRows, 8);
            SET @TotalRows += @CurrentRows;
            PRINT 'Document languages: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        END
        
        -- === DOCUMENT STRUCTURE ===
        
        -- 9. Document Versions
        IF @DryRun = 0
            DELETE FROM [documents].[versions] WHERE [document_id] = @DocumentId;
        ELSE
            SELECT @CurrentRows = COUNT(*) FROM [documents].[versions] WHERE [document_id] = @DocumentId;
        
        SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
        INSERT INTO @RowsDeleted VALUES ('documents.versions', @CurrentRows, 9);
        SET @TotalRows += @CurrentRows;
        PRINT 'Document versions: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        
        -- 10. Orphaned Texts (only delete texts that are no longer referenced)
        IF @DryRun = 0
            DELETE FROM [documents].[texts] 
            WHERE [text_id] IN (
                SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
                WHERE v.[document_id] = @DocumentId
            )
            AND NOT EXISTS (
                SELECT 1 FROM [documents].[versions] v2 
                WHERE v2.[text_id] = [documents].[texts].[text_id]
            );
        ELSE
            SELECT @CurrentRows = COUNT(*) FROM [documents].[texts] 
            WHERE [text_id] IN (
                SELECT DISTINCT v.[text_id] FROM [documents].[versions] v 
                WHERE v.[document_id] = @DocumentId
            )
            AND NOT EXISTS (
                SELECT 1 FROM [documents].[versions] v2 
                WHERE v2.[text_id] = [documents].[texts].[text_id]
            );
        
        SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
        INSERT INTO @RowsDeleted VALUES ('documents.texts', @CurrentRows, 10);
        SET @TotalRows += @CurrentRows;
        PRINT 'Orphaned texts: ' + CAST(@CurrentRows AS VARCHAR(10)) + ' rows';
        
        -- 11. Finally, delete the document itself
        IF @DryRun = 0
            DELETE FROM [documents].[documents] WHERE [document_id] = @DocumentId;
        ELSE
            SELECT @CurrentRows = COUNT(*) FROM [documents].[documents] WHERE [document_id] = @DocumentId;
        
        SET @CurrentRows = ISNULL(@@ROWCOUNT, ISNULL(@CurrentRows, 0));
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
            ROW_NUMBER() OVER (ORDER BY DeletionOrder) as [Order],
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
        
        DECLARE @ErrorMessage NVARCHAR(4000) = ERROR_MESSAGE();
        DECLARE @ErrorSeverity INT = ERROR_SEVERITY();
        DECLARE @ErrorState INT = ERROR_STATE();
        DECLARE @ErrorLine INT = ERROR_LINE();
        
        PRINT 'Error occurred at line: ' + CAST(@ErrorLine AS VARCHAR(10));
        RAISERROR(@ErrorMessage, @ErrorSeverity, @ErrorState);
    END CATCH
END;
GO
/****** Object:  StoredProcedure [documents].[get_document_version_graph]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
CREATE PROCEDURE [documents].[get_document_version_graph]
    @doc_id UNIQUEIDENTIFIER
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
            CAST(v.version_id AS VARCHAR(MAX)) AS path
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
            vt.path + '>' + CAST(v.version_id AS VARCHAR(MAX))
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

GO
/****** Object:  StoredProcedure [documents].[single_delete_document]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
-- =============================================
-- Author:      Jeremy Carroll
-- Create date: 2025-08-15
-- Description: Deletes a single document only from  the table documents.documents
-- Parameters:
--   @doc_id - The unique identifier (GUID) for the document to be deleted.
-- =============================================
CREATE   PROCEDURE [documents].[single_delete_document]
    @doc_id UNIQUEIDENTIFIER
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
        DECLARE @ErrorMessage NVARCHAR(4000);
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
GO
/****** Object:  StoredProcedure [documents].[single_delete_text]    Script Date: 8/20/2025 9:01:03 PM ******/
SET ANSI_NULLS ON
GO
SET QUOTED_IDENTIFIER ON
GO
-- =============================================
-- Author:      Jeremy Carroll
-- Create date: 2025-08-15
-- Description: Deletes a single text only from  the table documents.texts
-- Parameters:
--   @doc_id - The unique identifier (GUID) for the document to be deleted.
-- =============================================
CREATE   PROCEDURE [documents].[single_delete_text]
    @text_id UNIQUEIDENTIFIER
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
        DECLARE @ErrorMessage NVARCHAR(4000);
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
GO
