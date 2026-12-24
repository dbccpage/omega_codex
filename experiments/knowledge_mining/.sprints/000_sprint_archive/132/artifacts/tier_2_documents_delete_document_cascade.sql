CREATE OR REPLACE FUNCTION documents.delete_document_cascade(
    p_document_id UUID,
    OUT deleted_rows_count INT,
    OUT deleted_tables_info TEXT,
    p_dry_run BOOLEAN DEFAULT false
)
RETURNS RECORD AS $$
DECLARE
    total_rows INT := 0;
    current_rows INT;
    document_id_string TEXT := p_document_id::TEXT;
    info_parts TEXT[] := '{}';
BEGIN
    IF NOT EXISTS (SELECT 1 FROM documents.documents WHERE document_id = p_document_id) THEN
        RAISE EXCEPTION 'Document with ID % does not exist', document_id_string;
    END IF;

    RAISE NOTICE 'Starting deletion process for document: %', document_id_string;

    IF p_dry_run THEN
        RAISE NOTICE '*** DRY RUN MODE - No actual deletions will occur ***';
    END IF;

    -- Delete in correct FK dependency order

    -- === LINGUISTIC ANALYSIS TABLES (depend on tokens) ===

    -- 1. Inflections (depend on lemmas)
    IF NOT p_dry_run THEN
        DELETE FROM linguistics.inflections
        WHERE lemma_id IN (
            SELECT l.lemma_id FROM linguistics.lemmas l
            JOIN documents.versions v ON l.text_id = v.text_id AND v.document_id = p_document_id
        );
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM linguistics.inflections
        WHERE lemma_id IN (
            SELECT l.lemma_id FROM linguistics.lemmas l
            JOIN documents.versions v ON l.text_id = v.text_id AND v.document_id = p_document_id
        );
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'linguistics.inflections: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Inflections: % rows', current_rows;

    -- 2. Lemmas (depend on tokens)
    IF NOT p_dry_run THEN
        DELETE FROM linguistics.lemmas
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM linguistics.lemmas
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'linguistics.lemmas: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Lemmas: % rows', current_rows;

    -- 3. Compound words
    IF NOT p_dry_run THEN
        DELETE FROM linguistics.compound_words
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM linguistics.compound_words
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'linguistics.compound_words: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Compound words: % rows', current_rows;

    -- 4. Coreference chains
    IF NOT p_dry_run THEN
        DELETE FROM linguistics.coreference_chains
        WHERE document_id = p_document_id;
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM linguistics.coreference_chains
        WHERE document_id = p_document_id;
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'linguistics.coreference_chains: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Coreference chains: % rows', current_rows;

    -- 5. Tokens
    IF NOT p_dry_run THEN
        DELETE FROM linguistics.tokens
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM linguistics.tokens
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'linguistics.tokens: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Tokens: % rows', current_rows;

    -- 6. Sentences
    IF NOT p_dry_run THEN
        DELETE FROM linguistics.sentences
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM linguistics.sentences
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'linguistics.sentences: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Sentences: % rows', current_rows;

    -- 7. Key phrases
    IF NOT p_dry_run THEN
        DELETE FROM part_of_speech.key_phrases
        WHERE document_id = p_document_id;
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM part_of_speech.key_phrases
        WHERE document_id = p_document_id;
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'part_of_speech.key_phrases: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Key phrases: % rows', current_rows;

    -- === DOCUMENT STRUCTURE ===

    -- 8. Texts (via versions)
    IF NOT p_dry_run THEN
        DELETE FROM documents.texts
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM documents.texts
        WHERE text_id IN (
            SELECT v.text_id FROM documents.versions v WHERE v.document_id = p_document_id
        );
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'documents.texts: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Texts: % rows', current_rows;

    -- 9. Document versions
    IF NOT p_dry_run THEN
        DELETE FROM documents.versions WHERE document_id = p_document_id;
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM documents.versions WHERE document_id = p_document_id;
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'documents.versions: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Document versions: % rows', current_rows;

    -- 10. Document itself
    IF NOT p_dry_run THEN
        DELETE FROM documents.documents WHERE document_id = p_document_id;
        GET DIAGNOSTICS current_rows = ROW_COUNT;
    ELSE
        SELECT COUNT(*) INTO current_rows FROM documents.documents WHERE document_id = p_document_id;
    END IF;
    current_rows := COALESCE(current_rows, 0);
    IF current_rows > 0 THEN
        info_parts := array_append(info_parts, 'documents.documents: ' || current_rows || ' rows');
    END IF;
    total_rows := total_rows + current_rows;
    RAISE NOTICE 'Documents: % rows', current_rows;

    -- Build output
    deleted_rows_count := total_rows;
    deleted_tables_info := array_to_string(info_parts, '; ');

    IF p_dry_run THEN
        RAISE NOTICE '*** DRY RUN COMPLETED - Rolling back ***';
        RAISE EXCEPTION 'DRY_RUN_ROLLBACK';
    ELSE
        RAISE NOTICE 'Cascade deletion committed: % total rows', total_rows;
    END IF;

EXCEPTION
    WHEN OTHERS THEN
        IF SQLERRM = 'DRY_RUN_ROLLBACK' THEN
            -- Dry run: set outputs before rollback
            deleted_rows_count := total_rows;
            deleted_tables_info := array_to_string(info_parts, '; ');
        ELSE
            RAISE;
        END IF;
END;
$$ LANGUAGE plpgsql;
