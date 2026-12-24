CREATE OR REPLACE FUNCTION documents.get_document_version_graph(p_doc_id UUID)
RETURNS TABLE (
    content TEXT,
    path_label TEXT
) AS $$
BEGIN
    RETURN QUERY
    WITH RECURSIVE version_tree AS (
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
            vt.path || '>' || CAST(v.version_id AS TEXT)
        FROM documents.versions v
        INNER JOIN documents.texts txt ON v.text_id = txt.text_id
        INNER JOIN version_tree vt ON v.parent_version_id = vt.version_id
        WHERE v.document_id = p_doc_id
    )
    SELECT
        vt.content,
        CASE
            WHEN vt.depth = 1 THEN 'Original Document'
            WHEN vt.depth = 2 THEN 'Translated Document'
            WHEN vt.depth = 3 THEN 'Parsed Document - JSON'
            ELSE 'Annotation ' || CAST(vt.depth - 3 AS TEXT)
        END AS path_label
    FROM version_tree vt
    ORDER BY vt.path;
END;
$$ LANGUAGE plpgsql;
