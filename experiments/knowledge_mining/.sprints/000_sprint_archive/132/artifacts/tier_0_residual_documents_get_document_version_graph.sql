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
