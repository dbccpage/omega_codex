CREATE OR REPLACE FUNCTION documents.delete_document(p_doc_id UUID)
RETURNS void AS $$
BEGIN
    -- Delete all texts associated with the document's versions
    DELETE FROM documents.texts
    WHERE text_id IN (
        SELECT v.text_id FROM documents.versions v
        WHERE v.document_id = p_doc_id
    );

    -- Delete all versions for the document
    DELETE FROM documents.versions
    WHERE document_id = p_doc_id;

    -- Delete the document itself
    DELETE FROM documents.documents
    WHERE document_id = p_doc_id;
EXCEPTION WHEN OTHERS THEN
    RAISE;
END;
$$ LANGUAGE plpgsql;
