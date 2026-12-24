CREATE OR REPLACE FUNCTION documents.single_delete_document(p_doc_id UUID)
RETURNS void AS $$
BEGIN
    DELETE FROM documents.documents
    WHERE document_id = p_doc_id;
EXCEPTION WHEN OTHERS THEN
    RAISE;
END;
$$ LANGUAGE plpgsql;
