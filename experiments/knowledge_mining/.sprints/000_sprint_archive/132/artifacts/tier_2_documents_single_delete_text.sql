CREATE OR REPLACE FUNCTION documents.single_delete_text(p_text_id UUID)
RETURNS void AS $$
BEGIN
    DELETE FROM documents.texts
    WHERE text_id = p_text_id;
EXCEPTION WHEN OTHERS THEN
    RAISE;
END;
$$ LANGUAGE plpgsql;
