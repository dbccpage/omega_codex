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
