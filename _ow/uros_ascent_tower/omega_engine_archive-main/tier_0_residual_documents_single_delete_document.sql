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
