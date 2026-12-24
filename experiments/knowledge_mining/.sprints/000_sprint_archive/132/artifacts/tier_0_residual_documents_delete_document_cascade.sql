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
