if (-not $env:PGPASSWORD) {
    $securePassword = Read-Host -AsSecureString "Enter PostgreSQL password"
    $bstr = [Runtime.InteropServices.Marshal]::SecureStringToBSTR($securePassword)
    try {
        $env:PGPASSWORD = [Runtime.InteropServices.Marshal]::PtrToStringBSTR($bstr)
    }
    finally {
        [Runtime.InteropServices.Marshal]::ZeroFreeBSTR($bstr)
    }
}
$psqlPath = "C:\Program Files\PostgreSQL\18\bin\psql.exe"

Write-Host "=== Verifying Seed Data ==="
Write-Host ""

Write-Host "Languages:"
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT name, iso_code FROM lookups.languages ORDER BY name;"

Write-Host "Part of Speech (first 10):"
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT part_of_speech_id, name, abbreviation FROM lookups.part_of_speech ORDER BY part_of_speech_id LIMIT 10;"

Write-Host "Language Models (first 5):"
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT model_id, apimodelname FROM lookups.language_models LIMIT 5;"

Write-Host "Documents:"
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT document_id, created_date_utc FROM documents.documents;"

Write-Host "Versions:"
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT version_id, document_id, parent_version_id FROM documents.versions;"

Write-Host "Lemmas:"
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT citation_form, gender_code FROM linguistics.lemmas;"

Write-Host ""
Write-Host "=== Testing get_document_version_graph function ==="
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT * FROM documents.get_document_version_graph('ef9c14ea-2c6e-42bc-b947-b281984ed6a5');"

Write-Host ""
Write-Host "=== Schema Summary ==="
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT table_schema, COUNT(*) as table_count FROM information_schema.tables WHERE table_schema NOT IN ('pg_catalog', 'information_schema') GROUP BY table_schema ORDER BY table_schema;"
