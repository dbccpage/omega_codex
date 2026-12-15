if (-not $env:PGPASSWORD) {
    $securePgPassword = Read-Host -AsSecureString "Enter PostgreSQL password"
    $bstr = [System.Runtime.InteropServices.Marshal]::SecureStringToBSTR($securePgPassword)
    try {
        $env:PGPASSWORD = [System.Runtime.InteropServices.Marshal]::PtrToStringBSTR($bstr)
    }
    finally {
        [System.Runtime.InteropServices.Marshal]::ZeroFreeBSTR($bstr)
    }
}
$psqlPath = "C:\Program Files\PostgreSQL\18\bin\psql.exe"

# Drop and create database
Write-Host "Dropping existing llangwire database if exists..."
& $psqlPath -U postgres -h localhost -c "DROP DATABASE IF EXISTS llangwire;"

Write-Host "Creating llangwire database..."
& $psqlPath -U postgres -h localhost -c "CREATE DATABASE llangwire;"

Write-Host "Executing schema..."
& $psqlPath -U postgres -h localhost -d llangwire -f "C:\Users\a343o\source\repos\anomalon\.anomalon\sprints\132\artifacts\llangwire_pg18.sql"

Write-Host "Verifying tables..."
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT table_schema, table_name FROM information_schema.tables WHERE table_schema NOT IN ('pg_catalog', 'information_schema') ORDER BY table_schema, table_name;"

Write-Host "Verifying routines..."
& $psqlPath -U postgres -h localhost -d llangwire -c "SELECT routine_schema, routine_name, routine_type FROM information_schema.routines WHERE routine_schema NOT IN ('pg_catalog', 'information_schema') ORDER BY routine_schema, routine_name;"

Write-Host "Done!"
