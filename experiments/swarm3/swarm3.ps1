# swarm3: five seats on one claim. Two proposers (SOL, ASTRA) in parallel, your machine checks,
# a SOL falsifier per candidate (reads, never rewrites), an ASTRA integrator makes one candidate.
# Records kept apart (make-it-better contract): claim, evidence, run. Authority stays with
# Jeremy: nothing here changes a DAG status or merges anything.
# The key is read into memory only and never printed. PowerShell 5.1 safe (UTF-8 bytes).
param(
  [Parameter(Mandatory=$true)][string]$Problem,   # .md with CLAIM / SIZES / DONE
  [string]$Sol = "gpt-6.2-sol",                    # check exact names in the platform picker
  [string]$Astra = "gpt-6.2-astra",
  [string]$Effort = "high",                        # proposers and integrator
  [string]$FalsifierEffort = "medium",
  [int]$Rounds = 2,                                # ROUND_LIMIT
  [int]$MaxLaunches = 8,                           # every API call counts; round 1 = 5, later rounds = 2
  [int]$Minutes = 120,                             # one deadline for the whole run
  [string]$Out = "$PSScriptRoot\runs"
)
$ErrorActionPreference = "Stop"
$utf8 = New-Object Text.UTF8Encoding $false
$sha = New-Object Security.Cryptography.SHA256Managed
function H($s) { [BitConverter]::ToString($sha.ComputeHash($utf8.GetBytes([string]$s))).Replace("-","").Substring(0,16).ToLower() }
function W($p, $s) { [IO.File]::WriteAllText($p, [string]$s, $utf8) }
$envFile = "C:\Users\a343o\source\repos\omega_codex\.env"
$key = (Get-Content $envFile | Where-Object { $_ -match '^OPENAI_API_KEY=' } | Select-Object -First 1) -replace '^OPENAI_API_KEY=','' -replace '^["'']|["'']$',''
$system = [IO.File]::ReadAllText("$PSScriptRoot\system.md", $utf8)   # fixed prefix: OpenAI caches it
$task   = [IO.File]::ReadAllText($Problem, $utf8)
$runId  = (Get-Date -Format "yyyyMMdd-HHmm") + "-" + [IO.Path]::GetFileNameWithoutExtension($Problem) + "-" + (H ([guid]::NewGuid())).Substring(0,4)
$run = Join-Path $Out $runId; New-Item -ItemType Directory -Force $run, "$PSScriptRoot\cache" | Out-Null
$deadline = (Get-Date).AddMinutes($Minutes)
$R = [ordered]@{ run_id = $runId; claim_v1_sha = (H $task); system_sha = (H $system)
                 models = @{ sol = $Sol; astra = $Astra; effort = $Effort; falsifier_effort = $FalsifierEffort }
                 launches = 0; tokens_in = 0; tokens_cached = 0; tokens_out = 0; calls = @(); rounds = @(); stop = $null }
W "$run\claim_v1.md" $task      # frozen; a narrowed claim must call itself v2

# Send several requests in parallel. Each item: @{ model; text; tag; effort }. Returns texts in order.
function AskMany($items) {
  $out = @{}; $jobs = @(); $res = @()
  foreach ($it in $items) {
    $body = @{ model = $it.model; instructions = $system; input = $it.text; reasoning = @{ effort = $it.effort };
               max_output_tokens = 32000; prompt_cache_key = "omega-phase-kernels" } | ConvertTo-Json -Depth 6
    $h = H $body; $c = "$PSScriptRoot\cache\$h.md"
    if (Test-Path $c) { Write-Host "$($it.tag) cache hit"; $out[$it.tag] = [IO.File]::ReadAllText($c, $utf8); continue }
    if ($R.launches -ge $MaxLaunches -or (Get-Date) -gt $deadline) { throw "BUDGET_EXHAUSTED" }
    $R.launches++                                 # charged before dispatch; a failure stays charged
    $left = [Math]::Max(60, [int]($deadline - (Get-Date)).TotalSeconds)
    $jobs += Start-Job -ArgumentList $utf8.GetBytes($body), $key, $left, $it.tag, $c -ScriptBlock {
      param($bytes, $k, $left, $tag, $cachePath)
      [Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12
      try {
        $resp = Invoke-WebRequest -UseBasicParsing -Uri "https://api.openai.com/v1/responses" -Method Post `
          -Headers @{ Authorization = "Bearer $k" } -ContentType "application/json; charset=utf-8" -Body $bytes -TimeoutSec $left
        $json = (New-Object Text.UTF8Encoding $false).GetString($resp.RawContentStream.ToArray())
        @{ tag = $tag; ok = $true; json = $json; cache = $cachePath }
      } catch {
        $msg = $_.Exception.Message
        try { $sr = New-Object IO.StreamReader($_.Exception.Response.GetResponseStream()); $msg += " | " + $sr.ReadToEnd() } catch {}
        @{ tag = $tag; ok = $false; err = ($msg -replace [regex]::Escape($k),'<key>') } }
    }
  }
  if ($jobs.Count) { $res = $jobs | Wait-Job | Receive-Job; $jobs | Remove-Job }
  foreach ($x in @($res)) { if (-not $x) { continue }
    if (-not $x.ok) { throw "INFRASTRUCTURE_ERROR ($($x.tag)): $($x.err)" }
    $r = $x.json | ConvertFrom-Json
    $txt = (@($r.output) | Where-Object { $_.type -eq 'message' } | ForEach-Object { $_.content } | ForEach-Object { $_.text }) -join "`n"
    $u = $r.usage; $cached = [int]$u.input_tokens_details.cached_tokens
    $R.tokens_in += $u.input_tokens; $R.tokens_out += $u.output_tokens; $R.tokens_cached += $cached
    $R.calls += [ordered]@{ tag = $x.tag; model = $r.model; in = $u.input_tokens; cached = $cached; out = $u.output_tokens }
    Write-Host "$($x.tag) $($r.model) in $($u.input_tokens) (cached $cached) out $($u.output_tokens)"
    W $x.cache $txt; $out[$x.tag] = $txt }
  return @($items | ForEach-Object { $out[$_.tag] })
}
function Block($txt, $lang) { $m = [regex]::Matches([string]$txt, '```' + $lang + '\r?\n([\s\S]*?)```'); if ($m.Count) { $m[$m.Count-1].Groups[1].Value } else { $null } }

# Evidence: what the checks show, never more.
function Evidence($txt, $n) {
  $ErrorActionPreference = "Continue"
  $e = [ordered]@{ candidate_sha = (H $txt); rust = "absent"; rust_tests = 0; lean = "absent"; lean_axioms_ok = $null; log = "" }
  $rs = Block $txt "rust"
  if ($rs) { W "$run\r$n.rs" $rs; $e.rust_sha = H $rs
    $e.log += "== rustc --test`n" + (& rustc --edition 2021 --test "$run\r$n.rs" -o "$run\r$n.exe" 2>&1 | Out-String)
    if (Test-Path "$run\r$n.exe") { $o = (& "$run\r$n.exe" 2>&1 | Out-String); $e.log += $o
      $m = [regex]::Match($o, 'test result: (ok|FAILED)\. (\d+) passed; (\d+) failed')
      if ($m.Success -and $m.Groups[1].Value -eq "ok" -and [int]$m.Groups[2].Value -gt 0) { $e.rust = "pass"; $e.rust_tests = [int]$m.Groups[2].Value } else { $e.rust = "fail" }
    } else { $e.rust = "no_compile" } }
  $ln = Block $txt "lean"
  if ($ln) { W "$run\L$n.lean" $ln; $e.lean_sha = H $ln
    if (Get-Command lean -ErrorAction SilentlyContinue) {
      $o = (& lean "$run\L$n.lean" 2>&1 | Out-String); $e.log += "== lean`n$o"
      $bad = ($o -match 'error') -or ($ln -match 'sorry|native_decide|(?m)^\s*axiom ')
      $ax = @([regex]::Matches($o, "depends on axioms: \[([^\]]*)\]") | ForEach-Object { $_.Groups[1].Value -split ',\s*' })
      $e.lean_axioms_ok = -not ($ax | Where-Object { $_ -and $_ -notin @('propext','Quot.sound') })
      $e.lean = if ($bad) { "fail" } elseif ($o -notmatch 'depends on axioms|does not depend on any axioms') { "no_axiom_print" } else { "pass" }
    } else { $e.lean = "not_run" } }
  W "$run\evidence$n.txt" $e.log; return $e
}
function Record($txt) { $j = Block $txt "json"; if ($j) { try { return ($j | ConvertFrom-Json) } catch {} }; return $null }
# Verdict rule: only evidence moves a verdict. REFUTED needs a counterexample the Rust test replays.
function Admit($rec, $e) {
  if (-not $rec) { return "UNKNOWN (no record block)" }
  $v = [string]$rec.verdict
  if ($v -eq "REFUTED") { if ($rec.counterexample -and $e.rust -eq "pass") { return "COUNTEREXAMPLE (replayed by the Rust test)" } else { return "PROOF_GAP (refutation claimed, no replayed witness)" } }
  if ($v -eq "ESTABLISHED") {
    if ($e.lean -eq "pass" -and $e.lean_axioms_ok -and $e.rust -eq "pass") { return "ESTABLISHED: Lean + Rust (scope: $($rec.scope))" }
    if ($e.rust -eq "pass") { return "CHECKED ONLY on the stated finite scope: $($rec.scope)" }
    return "IMPLEMENTATION_FAIL (claimed established, checks do not pass)" }
  return "UNKNOWN ($v)"
}
function Short($e) { "rust=$($e.rust) ($($e.rust_tests) tests), lean=$($e.lean), axioms_ok=$($e.lean_axioms_ok)" }

$rec = "End with a ```json block: {`"verdict`": `"ESTABLISHED|REFUTED|UNKNOWN`", `"claim_version`": `"v1, or v2 (narrowed: how)`", `"scope`": `"exactly what the checks cover`", `"counterexample`": null or the witness, `"terms`": [...], `"blockers`": [new prerequisites found], `"statement500`": `"...`"}"
$fal = "ROLE: falsifier. Read the frozen candidate and its real check output. Do not rewrite it. Find what is wrong: " +
       "a Lean statement weaker or stronger than the claim, hidden hypotheses, a Rust test that checks something else or is trivial, " +
       "a finite check presented as universal, a narrowed claim passed off as v1. A refutation needs a counterexample the Rust " +
       "test can replay; a missing step without a witness is a PROOF_GAP. Reply with numbered findings, each marked FATAL or FIXABLE."
try {
  # Round 1: two independent proposals, in parallel, from different angles.
  $p = AskMany @(
    @{ model = $Sol;   effort = $Effort; tag = "P1-SOL";   text = "ROLE: proposer A. Go for the most direct proof.`n$task`n$rec" },
    @{ model = $Astra; effort = $Effort; tag = "P2-ASTRA"; text = "ROLE: proposer B. Search for a counterexample first at small size, then prove what survives.`n$task`n$rec" })
  W "$run\r1_P1_sol.md" $p[0]; W "$run\r1_P2_astra.md" $p[1]
  $cands = @($p[0], $p[1]); $names = @("A", "B"); $seen = @{}
  for ($i = 1; $i -le $Rounds; $i++) {
    $ev = @(); for ($j = 0; $j -lt $cands.Count; $j++) { $ev += Evidence $cands[$j] "$i$($names[$j])" }
    foreach ($e in $ev) { if ($seen.ContainsKey($e.candidate_sha)) { $R.stop = "STALLED (candidate repeats)" }; $seen[$e.candidate_sha] = 1 }
    $R.rounds += [ordered]@{ round = $i; candidates = @(for ($j = 0; $j -lt $cands.Count; $j++) { [ordered]@{ name = $names[$j]; evidence = $ev[$j]; admitted = (Admit (Record $cands[$j]) $ev[$j]) } }) }
    if ($R.stop) { break }
    # Falsifiers, one per candidate, in parallel; they write nothing but findings.
    $f = AskMany @(for ($j = 0; $j -lt $cands.Count; $j++) {
      @{ model = $Sol; effort = $FalsifierEffort; tag = "F$i$($names[$j])-SOL"
         text = "$fal`n`nCLAIM v1:`n$task`n`nCANDIDATE $($names[$j]):`n$($cands[$j])`n`nCHECK OUTPUT (our machine):`n$($ev[$j].log)" } })
    for ($j = 0; $j -lt $cands.Count; $j++) { W "$run\r$($i)_F$($names[$j]).md" $f[$j] }
    # Integrator: one writer makes one candidate from the survivors and the findings.
    $packet = ""; for ($j = 0; $j -lt $cands.Count; $j++) {
      $packet += "`n`n=== CANDIDATE $($names[$j]) [$(Short $ev[$j])]`n$($cands[$j])`n=== FALSIFIER ON $($names[$j])`n$($f[$j])`n=== CHECK OUTPUT $($names[$j])`n$($ev[$j].log)" }
    $x = AskMany @(@{ model = $Astra; effort = $Effort; tag = "X$i-ASTRA"
      text = "ROLE: integrator, the only writer. Build ONE candidate from what survives below. Fix every FIXABLE finding, drop what is FATAL. " +
             "Keep claim v1 unchanged; if you narrow, call it v2 and say how. A refutation needs a replayed counterexample. " +
             "Give the full answer: proof, one ```rust block, one ```lean block if it fits Lean core, terms, 500-character statement.`n$rec`n`nCLAIM v1:`n$task$packet" })
    W "$run\r$($i)_X_astra.md" $x[0]
    $cands = @($x[0]); $names = @("X$i")
  }
  if (-not $R.stop) { $R.stop = "ROUND_LIMIT" }
} catch { $R.stop = [string]$_.Exception.Message }
if ($cands) { $eF = Evidence $cands[0] "F"; $recF = Record $cands[0]
  $R.final = [ordered]@{ candidate_sha = $eF.candidate_sha; evidence = $eF; record = $recF; admitted = (Admit $recF $eF) } }
W "$run\run.json" ($R | ConvertTo-Json -Depth 8)
Write-Host "`nRUN $runId  stop: $($R.stop)  launches: $($R.launches)/$MaxLaunches  tokens in/cached/out: $($R.tokens_in)/$($R.tokens_cached)/$($R.tokens_out)"
if ($R.final) { Write-Host "ADMITTED: $($R.final.admitted)  [$(Short $R.final.evidence)]" }
Write-Host "Files: $run"
