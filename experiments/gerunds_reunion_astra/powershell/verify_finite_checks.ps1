$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)
$OutDir = Split-Path -Parent $MyInvocation.MyCommand.Path

function Apply-Map([int[]]$map, [int]$x) { return $map[$x] }
function Compose-Map([int[]]$g, [int[]]$f) { return @($g[$f[0]], $g[$f[1]]) }
function Chi([int[]]$f, [int]$su, [int]$sv) {
  if ((Apply-Map $f $su) -eq $sv) { return 0 } else { return 1 }
}

$bijections = @(
  @{ name = "id";   map = @(0, 1); swap = 0 },
  @{ name = "swap"; map = @(1, 0); swap = 1 }
)

# 1. All 32 canonical Boolean cases for composition identity: chi(g o f; u, w) = chi(f; u, v) XOR chi(g; v, w)
$compCount = 0
$compPass = 0
foreach ($su in 0..1) {
  foreach ($sv in 0..1) {
    foreach ($sw in 0..1) {
      foreach ($f in $bijections) {
        foreach ($g in $bijections) {
          $compCount++
          $gf = Compose-Map $g.map $f.map
          $lhs = Chi $gf $su $sw
          $rhs = (Chi $f.map $su $sv) -bxor (Chi $g.map $sv $sw)
          if ($lhs -eq $rhs) { $compPass++ }
        }
      }
    }
  }
}

# 2. All 32 canonical Boolean cases for reindexing invariance: chi(p_v o f o p_u^-1; p_u(s_u), p_v(s_v)) = chi(f; s_u, s_v)
$reidxCount = 0
$reidxPass = 0
foreach ($su in 0..1) {
  foreach ($sv in 0..1) {
    foreach ($f in $bijections) {
      foreach ($pu in $bijections) {
        foreach ($pv in $bijections) {
          $reidxCount++
          # For 2-element bijections, p_u^-1 == p_u
          $fPrime = Compose-Map $pv.map (Compose-Map $f.map $pu.map)
          $lhs = Chi $fPrime (Apply-Map $pu.map $su) (Apply-Map $pv.map $sv)
          $rhs = Chi $f.map $su $sv
          if ($lhs -eq $rhs) { $reidxPass++ }
        }
      }
    }
  }
}

# 3. Counterexample 1: non-bijective alignment
$fSwap = @(1, 0)
$gConst1 = @(1, 1)
$gfNonBij = Compose-Map $gConst1 $fSwap
$nonBijC1 = Chi $fSwap 0 0     # 1 (crossed)
$nonBijC2 = Chi $gConst1 0 0   # 1 (crossed)
$nonBijComp = Chi $gfNonBij 0 0 # 1 (still crossed, != 1 XOR 1 = 0)

# 4. Counterexample 2: changed middle exercise (u=0, v=1, v'=0, w=1)
$idMap = @(0, 1)
$midC1 = Chi $idMap 0 1 # u->v: 1 (crossed)
$midC2 = Chi $idMap 0 1 # v'->w: 1 (crossed)
$midDirect = Chi $idMap 0 1 # u->w: 1 (crossed, != 1 XOR 1 = 0)

# 5. G04 3-row collision check
$g04Rows = @(
  @{ case = "his_left_with_right_foil";  input = "(r0, w)"; target = "X" },
  @{ case = "his_right_with_left_foil";  input = "(r0, w)"; target = "C" },
  @{ case = "literal_r0_no_src_reading"; input = "(r0, w)"; target = "N" }
)
$g04Decoders = @("X", "C", "N")
$g04ExactDecoderExists = $false
foreach ($d in $g04Decoders) {
  $ok = $true
  foreach ($row in $g04Rows) {
    if ($row.target -ne $d) { $ok = $false; break }
  }
  if ($ok) { $g04ExactDecoderExists = $true }
}

# 6. Enriched report q'(u) = (q(u), accent(u)) concordance bit recovery across all 8 (s_u, s_v, b_f) triples
$enrichedCount = 0
$enrichedPass = 0
foreach ($su in 0..1) {
  foreach ($sv in 0..1) {
    foreach ($bf in 0..1) {
      $enrichedCount++
      $chiDirect = ($su -bxor $bf -bxor $sv)
      $fMap = if ($bf -eq 0) { @(0, 1) } else { @(1, 0) }
      $chiFromFunc = Chi $fMap $su $sv
      if ($chiDirect -eq $chiFromFunc) { $enrichedPass++ }
    }
  }
}

$report = [ordered]@{
  checked_utc = ([DateTime]::UtcNow.ToString("o"))
  composition_32_cases = @{ total = $compCount; passed = $compPass; all_passed = ($compCount -eq 32 -and $compPass -eq 32) }
  reindexing_32_cases  = @{ total = $reidxCount; passed = $reidxPass; all_passed = ($reidxCount -eq 32 -and $reidxPass -eq 32) }
  counterexample_non_bijective = @{ chi_f = $nonBijC1; chi_g = $nonBijC2; chi_gf = $nonBijComp; breaks_xor_law = ($nonBijComp -ne ($nonBijC1 -bxor $nonBijC2)) }
  counterexample_changed_middle = @{ chi_uv = $midC1; chi_vprime_w = $midC2; chi_uw = $midDirect; breaks_xor_law = ($midDirect -ne ($midC1 -bxor $midC2)) }
  g04_three_row_collision = @{ distinct_inputs = 1; distinct_targets = 3; exact_decoder_exists = $g04ExactDecoderExists }
  enriched_report_concordance_8_cases = @{ total = $enrichedCount; passed = $enrichedPass; all_passed = ($enrichedCount -eq 8 -and $enrichedPass -eq 8) }
}

$json = $report | ConvertTo-Json -Depth 6
[IO.File]::WriteAllText((Join-Path $OutDir "finite_verification_receipt.json"), $json, $utf8)
Write-Output $json
