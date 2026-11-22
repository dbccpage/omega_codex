$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)
$OutDir = Split-Path -Parent $MyInvocation.MyCommand.Path

# 1. Two-look figure/foil card check (G03_addendum line 150 & REVIEW_G01_G03 §7)
$lookStates = @(
  @{ name = "SelL_FoilR";              word = "L"; licensed = $true;  figure = "L"; bit_foil = 1 },
  @{ name = "SelR_FoilL";              word = "R"; licensed = $true;  figure = "R"; bit_foil = 1 },
  @{ name = "ChoseL_NoFoil";           word = "L"; licensed = $false; figure = "";  bit_foil = 0 },
  @{ name = "ChoseR_NoFoil";           word = "R"; licensed = $false; figure = "";  bit_foil = 0 },
  @{ name = "Unlicensed_Nonselective"; word = "N"; licensed = $false; figure = "";  bit_foil = 0 }
)

$twoLookTotal = 0
$twoLookNone = 0
$twoLookSome = 0
$lrFibreCollisions = @()
$o1SelLFoilROutcomes = @{ some0 = 0; some1 = 0; none = 0 }

# Under pre-fixed identity alignment F = id_{L,R}
foreach ($o1 in $lookStates) {
  foreach ($o2 in $lookStates) {
    $twoLookTotal++
    if ($o1.licensed -and $o2.licensed) {
      $twoLookSome++
      $chi = if ($o1.figure -eq $o2.figure) { 0 } else { 1 }
    } else {
      $twoLookNone++
      $chi = $null
    }
    if ($o1.word -eq "L" -and $o2.word -eq "R") {
      $lrFibreCollisions += [ordered]@{ o1 = $o1.name; o2 = $o2.name; chi = $chi }
    }
    if ($o1.name -eq "SelL_FoilR") {
      if ($null -eq $chi) { $o1SelLFoilROutcomes.none++ }
      elseif ($chi -eq 0) { $o1SelLFoilROutcomes.some0++ }
      else { $o1SelLFoilROutcomes.some1++ }
    }
  }
}

$lrTargets = @($lrFibreCollisions | ForEach-Object { if ($null -eq $_.chi) { "None" } else { "Some($($_.chi))" } } | Select-Object -Unique)
$wordPairDecoderExists = ($lrTargets.Count -le 1)

# With 1 extra bit per look (bit_foil = 1 iff licensed figure/foil) on all pairs:
# Check that every ((w1,b1), (w2,b2)) fibre is constant in chi
$enrichedByWordAndFoil = @{}
foreach ($o1 in $lookStates) {
  foreach ($o2 in $lookStates) {
    $key = "$($o1.word):$($o1.bit_foil)|$($o2.word):$($o2.bit_foil)"
    $val = if ($o1.licensed -and $o2.licensed) { if ($o1.figure -eq $o2.figure) { "Some(0)" } else { "Some(1)" } } else { "None" }
    if (-not $enrichedByWordAndFoil.ContainsKey($key)) { $enrichedByWordAndFoil[$key] = @() }
    if ($enrichedByWordAndFoil[$key] -notcontains $val) { $enrichedByWordAndFoil[$key] += $val }
  }
}
$enrichedWordFoilDecodes = (@($enrichedByWordAndFoil.Values | Where-Object { $_.Count -gt 1 }).Count -eq 0)

# 2. G06 tonal-bridge vs outline-only 3-outcome check (REVIEW_G04_G07 §3/§4)
$g06Outcomes = @(
  @{ name = "ConspicuousByPaleness";  entry_premises = "centre_fig,left_foil,left_darker"; predicted_sign = "+"; tonal_bridge = $true;  status = "holds" },
  @{ name = "ConspicuousOnlyByOutline"; entry_premises = "centre_fig,left_foil,left_darker"; predicted_sign = "+"; tonal_bridge = $false; status = "countercase_to_bridge" },
  @{ name = "NoWarrantedJudgement";   entry_premises = "centre_fig,left_foil,left_darker"; predicted_sign = $null; tonal_bridge = $null; status = "epistemic_open" }
)
$g06EnrichedSigns = @(
  @{ byte = "card_centre_selected"; foil_side = "left_dark";  apparent_order = "left < centre";  predicted_sign = "+" },
  @{ byte = "card_centre_selected"; foil_side = "right_light"; apparent_order = "centre < right"; predicted_sign = "-" }
)
$g06FoilBitDecodes = (@($g06EnrichedSigns | Group-Object { "$($_.byte)|$($_.foil_side)" } | Where-Object { @($_.Group.predicted_sign | Select-Object -Unique).Count -gt 1 }).Count -eq 0)

# 3. G04 truthful-tag positive control (REVIEW_G04_G07 §1/§2)
$g04Cases = @(
  @{ source = "LeftStoodOut";                q = "(r0,w)"; tag_1bit = "L"; tag_3val = "L";     verdict = "Crossed" },
  @{ source = "RightStoodOut";               q = "(r0,w)"; tag_1bit = "R"; tag_3val = "R";     verdict = "Concordant" },
  @{ source = "NoOriginatingReadingOccurred"; q = "(r0,w)"; tag_1bit = $null; tag_3val = "Empty"; verdict = "NoSourceComparison" }
)
$g04OneBitPresentOk = (@($g04Cases | Where-Object { $null -ne $_.tag_1bit } | Group-Object { "$($_.q)|$($_.tag_1bit)" } | Where-Object { @($_.Group.verdict | Select-Object -Unique).Count -gt 1 }).Count -eq 0)
$g04ThreeValOk = (@($g04Cases | Group-Object { "$($_.q)|$($_.tag_3val)" } | Where-Object { @($_.Group.verdict | Select-Object -Unique).Count -gt 1 }).Count -eq 0)

# 4. G05 CHSH 16-row table, 2 - S = 4 m_- certificate, postselection, and flat causal margin
$rows16 = @()
$plus2Count = 0
$minus2Count = 0
foreach ($a0 in @(-1, 1)) {
  foreach ($a1 in @(-1, 1)) {
    foreach ($b0 in @(-1, 1)) {
      foreach ($b1 in @(-1, 1)) {
        $g = $a0 * ($b0 + $b1) + $a1 * ($b0 - $b1)
        if ($g -eq 2) { $plus2Count++ }
        elseif ($g -eq -2) { $minus2Count++ }
        else { throw "Unexpected g(t)=$g" }
        $rows16 += [ordered]@{ a0 = $a0; a1 = $a1; b0 = $b0; b1 = $b1; g = $g }
      }
    }
  }
}
# Test certificate 2*W - sum(w_t * g(t)) == 4 * sum_{g=-2}(w_t) across varied integer weightings
$certTrials = @(
  @(1,1,1,1, 1,1,1,1, 1,1,1,1, 1,1,1,1),
  @(3,0,2,5, 0,1,4,0, 2,2,1,0, 0,7,1,3),
  @(10,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0),
  @(0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,9)
)
$certAllHold = $true
foreach ($wVec in $certTrials) {
  $W = 0L; $Snum = 0L; $mMinusNum = 0L
  for ($idx = 0; $idx -lt 16; $idx++) {
    $wi = [long]$wVec[$idx]
    $gi = [long]$rows16[$idx].g
    $W += $wi
    $Snum += $wi * $gi
    if ($gi -eq -2) { $mMinusNum += $wi }
  }
  if ((2L * $W - $Snum) -ne (4L * $mMinusNum) -or $mMinusNum -lt 0L) {
    $certAllHold = $false
  }
}

# Postselection counterexample (REVIEW_G04_G07 §3):
# Keep only double clicks: E = (1, 1, 1, -1) -> S = 4; double-click rate = 1/4 per setting pair
# Keep all scheduled trials: E = (1/2, 1/2, 1/2, 0) -> S = 3/2 (using scaled integer denominator 2)
$selE = @(1, 1, 1, -1)
$selS = $selE[0] + $selE[1] + $selE[2] - $selE[3] # 4
$allE_num = @(1, 1, 1, 0) # / 2
$allS_num = $allE_num[0] + $allE_num[1] + $allE_num[2] - $allE_num[3] # 3 -> 3/2

# Flat-spacetime causal margin in exact bigint arithmetic:
# margin = 1198 / 299792458 - 9 / 10000000
$d = [bigint]1198
$c = [bigint]299792458
$dt_num = [bigint]9
$dt_den = [bigint]10000000
$margin_num = $d * $dt_den - $dt_num * $c
$margin_den = $c * $dt_den
# Compare margin_num / margin_den > 309 / 100000000  <=>  margin_num * 100000000 > 309 * margin_den
$thresh_num = [bigint]309
$thresh_den = [bigint]100000000
$gt_3_09_us = ($margin_num * $thresh_den) -gt ($thresh_num * $margin_den)
# Also check < 3.10 us (310 / 100000000)
$lt_3_10_us = ($margin_num * $thresh_den) -lt ([bigint]310 * $margin_den)

# 5. Pinned Neon G07 passage-map & engine-gate checks:
# WalkHolonomy.reunion: direct = 40, twoStep = 2, difference = 38.
# Check Q_m(direct) == Q_m(twoStep) <=> (40 mod m) == (2 mod m) for m in 1..80
$collidingModuli = @()
foreach ($m in 1..80) {
  if ((40 % $m) -eq (2 % $m)) { $collidingModuli += $m }
}
$divisorsOf38 = @(1, 2, 19, 38)
$collidingMatchesDiv38 = (($collidingModuli -join ",") -eq ($divisorsOf38 -join ","))
$m4Direct = 40 % 4
$m4TwoStep = 2 % 4
$m4Winded = 44 % 4
$m4SeparatesPairButCollides44 = ($m4Direct -ne $m4TwoStep) -and ($m4Direct -eq $m4Winded)

# EngineObstructionGate.decideTable on G04 3-row table: q = [0, 0, 0], a = [1, 0, -1]
$g04Q = @(0, 0, 0)
$g04A = @(1, 0, -1)
$lexFirstCollision = $null
for ($i = 0; $i -lt $g04Q.Count; $i++) {
  for ($j = $i + 1; $j -lt $g04Q.Count; $j++) {
    if ($g04Q[$i] -eq $g04Q[$j] -and $g04A[$i] -ne $g04A[$j]) {
      $lexFirstCollision = @($i, $j)
      break
    }
  }
  if ($null -ne $lexFirstCollision) { break }
}

$allPassed = (
  $twoLookTotal -eq 25 -and
  $twoLookNone -eq 21 -and
  $twoLookSome -eq 4 -and
  $lrFibreCollisions.Count -eq 4 -and
  (-not $wordPairDecoderExists) -and
  $enrichedWordFoilDecodes -and
  $o1SelLFoilROutcomes.some0 -eq 1 -and $o1SelLFoilROutcomes.some1 -eq 1 -and $o1SelLFoilROutcomes.none -eq 3 -and
  $g06FoilBitDecodes -and
  $g04OneBitPresentOk -and
  $g04ThreeValOk -and
  $rows16.Count -eq 16 -and $plus2Count -eq 8 -and $minus2Count -eq 8 -and
  $certAllHold -and
  $selS -eq 4 -and $allS_num -eq 3 -and
  $gt_3_09_us -and $lt_3_10_us -and
  $collidingMatchesDiv38 -and $m4SeparatesPairButCollides44 -and
  ($lexFirstCollision -join ",") -eq "0,1"
)

$receipt = [ordered]@{
  checked_utc = ([DateTime]::UtcNow.ToString("o"))
  all_passed = $allPassed
  two_look_card_check = [ordered]@{
    total_pairs = $twoLookTotal
    licensed_pairs = $twoLookSome
    unlicensed_pairs = $twoLookNone
    lr_word_fibre_count = $lrFibreCollisions.Count
    lr_word_fibre_targets = $lrTargets
    exact_word_pair_decoder_exists = $wordPairDecoderExists
    enriched_word_and_foil_bit_decodes = $enrichedWordFoilDecodes
    o1_SelL_FoilR_next_outcomes = $o1SelLFoilROutcomes
  }
  g06_tonal_bridge_outcomes = [ordered]@{
    outcomes = $g06Outcomes
    foil_bit_repairs_predicted_sign = $g06FoilBitDecodes
  }
  g04_truthful_tag_control = [ordered]@{
    one_bit_repairs_two_source_present_cases = $g04OneBitPresentOk
    three_valued_tag_repairs_all_three_cases = $g04ThreeValOk
  }
  g05_chsh_exact_checks = [ordered]@{
    total_deterministic_rows = $rows16.Count
    plus2_rows = $plus2Count
    minus2_rows = $minus2Count
    certificate_2_minus_S_eq_4_m_minus_holds = $certAllHold
    postselection_selected_S = $selS
    postselection_all_trials_S = "3/2"
    flat_margin_exact_rational = "$margin_num / $margin_den"
    flat_margin_gt_3_09_us = $gt_3_09_us
    flat_margin_lt_3_10_us = $lt_3_10_us
  }
  neon_g07_passage_map_checks = [ordered]@{
    moduli_1_to_80_colliding_40_and_2 = $collidingModuli
    matches_exact_divisors_of_38 = $collidingMatchesDiv38
    m4_direct = $m4Direct
    m4_twoStep = $m4TwoStep
    m4_winded_44 = $m4Winded
    m4_separates_pair_but_collides_44 = $m4SeparatesPairButCollides44
    engine_gate_g04_lex_first_min_residue = $lexFirstCollision
  }
}

$json = $receipt | ConvertTo-Json -Depth 8
[IO.File]::WriteAllText((Join-Path $OutDir "g04_g07_and_neon_receipt.json"), $json, $utf8)
Write-Output $json
if (-not $allPassed) { throw "One or more finite checks failed!" }
