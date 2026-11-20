$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)
$OutDir = Split-Path -Parent $MyInvocation.MyCommand.Path

# Exact rational helpers over System.Numerics.BigInteger
function New-Rat([bigint]$n, [bigint]$d) {
  if ($d -eq [bigint]0) { throw "Division by zero in New-Rat" }
  if ($d -lt [bigint]0) { $n = -$n; $d = -$d }
  $g = [bigint]::GreatestCommonDivisor([bigint]::Abs($n), $d)
  return @{ n = ($n / $g); d = ($d / $g) }
}
function Add-Rat($a, $b) { return New-Rat ($a.n * $b.d + $b.n * $a.d) ($a.d * $b.d) }
function Sub-Rat($a, $b) { return New-Rat ($a.n * $b.d - $b.n * $a.d) ($a.d * $b.d) }
function Mul-Rat($a, $b) { return New-Rat ($a.n * $b.n) ($a.d * $b.d) }
function Eq-Rat($a, $b)  { return ($a.n * $b.d) -eq ($b.n * $a.d) }
function Gt-Rat($a, $b)  { return ($a.n * $b.d) -gt ($b.n * $a.d) }
function Lt-Rat($a, $b)  { return ($a.n * $b.d) -lt ($b.n * $a.d) }
function Fmt-Rat($a)     { if ($a.d -eq [bigint]1) { return "$($a.n)" } else { return "$($a.n)/$($a.d)" } }

# Group 1 & 2 & 3: G03 composition (32/32), reindexing (32/32), enriched concordance (8/8 + 32/32)
function Apply-Map([int[]]$map, [int]$x) { return $map[$x] }
function Compose-Map([int[]]$g, [int[]]$f) { return @($g[$f[0]], $g[$f[1]]) }
function Chi([int[]]$f, [int]$su, [int]$sv) { if ((Apply-Map $f $su) -eq $sv) { return 0 } else { return 1 } }

$bijections = @(
  @{ name = "id";   map = @(0, 1) },
  @{ name = "swap"; map = @(1, 0) }
)

$compTotal = 0; $compPass = 0
foreach ($su in 0..1) {
  foreach ($sv in 0..1) {
    foreach ($sw in 0..1) {
      foreach ($f in $bijections) {
        foreach ($g in $bijections) {
          $compTotal++
          $gf = Compose-Map $g.map $f.map
          $lhs = Chi $gf $su $sw
          $rhs = (Chi $f.map $su $sv) -bxor (Chi $g.map $sv $sw)
          if ($lhs -eq $rhs) { $compPass++ }
        }
      }
    }
  }
}

$reidxTotal = 0; $reidxPass = 0
foreach ($su in 0..1) {
  foreach ($sv in 0..1) {
    foreach ($f in $bijections) {
      foreach ($au in $bijections) {
        foreach ($av in $bijections) {
          $reidxTotal++
          # On 2-element sets, a_u^-1 = a_u
          $fPrime = Compose-Map $av.map (Compose-Map $f.map $au.map)
          $lhs = Chi $fPrime (Apply-Map $au.map $su) (Apply-Map $av.map $sv)
          $rhs = Chi $f.map $su $sv
          if ($lhs -eq $rhs) { $reidxPass++ }
        }
      }
    }
  }
}

# Canonical 8 anchored cases (b_u = id, b_v = id) + all 32 arbitrary anchoring bijections (F b_u = b_v f)
$enr8Total = 0; $enr8Pass = 0
foreach ($su in 0..1) {
  foreach ($sv in 0..1) {
    foreach ($f in $bijections) {
      $enr8Total++
      $dF = if ((Apply-Map $f.map $su) -ne $sv) { 1 } else { 0 }
      if ($dF -eq (Chi $f.map $su $sv)) { $enr8Pass++ }
    }
  }
}
$enr32Total = 0; $enr32Pass = 0
foreach ($su in 0..1) {
  foreach ($sv in 0..1) {
    foreach ($f in $bijections) {
      foreach ($bu in $bijections) {
        foreach ($bv in $bijections) {
          $enr32Total++
          $au = Apply-Map $bu.map $su
          $av = Apply-Map $bv.map $sv
          # Compatibility term: F o b_u = b_v o f  =>  F = b_v o f o b_u^-1
          $fPublic = Compose-Map $bv.map (Compose-Map $f.map $bu.map)
          $dF = if ((Apply-Map $fPublic $au) -ne $av) { 1 } else { 0 }
          if ($dF -eq (Chi $f.map $su $sv)) { $enr32Pass++ }
        }
      }
    }
  }
}

# Group 4: Both weakening counterexamples
$fId = @(0, 1)
$gConst1 = @(1, 1)
$gfNonBij = Compose-Map $gConst1 $fId
# u=0, v=1, w=0, f=id, g=const(1): chi(f;u,v)=1, chi(g;v,w)=1, chi(gf;u,w)=1 != 0
$nb_chi_f = Chi $fId 0 1
$nb_chi_g = Chi $gConst1 1 0
$nb_chi_gf = Chi $gfNonBij 0 0
$nb_breaks = ($nb_chi_gf -ne ($nb_chi_f -bxor $nb_chi_g))

# Changed middle: u=0, v=0, v'=1, w=0, f=id, g=id
$cm_chi_uv = Chi $fId 0 0
$cm_chi_vp_w = Chi $fId 1 0
$cm_chi_uw = Chi $fId 0 0
$cm_breaks = ($cm_chi_uw -ne ($cm_chi_uv -bxor $cm_chi_vp_w))

# Group 5: G04 fixed-input collision & truthful-tag repair
$g04Rows = @(
  [ordered]@{ case = "HisLeftStoodOut";            q = "(r0, w)"; tag_1bit = "L";   tag_3val = "L";     target = "Crossed" },
  [ordered]@{ case = "HisRightStoodOut";           q = "(r0, w)"; tag_1bit = "R";   tag_3val = "R";     target = "Concordant" },
  [ordered]@{ case = "NoOriginatingReadingOccurred"; q = "(r0, w)"; tag_1bit = $null; tag_3val = "Empty"; target = "NoSourceComparison" }
)
$g04RestrictedTargets = @($g04Rows.target | Select-Object -Unique)
$g04ExactDecoderExists = ($g04RestrictedTargets.Count -le 1)
$g04OneBitRepairsPresent = (@($g04Rows | Where-Object { $null -ne $_.tag_1bit } | Group-Object { "$($_.q)|$($_.tag_1bit)" } | Where-Object { @($_.Group.target | Select-Object -Unique).Count -gt 1 }).Count -eq 0)
$g04ThreeValRepairsAll = (@($g04Rows | Group-Object { "$($_.q)|$($_.tag_3val)" } | Where-Object { @($_.Group.target | Select-Object -Unique).Count -gt 1 }).Count -eq 0)

# Group 6: Stipulated 5-state two-look card fixture
$lookStates = @(
  @{ name = "SelL_FoilR";              word = "L"; licensed = $true;  figure = "L"; foil_given = 1 },
  @{ name = "SelR_FoilL";              word = "R"; licensed = $true;  figure = "R"; foil_given = 1 },
  @{ name = "ChoseL_NoFoil";           word = "L"; licensed = $false; figure = "";  foil_given = 0 },
  @{ name = "ChoseR_NoFoil";           word = "R"; licensed = $false; figure = "";  foil_given = 0 },
  @{ name = "Unlicensed_Nonselective"; word = "N"; licensed = $false; figure = "";  foil_given = 0 }
)
$tlTotal = 0; $tlLicensed = 0; $tlUnlicensed = 0
$lrFibre = @()
$wordFibres = @{}
$enrichedFibres = @{}
foreach ($o1 in $lookStates) {
  foreach ($o2 in $lookStates) {
    $tlTotal++
    if ($o1.licensed -and $o2.licensed) {
      $tlLicensed++
      $out = if ($o1.figure -eq $o2.figure) { "Some(0)" } else { "Some(1)" }
    } else {
      $tlUnlicensed++
      $out = "None"
    }
    if ($o1.word -eq "L" -and $o2.word -eq "R") {
      $lrFibre += [ordered]@{ o1 = $o1.name; o2 = $o2.name; target = $out }
    }
    $wk = "$($o1.word)|$($o2.word)"
    if (-not $wordFibres.ContainsKey($wk)) { $wordFibres[$wk] = @() }
    if ($wordFibres[$wk] -notcontains $out) { $wordFibres[$wk] += $out }

    $ek = "$($o1.word):$($o1.foil_given)|$($o2.word):$($o2.foil_given)"
    if (-not $enrichedFibres.ContainsKey($ek)) { $enrichedFibres[$ek] = @() }
    if ($enrichedFibres[$ek] -notcontains $out) { $enrichedFibres[$ek] += $out }
  }
}
$lrTargets = @($lrFibre.target | Select-Object -Unique)
$wordOnlyDecodes = (@($wordFibres.Values | Where-Object { $_.Count -gt 1 }).Count -eq 0)
$foilBitDecodes = (@($enrichedFibres.Values | Where-Object { $_.Count -gt 1 }).Count -eq 0)

# Group 7: Corrected G06 stipulated 3-case table (Review Section 3.2 repair)
# Keeping predicted_sign = "+" in NoWarrantedJudgement when entry premises remain assumed for that case,
# while keeping experienced_manner_judgement and tonal_bridge null, and keeping arithmetic separate from open judgement.
$g06CorrectedTable = @(
  [ordered]@{
    name = "ConspicuousByPaleness"
    entry_premises = "centre_fig,left_foil,left_darker"
    entry_premises_status = "assumed_for_this_case"
    predicted_sign = "+"
    experienced_manner_judgement = "+"
    tonal_bridge = "supported_in_case"
    status = "stipulated_consistent"
  },
  [ordered]@{
    name = "ConspicuousOnlyByOutline"
    entry_premises = "centre_fig,left_foil,left_darker"
    entry_premises_status = "assumed_for_this_case"
    predicted_sign = "+"
    experienced_manner_judgement = "0_or_-"
    tonal_bridge = "falsified_in_case"
    status = "stipulated_falsifier"
  },
  [ordered]@{
    name = "NoWarrantedJudgement"
    entry_premises = "centre_fig,left_foil,left_darker"
    entry_premises_status = "assumed_for_this_case"
    predicted_sign = "+"
    experienced_manner_judgement = $null
    tonal_bridge = $null
    status = "epistemic_open"
  }
)
$g06SignConsistentAcrossGrantedCases = ((@($g06CorrectedTable.predicted_sign | Select-Object -Unique) -join ",") -eq "+")
$g06OpenRowHasNoNullSignConflict = (
  $g06CorrectedTable[2].predicted_sign -eq "+" -and
  $null -eq $g06CorrectedTable[2].experienced_manner_judgement -and
  $null -eq $g06CorrectedTable[2].tonal_bridge -and
  $g06CorrectedTable[2].entry_premises_status -eq "assumed_for_this_case"
)
$g06FoilSignFlipControl = @(
  @{ byte = "card_centre_selected"; foil_side = "left_dark";  order = "left < centre";  predicted_sign = "+" },
  @{ byte = "card_centre_selected"; foil_side = "right_light"; order = "centre < right"; predicted_sign = "-" }
)
$g06FoilBitDecodes = (@($g06FoilSignFlipControl | Group-Object { "$($_.byte)|$($_.foil_side)" } | Where-Object { @($_.Group.predicted_sign | Select-Object -Unique).Count -gt 1 }).Count -eq 0)

# Group 8: G05 16 deterministic CHSH response tables and exact certificate 2W - S_num = 4 m_minus
$tables16 = @()
$p2 = 0; $m2 = 0
foreach ($a0 in @(-1, 1)) {
  foreach ($a1 in @(-1, 1)) {
    foreach ($b0 in @(-1, 1)) {
      foreach ($b1 in @(-1, 1)) {
        $g = $a0 * ($b0 + $b1) + $a1 * ($b0 - $b1)
        if ($g -eq 2) { $p2++ } elseif ($g -eq -2) { $m2++ } else { throw "Invalid g=$g" }
        $tables16 += [ordered]@{ A0 = $a0; A1 = $a1; B0 = $b0; B1 = $b1; g = $g }
      }
    }
  }
}
# Algebraic basis check: on every basis vector e_k (unit mass on row k), 2*1 - g(t_k) == 4 * I[g(t_k) == -2].
# By linearity of both sides in w, the identity 2W - sum w_t g(t) == 4 sum_{g=-2} w_t holds for ALL weights w!
$basisIdentityAll16 = $true
foreach ($row in $tables16) {
  $indMinus = if ($row.g -eq -2) { 1 } else { 0 }
  if ((2 - $row.g) -ne (4 * $indMinus)) { $basisIdentityAll16 = $false }
}

# Group 9: Postselection counterexample evaluated by full enumeration of all 8 shared (u, v, r) tuples
$uvrTriples = @()
foreach ($u in 0..1) {
  foreach ($v in 0..1) {
    foreach ($r in @(-1, 1)) {
      $uvrTriples += @{ u = $u; v = $v; r = $r }
    }
  }
}
$selectedRates = @()
$selectedE = @{}
$selectedMarginalsUniform = $true
$allTrialsE = @{}
foreach ($x in 0..1) {
  foreach ($y in 0..1) {
    $dblCount = 0
    $dblProdSum = 0
    $dblAPlus = 0
    $dblBPlus = 0
    $allProdSum = 0
    foreach ($st in $uvrTriples) {
      $aClick = ($x -eq $st.u)
      $bClick = ($y -eq $st.v)
      $aVal = if ($aClick) { $st.r } else { 1 }
      $bVal = if ($bClick) { $st.r * $(if (($st.u * $st.v) -eq 1) { -1 } else { 1 }) } else { 1 }
      $allProdSum += ($aVal * $bVal)
      if ($aClick -and $bClick) {
        $dblCount++
        $dblProdSum += ($aVal * $bVal)
        if ($aVal -eq 1) { $dblAPlus++ }
        if ($bVal -eq 1) { $dblBPlus++ }
      }
    }
    $selectedRates += New-Rat $dblCount $uvrTriples.Count
    $selectedE["$x$y"] = New-Rat $dblProdSum $dblCount
    $allTrialsE["$x$y"] = New-Rat $allProdSum $uvrTriples.Count
    if (-not (Eq-Rat (New-Rat $dblAPlus $dblCount) (New-Rat 1 2))) { $selectedMarginalsUniform = $false }
    if (-not (Eq-Rat (New-Rat $dblBPlus $dblCount) (New-Rat 1 2))) { $selectedMarginalsUniform = $false }
  }
}
$selRatesAllQuarter = ($selectedRates | Where-Object { -not (Eq-Rat $_ (New-Rat 1 4)) }).Count -eq 0
$S_post = Sub-Rat (Add-Rat (Add-Rat $selectedE["00"] $selectedE["01"]) $selectedE["10"]) $selectedE["11"]
$S_all  = Sub-Rat (Add-Rat (Add-Rat $allTrialsE["00"] $allTrialsE["01"]) $allTrialsE["10"]) $allTrialsE["11"]
$postCheckOk = $selRatesAllQuarter -and $selectedMarginalsUniform -and (Eq-Rat $S_post (New-Rat 4 1)) -and (Eq-Rat $S_all (New-Rat 3 2))

# Group 10: Exact flat-spacetime causal margin (d = 1198 m, c = 299792458 m/s, max_dt = 0.90 us = 9/10^7 s)
$flatDist = New-Rat ([bigint]1198) ([bigint]1)
$cSpeed   = New-Rat ([bigint]299792458) ([bigint]1)
$lightT   = New-Rat ([bigint]1198) ([bigint]299792458)
$maxDt    = New-Rat ([bigint]9) ([bigint]10000000)
$margin   = Sub-Rat $lightT $maxDt
$lo309    = New-Rat ([bigint]309) ([bigint]100000000)
$hi310    = New-Rat ([bigint]310) ([bigint]100000000)
$marginInWindow = (Gt-Rat $margin $lo309) -and (Lt-Rat $margin $hi310)

# Group 11 & 12: Canonical modulo-m residue sweep vs non-faithful period counterexample (Section 3.1)
$canonicalMatches = @()
foreach ($m in 1..80) {
  if ((40 % $m) -eq (2 % $m)) { $canonicalMatches += $m }
}
$canonicalEqDiv38 = (($canonicalMatches -join ",") -eq "1,2,19,38")

# Non-faithful period counterexample: carrier {+1, -1}, z = -1, period m = 4 (z^4 = 1), exact order d = 2
function Pow-Int([int]$base, [int]$exp) {
  $res = 1
  for ($k = 0; $k -lt $exp; $k++) { $res *= $base }
  return $res
}
$nf_z = -1
$nf_m = 4
$nf_exact_order = 2
$nf_period_holds = ((Pow-Int $nf_z $nf_m) -eq 1)
$nf_collisions_40_2 = ((Pow-Int $nf_z 40) -eq (Pow-Int $nf_z 2))
$nf_m_not_div_38 = ((38 % $nf_m) -ne 0)
$nf_d_div_38 = ((38 % $nf_exact_order) -eq 0)
$nf_d_div_m = (($nf_m % $nf_exact_order) -eq 0)
$nfCounterexampleOk = $nf_period_holds -and $nf_collisions_40_2 -and $nf_m_not_div_38 -and $nf_d_div_38 -and $nf_d_div_m

# Also check faithful Gaussian element gi = (0, 1) at m = 4: gi^1=(0,1), gi^2=(-1,0), gi^3=(0,-1), gi^4=(1,0)
function Mul-Gauss($a, $b) {
  return @{ re = ($a.re * $b.re - $a.im * $b.im); im = ($a.re * $b.im + $a.im * $b.re) }
}
function Pow-Gauss($gElem, [int]$n) {
  $res = @{ re = 1; im = 0 }
  for ($k = 0; $k -lt $n; $k++) { $res = Mul-Gauss $res $gElem }
  return $res
}
$gi = @{ re = 0; im = 1 }
$gi2 = Pow-Gauss $gi 2
$gi4 = Pow-Gauss $gi 4
$gi40 = Pow-Gauss $gi 40
$gi116 = Pow-Gauss $gi 116
$giOk = ($gi4.re -eq 1 -and $gi4.im -eq 0) -and (-not ($gi2.re -eq 1 -and $gi2.im -eq 0)) -and ($gi40.re -eq 1 -and $gi40.im -eq 0) -and (-not ($gi40.re -eq $gi2.re -and $gi40.im -eq $gi2.im)) -and ($gi116.re -eq $gi40.re -and $gi116.im -eq $gi40.im)

# In-domain WalkHolonomy.reunion graph incidence check: 116 (valid walk 0 -> 2) vs 44 (integer-domain only)
$reunionEdges = @{
  0 = @{ src = 0; tgt = 1; w = 1 }
  1 = @{ src = 1; tgt = 2; w = 1 }
  2 = @{ src = 0; tgt = 2; w = 40 }
}
$walk116Steps = @(
  @{ dir = "fwd"; e = 2 },
  @{ dir = "bwd"; e = 1 },
  @{ dir = "bwd"; e = 0 },
  @{ dir = "fwd"; e = 2 },
  @{ dir = "bwd"; e = 1 },
  @{ dir = "bwd"; e = 0 },
  @{ dir = "fwd"; e = 2 }
)
$curVertex = 0
$walk116IncidenceValid = $true
$walk116Tally = 0
foreach ($st in $walk116Steps) {
  $ed = $reunionEdges[$st.e]
  if ($st.dir -eq "fwd") {
    if ($curVertex -ne $ed.src) { $walk116IncidenceValid = $false; break }
    $curVertex = $ed.tgt
    $walk116Tally += $ed.w
  } else {
    if ($curVertex -ne $ed.tgt) { $walk116IncidenceValid = $false; break }
    $curVertex = $ed.src
    $walk116Tally -= $ed.w
  }
}
$walk116EndsAt2 = ($curVertex -eq 2)
$walk116Is116 = ($walk116Tally -eq 116)
$walk116Mod38Is2 = ((($walk116Tally - 2) % 38) -eq 0)
$walk116Mod4Collides40 = (($walk116Tally % 4) -eq (40 % 4))
$int44Diff = 44 - 2
$int44InReunionWalkDomain = (($int44Diff % 38) -eq 0)
$int44Mod4Collides40 = ((44 % 4) -eq (40 % 4))
$reunionWalk116Vs44Ok = $walk116IncidenceValid -and $walk116EndsAt2 -and $walk116Is116 -and $walk116Mod38Is2 -and $walk116Mod4Collides40 -and (-not $int44InReunionWalkDomain) -and $int44Mod4Collides40

# Group 13: Independent 3-row lexicographic first colliding pair check
$g04Q = @(0, 0, 0)
$g04A = @(1, 0, -1)
$lexFirstPair = $null
for ($i = 0; $i -lt $g04Q.Count; $i++) {
  for ($j = $i + 1; $j -lt $g04Q.Count; $j++) {
    if ($g04Q[$i] -eq $g04Q[$j] -and $g04A[$i] -ne $g04A[$j]) {
      $lexFirstPair = @($i, $j)
      break
    }
  }
  if ($null -ne $lexFirstPair) { break }
}
$lexOk = (($lexFirstPair -join ",") -eq "0,1")

# Group 14A: Section 7 Rational Full-Support Bell Negative Fixture
# Outcome order: (++, +-, -+, --)
$bellNegContexts = [ordered]@{
  "00" = @((New-Rat 5 12), (New-Rat 1 12), (New-Rat 1 12), (New-Rat 5 12))
  "01" = @((New-Rat 5 12), (New-Rat 1 12), (New-Rat 1 12), (New-Rat 5 12))
  "10" = @((New-Rat 5 12), (New-Rat 1 12), (New-Rat 1 12), (New-Rat 5 12))
  "11" = @((New-Rat 1 12), (New-Rat 5 12), (New-Rat 5 12), (New-Rat 1 12))
}
$zeroRat = New-Rat 0 1
$halfRat = New-Rat 1 2
$oneRat  = New-Rat 1 1
$negNormalized = $true
$negStrictlyPos = $true
$negUniformMarginals = $true
$negE = @{}
foreach ($ctx in $bellNegContexts.Keys) {
  $p = $bellNegContexts[$ctx]
  $sum = $zeroRat
  foreach ($v in $p) {
    $sum = Add-Rat $sum $v
    if (-not (Gt-Rat $v $zeroRat)) { $negStrictlyPos = $false }
  }
  if (-not (Eq-Rat $sum $oneRat)) { $negNormalized = $false }
  # P(A=+1) = p[0] + p[1], P(B=+1) = p[0] + p[2]
  $aPlus = Add-Rat $p[0] $p[1]
  $bPlus = Add-Rat $p[0] $p[2]
  if (-not ((Eq-Rat $aPlus $halfRat) -and (Eq-Rat $bPlus $halfRat))) { $negUniformMarginals = $false }
  # E_xy = p(++) - p(+-) - p(-+) + p(--)
  $negE[$ctx] = Add-Rat (Sub-Rat (Sub-Rat $p[0] $p[1]) $p[2]) $p[3]
}
$negS = Sub-Rat (Add-Rat (Add-Rat $negE["00"] $negE["01"]) $negE["10"]) $negE["11"]
$twoMinusNegS = Sub-Rat (New-Rat 2 1) $negS
$bellNegOk = (
  $negNormalized -and
  $negStrictlyPos -and
  $negUniformMarginals -and
  (Eq-Rat $negE["00"] (New-Rat 2 3)) -and
  (Eq-Rat $negE["01"] (New-Rat 2 3)) -and
  (Eq-Rat $negE["10"] (New-Rat 2 3)) -and
  (Eq-Rat $negE["11"] (New-Rat (-2) 3)) -and
  (Eq-Rat $negS (New-Rat 8 3)) -and
  (Eq-Rat $twoMinusNegS (New-Rat (-2) 3)) -and
  (Lt-Rat $twoMinusNegS $zeroRat)
)

# Group 14B: Section 7 Uniform Positive Bell Control Fixture (w_t = 1/16 on all 16 deterministic rows)
$wUniform = New-Rat 1 16
$sumW = $zeroRat
$mMinusUniform = $zeroRat
$S_uniform_from_w = $zeroRat
foreach ($row in $tables16) {
  $sumW = Add-Rat $sumW $wUniform
  if ($row.g -eq -2) { $mMinusUniform = Add-Rat $mMinusUniform $wUniform }
  $S_uniform_from_w = Add-Rat $S_uniform_from_w (Mul-Rat $wUniform (New-Rat $row.g 1))
}
$quarterRat = New-Rat 1 4
$uniformContextsOk = $true
$uniformE = @{}
foreach ($x in 0..1) {
  foreach ($y in 0..1) {
    $pp = $zeroRat; $pm = $zeroRat; $mp = $zeroRat; $mm = $zeroRat
    foreach ($row in $tables16) {
      $ax = if ($x -eq 0) { $row.A0 } else { $row.A1 }
      $by = if ($y -eq 0) { $row.B0 } else { $row.B1 }
      if ($ax -eq 1 -and $by -eq 1)   { $pp = Add-Rat $pp $wUniform }
      if ($ax -eq 1 -and $by -eq -1)  { $pm = Add-Rat $pm $wUniform }
      if ($ax -eq -1 -and $by -eq 1)  { $mp = Add-Rat $mp $wUniform }
      if ($ax -eq -1 -and $by -eq -1) { $mm = Add-Rat $mm $wUniform }
    }
    if (-not ((Eq-Rat $pp $quarterRat) -and (Eq-Rat $pm $quarterRat) -and (Eq-Rat $mp $quarterRat) -and (Eq-Rat $mm $quarterRat))) {
      $uniformContextsOk = $false
    }
    $uniformE["$x$y"] = Add-Rat (Sub-Rat (Sub-Rat $pp $pm) $mp) $mm
  }
}
$S_uniform_from_marg = Sub-Rat (Add-Rat (Add-Rat $uniformE["00"] $uniformE["01"]) $uniformE["10"]) $uniformE["11"]
$twoMinusUniformS = Sub-Rat (New-Rat 2 1) $S_uniform_from_marg
$fourMMinus = Mul-Rat (New-Rat 4 1) $mMinusUniform
$bellUniformOk = (
  (Eq-Rat $sumW $oneRat) -and
  $uniformContextsOk -and
  (Eq-Rat $S_uniform_from_w $zeroRat) -and
  (Eq-Rat $S_uniform_from_marg $zeroRat) -and
  (Eq-Rat $mMinusUniform (New-Rat 1 2)) -and
  (Eq-Rat $twoMinusUniformS (New-Rat 2 1)) -and
  (Eq-Rat $fourMMinus (New-Rat 2 1))
)

$exactArithmeticPassed = (
  $compTotal -eq 32 -and $compPass -eq 32 -and
  $reidxTotal -eq 32 -and $reidxPass -eq 32 -and
  $enr8Total -eq 8 -and $enr8Pass -eq 8 -and
  $enr32Total -eq 32 -and $enr32Pass -eq 32 -and
  $nb_breaks -and $cm_breaks -and
  (-not $g04ExactDecoderExists) -and $g04OneBitRepairsPresent -and $g04ThreeValRepairsAll -and
  $tlTotal -eq 25 -and $tlLicensed -eq 4 -and $tlUnlicensed -eq 21 -and
  $lrFibre.Count -eq 4 -and (-not $wordOnlyDecodes) -and $foilBitDecodes -and
  $g06SignConsistentAcrossGrantedCases -and $g06OpenRowHasNoNullSignConflict -and $g06FoilBitDecodes -and
  $tables16.Count -eq 16 -and $p2 -eq 8 -and $m2 -eq 8 -and $basisIdentityAll16 -and
  $postCheckOk -and $marginInWindow -and
  $canonicalEqDiv38 -and $nfCounterexampleOk -and $giOk -and $reunionWalk116Vs44Ok -and
  $lexOk -and $bellNegOk -and $bellUniformOk
)

function Get-Sha([string]$path) {
  return (Get-FileHash -Path $path -Algorithm SHA256).Hash.ToLowerInvariant()
}

$receipt = [ordered]@{
  receipt_kind = "independent_exact_rational_verification"
  checked_utc = ([DateTime]::UtcNow.ToString("o"))
  checker_script = "verify_independent_claims.ps1"
  checker_invocation = "pwsh -NoProfile -File experiments/gerunds_reunion_astra/verify_independent_claims.ps1"
  checker_sha256 = (Get-Sha (Join-Path $OutDir "verify_independent_claims.ps1"))
  preserved_original_receipts = [ordered]@{
    finite_verification_receipt = [ordered]@{
      file = "finite_verification_receipt.json"
      sha256 = (Get-Sha (Join-Path $OutDir "finite_verification_receipt.json"))
      generator_script = "verify_finite_checks.ps1"
      generator_sha256 = (Get-Sha (Join-Path $OutDir "verify_finite_checks.ps1"))
      recorded_invocation = "powershell -ExecutionPolicy Bypass -File experiments/gerunds_reunion_astra/verify_finite_checks.ps1"
    }
    g04_g07_and_neon_receipt = [ordered]@{
      file = "g04_g07_and_neon_receipt.json"
      sha256 = (Get-Sha (Join-Path $OutDir "g04_g07_and_neon_receipt.json"))
      generator_script = "verify_g04_g07_and_neon.ps1"
      generator_sha256 = (Get-Sha (Join-Path $OutDir "verify_g04_g07_and_neon.ps1"))
      recorded_invocation = "powershell -ExecutionPolicy Bypass -File experiments/gerunds_reunion_astra/verify_g04_g07_and_neon.ps1"
    }
  }
  scope_exclusions = @(
    "No Lean kernel build executed by this checker.",
    "No runtime execution of EngineObstructionGate.decideTable.",
    "No empirical observation of Jeremy, travellers, or experienced manner."
  )
  exact_arithmetic_passed = $exactArithmeticPassed
  experiential_manner_bridge_status = "open_non_derivable"
  groups = [ordered]@{
    g03_composition = [ordered]@{
      evidence_kind = "exact_finite_check"
      total = $compTotal; passed = $compPass; passed_all = ($compPass -eq 32)
    }
    g03_transported_reindexing = [ordered]@{
      evidence_kind = "exact_finite_check"
      total = $reidxTotal; passed = $reidxPass; passed_all = ($reidxPass -eq 32)
    }
    g03_enriched_concordance = [ordered]@{
      evidence_kind = "exact_finite_check"
      canonical_8_passed = $enr8Pass; canonical_8_total = $enr8Total
      arbitrary_anchor_32_passed = $enr32Pass; arbitrary_anchor_32_total = $enr32Total
      passed_all = ($enr8Pass -eq 8 -and $enr32Pass -eq 32)
    }
    g03_weakening_counterexamples = [ordered]@{
      evidence_kind = "exact_finite_check"
      non_bijective = [ordered]@{ chi_f = $nb_chi_f; chi_g = $nb_chi_g; chi_gf = $nb_chi_gf; breaks_xor = $nb_breaks }
      changed_middle = [ordered]@{ chi_uv = $cm_chi_uv; chi_vprime_w = $cm_chi_vp_w; chi_uw = $cm_chi_uw; breaks_xor = $cm_breaks }
      passed_all = ($nb_breaks -and $cm_breaks)
    }
    g04_collision_and_tag_repair = [ordered]@{
      evidence_kind = "exact_finite_check"
      stipulated_rows = 3
      restricted_inputs = 1
      distinct_targets = $g04RestrictedTargets.Count
      exact_restricted_decoder_exists = $g04ExactDecoderExists
      one_bit_repairs_two_present_rows = $g04OneBitRepairsPresent
      three_valued_tag_repairs_all_three = $g04ThreeValRepairsAll
      passed_all = ((-not $g04ExactDecoderExists) -and $g04OneBitRepairsPresent -and $g04ThreeValRepairsAll)
    }
    two_look_5_state_fixture = [ordered]@{
      evidence_kind = "exact_finite_check"
      model_case_status = "stipulated_model_case"
      total_pairs = $tlTotal; licensed_pairs = $tlLicensed; unlicensed_pairs = $tlUnlicensed
      lr_word_fibre_count = $lrFibre.Count; lr_word_fibre_targets = $lrTargets
      word_only_decoder_exists = $wordOnlyDecodes
      foil_given_bit_repairs_all_25_pairs = $foilBitDecodes
      passed_all = ($tlTotal -eq 25 -and $tlLicensed -eq 4 -and $tlUnlicensed -eq 21 -and $lrFibre.Count -eq 4 -and (-not $wordOnlyDecodes) -and $foilBitDecodes)
    }
    g06_corrected_stipulated_cases = [ordered]@{
      evidence_kind = "exact_finite_check"
      model_case_status = "stipulated_model_case"
      cases = $g06CorrectedTable
      sign_consistent_when_entry_granted = $g06SignConsistentAcrossGrantedCases
      no_warranted_judgement_predicted_sign_preserved = $g06OpenRowHasNoNullSignConflict
      foil_side_bit_repairs_sign_prediction = $g06FoilBitDecodes
      passed_all = ($g06SignConsistentAcrossGrantedCases -and $g06OpenRowHasNoNullSignConflict -and $g06FoilBitDecodes)
    }
    g05_16_row_chsh_sign_certificate = [ordered]@{
      evidence_kind = "exact_finite_check"
      rows = $tables16.Count; plus2_rows = $p2; minus2_rows = $m2
      basis_identity_2_minus_g_eq_4_indicator_all_16 = $basisIdentityAll16
      passed_all = ($tables16.Count -eq 16 -and $p2 -eq 8 -and $m2 -eq 8 -and $basisIdentityAll16)
    }
    g05_postselection_counterexample = [ordered]@{
      evidence_kind = "exact_finite_check"
      enumerated_uvr_states = $uvrTriples.Count
      double_click_rate_all_contexts_quarter = $selRatesAllQuarter
      postselected_marginals_uniform_half = $selectedMarginalsUniform
      postselected_S = (Fmt-Rat $S_post)
      all_trials_E = [ordered]@{
        E00 = (Fmt-Rat $allTrialsE["00"]); E01 = (Fmt-Rat $allTrialsE["01"])
        E10 = (Fmt-Rat $allTrialsE["10"]); E11 = (Fmt-Rat $allTrialsE["11"])
      }
      all_trials_S = (Fmt-Rat $S_all)
      passed_all = $postCheckOk
    }
    g05_exact_flat_causal_margin = [ordered]@{
      evidence_kind = "exact_finite_check"
      distance_m = 1198; c_m_per_s = 299792458; max_dt_s = "9/10000000"
      unreduced_margin_s = "$($flatDist.n * [bigint]10000000 - [bigint]9 * $cSpeed.n) / $($cSpeed.n * [bigint]10000000)"
      reduced_margin_s = (Fmt-Rat $margin)
      strictly_in_3_09_to_3_10_us = $marginInWindow
      passed_all = $marginInWindow
    }
    n1_canonical_modulo_m_residue_sweep = [ordered]@{
      evidence_kind = "exact_finite_check"
      sweep_range = "1..80"
      definition = "q_m(n) = n mod m"
      colliding_moduli = $canonicalMatches
      matches_divisors_of_38 = $canonicalEqDiv38
      in_domain_reunion_walk_116_vs_44 = [ordered]@{
        walk_116_incidence_valid_0_to_2 = ($walk116IncidenceValid -and $walk116EndsAt2)
        walk_116_tally = $walk116Tally
        walk_116_in_2_plus_38Z = $walk116Mod38Is2
        walk_116_collides_40_mod_4 = $walk116Mod4Collides40
        walk_116_gi_phase_collides_40 = ($gi116.re -eq $gi40.re -and $gi116.im -eq $gi40.im)
        integer_44_minus_2 = $int44Diff
        integer_44_in_reunion_walk_domain = $int44InReunionWalkDomain
        integer_44_collides_40_mod_4 = $int44Mod4Collides40
      }
      passed_all = ($canonicalEqDiv38 -and $reunionWalk116Vs44Ok)
    }
    n1_nonfaithful_phase_period_vs_exact_order = [ordered]@{
      evidence_kind = "exact_finite_check"
      counterexample_carrier = "{+1, -1}"
      z = $nf_z; declared_period_m = $nf_m; exact_order_d = $nf_exact_order
      period_holds = $nf_period_holds
      collides_40_and_2 = $nf_collisions_40_2
      m_divides_38 = (-not $nf_m_not_div_38)
      exact_order_divides_38 = $nf_d_div_38
      gaussian_gi_m4_separates_40_2 = $giOk
      passed_all = ($nfCounterexampleOk -and $giOk)
    }
    n4_independent_3row_lex_first_collision = [ordered]@{
      evidence_kind = "exact_finite_table_check"
      engine_obstruction_gate_runtime_executed = $false
      lex_first_pair = $lexFirstPair
      passed_all = $lexOk
    }
    section7_bell_rational_fixtures = [ordered]@{
      evidence_kind = "exact_finite_check"
      number_system = "exact_rationals"
      negative_full_support_fixture = [ordered]@{
        outcome_order = @("++", "+-", "-+", "--")
        normalized = $negNormalized
        strictly_positive = $negStrictlyPos
        uniform_half_marginals = $negUniformMarginals
        E = [ordered]@{
          E00 = (Fmt-Rat $negE["00"]); E01 = (Fmt-Rat $negE["01"])
          E10 = (Fmt-Rat $negE["10"]); E11 = (Fmt-Rat $negE["11"])
        }
        S = (Fmt-Rat $negS)
        two_minus_S = (Fmt-Rat $twoMinusNegS)
        obstructs_nonnegative_weighting = $bellNegOk
      }
      positive_uniform_control_fixture = [ordered]@{
        weight_per_row = (Fmt-Rat $wUniform)
        weight_sum = (Fmt-Rat $sumW)
        all_contexts_uniform_quarter = $uniformContextsOk
        S_from_weights = (Fmt-Rat $S_uniform_from_w)
        S_from_marginals = (Fmt-Rat $S_uniform_from_marg)
        m_minus = (Fmt-Rat $mMinusUniform)
        two_minus_S = (Fmt-Rat $twoMinusUniformS)
        four_m_minus = (Fmt-Rat $fourMMinus)
        passed = $bellUniformOk
      }
      passed_all = ($bellNegOk -and $bellUniformOk)
    }
  }
}

$json = $receipt | ConvertTo-Json -Depth 10
[IO.File]::WriteAllText((Join-Path $OutDir "independent_verification_receipt.json"), $json, $utf8)
Write-Output $json
if (-not $exactArithmeticPassed) { throw "One or more independent checks failed!" }
