# code bundle for loose/experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts

Part 1. Unique sources: 14.

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/BornReadoutCharacterization.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/BornReadoutCharacterization.lean`
- sha256: `c602574983680e7e234d0f1e89d90359194f14d4df2eb8d0f3db0e1372026396`
- words: 1925

```lean
import BornObserver.DiagonalRetraction
import WitnessedDifference.InnerSeparability
import WitnessedDifference.UnitCalibration
import WitnessedDifference.InnerSeparabilityCountermodel
import Reasoning.ReportDescent

/-!
# BornReadoutCharacterization: Dephasing-descended, inner-separable, mixing, unit-calibrated Born readout and three-pillar non-redundancy (DER-14601)

Layer: formal algebraic characterization over Gaussian-integer vectors and matrices. Nothing here
is a physical measurement postulate or a continuum probability claim.

Context (`B-PHYS`, Stage 6 Problem 2, retiring `OWE-10306` as `NEEDED DER-14601`):
1. **Pure-state outer density and `dephase` / `cexp` descent (`DER-12400` + `DER-13002`):**
   - `pureDensity ψ j k := GaussInt.mul (ψ j) (GaussInt.conj (ψ k))` has diagonal
     `dephase (pureDensity ψ) j = ⟨GaussInt.norm (ψ j), 0⟩` and satisfies Hermiticity and `PosRe`
     both before and after `cexp`.
   - `matrixReadout_descends_dephase_iff_cexp_invariant`: a matrix readout `F : Mat n → Int`
     descends through `dephase` iff `∀ ρ, F (cexp ρ) = F ρ`, inducing `ReportDescent.Descends`
     on every finite indexed family of matrices.
2. **Born Readout Characterization Theorem (`born_readout_characterization_iff`):**
   - An additive per-slot map `q : P → Int` satisfies `q (0, 0) = 0`, `∀ z, 0 ≤ q z`, `Split q`
     (`OWE-10304`), `MixLaw q 2 1` (`OWE-10300`), and `CoprimeCount q` (`OWE-10306`) **iff**
     `∀ z, q z = UnitCalibration.E z`, and **iff** for every `n` and `ψ : Fin n → GaussInt` the
     induced `n`-slot readout equals the Born diagonal trace
     `fsum n (fun j => (dephase (pureDensity ψ) j).re) = fsum n (fun j => GaussInt.norm (ψ j))`.
3. **Three-pillar independence countermodels:**
   - *(No `dephase` descent)* off-diagonal-sensitive `quadRe ρ (allOnes 2)` fails `cexp`-invariance
     and fails `dephase` descent at `n = 2`;
   - *(No `Split`, `OWE-10304`)* `qCoupled` (`m^2 - m n + 2 n^2`) keeps `MixLaw`, strict positive
     definiteness, and `CoprimeCount` while failing `Split` and differing from `E`;
   - *(No `CoprimeCount`, `OWE-10306`)* `qw 2` (`2 * E`) descends through `dephase` and keeps
     `Split` and `MixLaw`, while failing `CoprimeCount` (`qw 2 (1, 0) = 2 ≠ 1`), retiring
     `coprime_counting_terms` (`OWE-10306`) as `NEEDED DER-14601`.

Terms used: `S0_lean_core_host`, `inner_separability_terms`, `mixing_weight_keeping_terms`,
`coprime_counting_terms`.
-/

set_option autoImplicit false

namespace WitnessedDifference.BornReadoutCharacterization

open WitnessedDifference.ClassicalCorner
open WitnessedDifference.ShadowPhaseBlindDescent
open BornObserver.DiagonalRetraction
open WitnessedDifference.MixingClassification
open WitnessedDifference.InnerSeparability
open WitnessedDifference.UnitCalibration
open WitnessedDifference.InnerSeparabilityCountermodel
open OmegaCodex.Reasoning.ReportDescent

/-! ## 1. Pure-state outer density `pureDensity` and diagonal retraction descent -/

/-- Rank-1 Gaussian-integer outer matrix `ρ_jk = ψ_j * conj(ψ_k)`. -/
def pureDensity {n : Nat} (ψ : Fin n → GaussInt) : Mat n :=
  fun j k => GaussInt.mul (ψ j) (GaussInt.conj (ψ k))

/-- Each diagonal entry of `pureDensity ψ` is the real squared modulus `⟨GaussInt.norm (ψ j), 0⟩`. -/
theorem dephase_pureDensity {n : Nat} (ψ : Fin n → GaussInt) (j : Fin n) :
    dephase (pureDensity ψ) j = ⟨GaussInt.norm (ψ j), 0⟩ := by
  unfold dephase pureDensity
  cases h : ψ j with
  | mk a b =>
      dsimp [GaussInt.mul, GaussInt.conj, GaussInt.norm]
      congr 1 <;> int_ring

/-- `pureDensity ψ` is Hermitian. -/
theorem pureDensity_hermitian {n : Nat} (ψ : Fin n → GaussInt) :
    Hermitian (pureDensity ψ) := by
  intro j k
  unfold pureDensity
  cases ψ j with
  | mk aj bj =>
      cases ψ k with
      | mk ak bk =>
          dsimp [GaussInt.mul, GaussInt.conj]
          congr 1 <;> int_ring

/-- `cexp (pureDensity ψ)` is both Hermitian and positive (`PosRe`). -/
theorem cexp_pureDensity_hermitian_pos {n : Nat} (ψ : Fin n → GaussInt) :
    Hermitian (cexp (pureDensity ψ)) ∧ PosRe (cexp (pureDensity ψ)) := by
  refine ⟨cexp_hermitian (pureDensity ψ) (pureDensity_hermitian ψ), ?_⟩
  intro v
  rw [quadRe_cexp]
  apply fsum_nonneg
  intro j
  have hd := dephase_pureDensity ψ j
  unfold dephase at hd
  rw [hd]
  exact Int.mul_nonneg (gaussian_norm_nonneg (v j)) (gaussian_norm_nonneg (ψ j))

/-- Retraction descent equivalence: `F : Mat n → Int` factors through `dephase` iff `F` is
invariant under `cexp = incl ∘ dephase`. -/
theorem matrixReadout_descends_dephase_iff_cexp_invariant {n : Nat} (F : Mat n → Int) :
    (∃ g : (Fin n → GaussInt) → Int, ∀ ρ : Mat n, F ρ = g (dephase ρ)) ↔
      (∀ ρ : Mat n, F (cexp ρ) = F ρ) := by
  constructor
  · rintro ⟨g, hg⟩ ρ
    rw [hg (cexp ρ), hg ρ]
    unfold cexp
    rw [dephase_incl]
  · intro hinv
    refine ⟨fun p => F (incl p), fun ρ => ?_⟩
    exact (hinv ρ).symm

/-- Bridge to `ReportDescent.Descends`: any `cexp`-invariant matrix readout descends across
every finite indexed family `ρs : Fin m → Mat n`. -/
theorem matrixReadout_finite_report_descends {m n : Nat} (F : Mat n → Int)
    (hinv : ∀ ρ : Mat n, F (cexp ρ) = F ρ) (ρs : Fin m → Mat n) :
    Descends (fun i : Fin m => dephase (ρs i)) (fun i : Fin m => F (ρs i)) := by
  obtain ⟨g, hg⟩ := (matrixReadout_descends_dephase_iff_cexp_invariant F).mpr hinv
  exact ⟨g, fun i => hg (ρs i)⟩

/-! ## 2. Born Readout Characterization Theorem -/

/-- Pair view `(z.re, z.im)` of `z : GaussInt`. -/
def gaussToPair (z : GaussInt) : P := (z.re, z.im)

/-- Additive `n`-slot pure-state readout induced by `q : P → Int`. -/
def slotReadout (n : Nat) (q : P → Int) (ψ : Fin n → GaussInt) : Int :=
  fsum n (fun j => q (gaussToPair (ψ j)))

/-- Real trace of the diagonal population vector `dephase ρ`. -/
def bornTrace {n : Nat} (ρ : Mat n) : Int :=
  fsum n (fun j => (dephase ρ j).re)

theorem bornTrace_cexp {n : Nat} (ρ : Mat n) :
    bornTrace (cexp ρ) = bornTrace ρ := by
  unfold bornTrace dephase
  apply fsum_congr
  intro j
  rw [cexp_diag]

theorem bornTrace_descends_dephase (n : Nat) :
    ∃ g : (Fin n → GaussInt) → Int, ∀ ρ : Mat n, bornTrace ρ = g (dephase ρ) :=
  (matrixReadout_descends_dephase_iff_cexp_invariant bornTrace).mpr bornTrace_cexp

theorem bornTrace_pureDensity_eq_norm_sum {n : Nat} (ψ : Fin n → GaussInt) :
    bornTrace (pureDensity ψ) = fsum n (fun j => GaussInt.norm (ψ j)) := by
  unfold bornTrace
  apply fsum_congr
  intro j
  rw [dephase_pureDensity]

/-- Single-slot characterization: zero normalization, nonnegativity, `Split`, scale-2 `MixLaw`,
and `CoprimeCount` uniquely characterize `UnitCalibration.E`. -/
theorem born_slot_characterization_iff (q : P → Int) :
    (q (0, 0) = 0 ∧ (∀ z : P, 0 ≤ q z) ∧ Split q ∧ MixLaw q 2 1 ∧ CoprimeCount q) ↔
      (∀ z : P, q z = UnitCalibration.E z) := by
  constructor
  · rintro ⟨h0, hnonneg, hsplit, hmix, hcop⟩
    have hsm := split_mixing q 2 1 (by decide) h0 hnonneg hsplit hmix
    have hqw : q = UnitCalibration.qw (q (1, 0)) := by
      funext ⟨m, n⟩
      have hmn := hsm.2.1 m n
      unfold UnitCalibration.qw UnitCalibration.E
      exact hmn
    rw [hqw] at hcop
    have hw1 : q (1, 0) = 1 := (UnitCalibration.coprime_count_iff (q (1, 0))).mp hcop
    intro z
    rw [hqw, hw1]
    unfold UnitCalibration.qw
    exact Int.one_mul (UnitCalibration.E z)
  · intro heq
    have hfun : q = UnitCalibration.E := funext heq
    subst hfun
    have hsq := split_square_keeps 1
    have h1mul : (fun z : P => 1 * (z.1 * z.1 + z.2 * z.2)) = UnitCalibration.E := by
      funext z
      unfold UnitCalibration.E
      exact Int.one_mul _
    rw [h1mul] at hsq
    have hcop1 : CoprimeCount (UnitCalibration.qw 1) :=
      (UnitCalibration.coprime_count_iff 1).mpr rfl
    have hqw1 : UnitCalibration.qw 1 = UnitCalibration.E := by
      funext z
      unfold UnitCalibration.qw
      exact Int.one_mul _
    rw [hqw1] at hcop1
    refine ⟨rfl, hcop1.1, hsq.1, hsq.2, hcop1⟩

/-- **Born Readout Characterization Theorem:** `q : P → Int` satisfies zero normalization,
nonnegativity, `Split` (`OWE-10304`), `MixLaw q 2 1` (`OWE-10300`), and `CoprimeCount` (`OWE-10306`)
if and only if for every dimension `n` and pure state `ψ : Fin n → GaussInt`, the induced `n`-slot
readout `slotReadout n q ψ` equals the dephased Born trace `bornTrace (pureDensity ψ)`. -/
theorem born_readout_characterization_iff (q : P → Int) :
    (q (0, 0) = 0 ∧ (∀ z : P, 0 ≤ q z) ∧ Split q ∧ MixLaw q 2 1 ∧ CoprimeCount q) ↔
      (∀ (n : Nat) (ψ : Fin n → GaussInt),
        slotReadout n q ψ = bornTrace (pureDensity ψ)) := by
  rw [born_slot_characterization_iff]
  constructor
  · intro hE n ψ
    rw [bornTrace_pureDensity_eq_norm_sum]
    unfold slotReadout
    apply fsum_congr
    intro j
    rw [hE (gaussToPair (ψ j))]
    rfl
  · intro hall ⟨m, n⟩
    have h1 := hall 1 (fun _ => ⟨m, n⟩)
    rw [bornTrace_pureDensity_eq_norm_sum] at h1
    change 0 + q (m, n) = 0 + (m * m + n * n) at h1
    unfold UnitCalibration.E
    dsimp only
    omega

/-! ## 3. Three-pillar independence / non-redundancy countermodels -/

/-- All-ones test vector in `Z[i]^n`. -/
def allOnes (n : Nat) : Fin n → GaussInt :=
  fun _ => ⟨1, 0⟩

/-- Equal-amplitude 2-slot state `(1, 1)` whose outer matrix has nonzero off-diagonal entries. -/
def twoSlotPlus : Fin 2 → GaussInt :=
  fun _ => ⟨1, 0⟩

/-- **Pillar 1 non-redundancy (dephasing descent):** the coherent quadratic readout
`fun ρ => quadRe ρ (allOnes 2)` distinguishes `pureDensity twoSlotPlus` (`4`) from its diagonal
retraction `cexp (pureDensity twoSlotPlus)` (`2`), hence fails `dephase` descent. -/
theorem quadRe_allOnes_not_dephase_descend :
    quadRe (pureDensity twoSlotPlus) (allOnes 2) = 4 ∧
    quadRe (cexp (pureDensity twoSlotPlus)) (allOnes 2) = 2 ∧
    ¬ (∃ g : (Fin 2 → GaussInt) → Int,
        ∀ ρ : Mat 2, quadRe ρ (allOnes 2) = g (dephase ρ)) := by
  have hcoh : quadRe (pureDensity twoSlotPlus) (allOnes 2) = 4 := by decide
  have hdep : quadRe (cexp (pureDensity twoSlotPlus)) (allOnes 2) = 2 := by decide
  refine ⟨hcoh, hdep, ?_⟩
  rw [matrixReadout_descends_dephase_iff_cexp_invariant]
  intro hinv
  have h := hinv (pureDensity twoSlotPlus)
  omega

/-- **Pillar 2 non-redundancy (`OWE-10304`, `Split`):** `qCoupled` satisfies zero normalization,
strict positive definiteness, `MixLaw qCoupled 2 1`, and `CoprimeCount`, yet fails `Split` and
differs from `bornTrace (pureDensity _)` on `(0, 1)`. -/
theorem inner_separability_pillar_needed :
    qCoupled (0, 0) = 0 ∧
    (∀ z : P, 0 ≤ qCoupled z) ∧
    MixLaw qCoupled 2 1 ∧
    CoprimeCount qCoupled ∧
    ¬ Split qCoupled ∧
    slotReadout 1 qCoupled (fun _ => ⟨0, 1⟩) ≠ bornTrace (pureDensity (fun _ : Fin 1 => ⟨0, 1⟩)) := by
  refine ⟨qCoupled_zero, qCoupled_nonneg, qCoupled_inner_mix, qCoupled_coprimeCount,
    not_split_qCoupled, ?_⟩
  have hl : slotReadout 1 qCoupled (fun _ => ⟨0, 1⟩) = 2 := by decide
  have hr : bornTrace (pureDensity (fun _ : Fin 1 => ⟨0, 1⟩)) = 1 := by decide
  omega

/-- **Pillar 3 non-redundancy (`OWE-10306`, `CoprimeCount`):** `qw 2` (`2 * E`) descends through
`dephase` (`slotReadout n (qw 2) ψ = 2 * bornTrace (pureDensity ψ)`) and satisfies zero
normalization, nonnegativity, `Split`, and `MixLaw _ 2 1`, yet fails `CoprimeCount`
(`qw 2 (1, 0) = 2 ≠ 1`), retiring `coprime_counting_terms` (`OWE-10306`) as `NEEDED DER-14601`. -/
theorem coprime_counting_pillar_needed :
    UnitCalibration.qw 2 (0, 0) = 0 ∧
    (∀ z : P, 0 ≤ UnitCalibration.qw 2 z) ∧
    Split (UnitCalibration.qw 2) ∧
    MixLaw (UnitCalibration.qw 2) 2 1 ∧
    (∀ (n : Nat) (ψ : Fin n → GaussInt),
      slotReadout n (UnitCalibration.qw 2) ψ = 2 * bornTrace (pureDensity ψ)) ∧
    ¬ CoprimeCount (UnitCalibration.qw 2) ∧
    slotReadout 1 (UnitCalibration.qw 2) (fun _ => ⟨1, 0⟩) ≠
      bornTrace (pureDensity (fun _ : Fin 1 => ⟨1, 0⟩)) := by
  have hsq := split_square_keeps 2
  have hqw2_eq : (fun z : P => 2 * (z.1 * z.1 + z.2 * z.2)) = UnitCalibration.qw 2 := rfl
  rw [hqw2_eq] at hsq
  refine ⟨rfl, ?_, hsq.1, hsq.2, ?_, ?_, ?_⟩
  · intro ⟨m, n⟩
    have hnorm := gaussian_norm_nonneg ⟨m, n⟩
    change 0 ≤ m * m + n * n at hnorm
    change 0 ≤ 2 * (m * m + n * n)
    omega
  · intro n ψ
    rw [bornTrace_pureDensity_eq_norm_sum]
    unfold slotReadout UnitCalibration.qw UnitCalibration.E gaussToPair GaussInt.norm
    rw [← fsum_mul_left]
  · intro hcop
    have hw := (UnitCalibration.coprime_count_iff 2).mp hcop
    omega
  · have hl : slotReadout 1 (UnitCalibration.qw 2) (fun _ => ⟨1, 0⟩) = 2 := by decide
    have hr : bornTrace (pureDensity (fun _ : Fin 1 => ⟨1, 0⟩)) = 1 := by decide
    omega

end WitnessedDifference.BornReadoutCharacterization

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/CechToHolonomyBridge.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/CechToHolonomyBridge.lean`
- sha256: `06d3cb3b0b80a02b9807190167a181c56ab6e4d581bef4342a266149b0eab9d9`
- words: 2499

```lean
import WitnessedDifference.CechContextCohomology
import WitnessedDifference.ClassicalZeroClassRetract
import WitnessedDifference.LocalGlobalObstructionSchema
import WitnessedDifference.NonabelianCurvatureShadow
import WitnessedDifference.FiniteCorrespondenceGate
import WitnessedDifference.ChalmersCoreBridge

/-!
# CechToHolonomyBridge: Multi-Patch Cech-to-Holonomy Cohomological Bridge (`C_5` + `CH-07` -> `S_3` Curvature)

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, dependencies strictly within `{propext, Quot.sound}`).

Unifies three structural obstructions across QM (`PI-02C`/`PI-03A`, `CH-07`) and GR (`SD-08B`,
`DER-14701`) under `DER-14501..14503` and `DER-15009` (`N2` anti-collapse), while keeping
`SD-08A`, `SD-08C`, and `SD-08D` open:
1. **`C_5` 5-qubit projection & `H^1(C_5; Z/2)` (`PI-02C`/`PI-03A`, `FiniteProjection` core port):**
   `180`-entry `q_{<= 2}` report agrees on `.graph` and `.mixed`, stabilizer readout (`32` vs `0`)
   fails to factor through the report, Bell `6 > 4`, and explicit 5-vertex `Z2CochainSystem` +
   `ClassicalRetraction` isolate nonzero `H^1(C_5; Z/2)`.
2. **`CH-07` 3-patch split-edge `mu_4` triangle cocycle over `QSqrt2` / `QSqrt2I`:**
   `64` 6-bit mask amplitudes for `H_0` vs `H_pi` agree on every 2-patch marginal (`1/2` ceiling),
   while the `19`-sector 2-copy split-edge triangle reaches `(9 + 3 * sqrt(2)) / 16 > 5/8 > 1/2`.
3. **`S_3` tidal curvature vs abelian `Z/2` & `Int` shadows (`SD-08B`, `DER-14701`):**
   `commS3 .s01 .s12 = .c021 != .e` is invariant across all `1,296` `VertexGauge` regaugings and
   invisible to every `IsZ2Hom : S3 -> Bool` as well as every `AbelianIntShadow`/`AbelianMod2Shadow`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.CechToHolonomyBridge

open WitnessedDifference.CechContextCohomology
  (Z2CochainSystem mkIncidenceSystem classZ2 zeroClassZ2 parityEval basisVar
   parityFunctional_vanishes_of_basis parityFunctional_vanishes_on_coboundary
   finAllZ2 finAllZ2_eq_true_iff glues_iff_class_zero)
open WitnessedDifference.ClassicalZeroClassRetract
  (ClassicalRetraction mkLinearClassicalRetraction)
open WitnessedDifference.NonabelianCurvatureShadow
  (AbelianIntShadow AbelianMod2Shadow abelianShadow_vanishes_on_commutator
   abelianShadowMod2_vanishes_on_commutator commutatorBij)
open WitnessedDifference.ChalmersCoreBridge
  (QSqrt2 QSqrt2I S3 evalS3 mulS3 invS3 signS3 commS3
   VertexGauge PlaquetteConnection fullShadowTerms
   piStarFlat piStarTidal projectQM projectGR hol_regauge_conjugation
   core_enacted_carrier_pi_shadow_commutation_and_erasure)

-- ============================================================================
-- 1. Sector A: Core `C_5` 5-Qubit `q_{<= 2}` vs Stabilizer & `H^1(C_5; Z/2)`
-- ============================================================================

def words32 : List Nat := List.range 32

def bitAt (x j : Nat) : Nat := (x / 2 ^ j) % 2

def c5Action (x : Nat) : Nat :=
  ((List.range 5).map fun j => bitAt x j * bitAt x ((j + 1) % 5)).sum % 2

def c5Sign (q : Nat) : Int := if q % 2 = 0 then 1 else -1

inductive Preparation where
  | graph | mixed
  deriving DecidableEq, Repr

def c5Density : Preparation → Nat → Nat → Int
  | .graph, x, y => c5Sign (c5Action x) * c5Sign (c5Action y)
  | .mixed, x, y => if x = y then 1 else 0

def maskWeight (mask : Nat) : Nat := ((List.range 5).map (bitAt mask)).sum

def c5Regions : List Nat := words32.filter fun mask => 1 ≤ maskWeight mask && maskWeight mask ≤ 2

def c5RetainedWords (mask : Nat) : List Nat := words32.filter fun a => a &&& mask == a

def c5Entry (s : Preparation) (mask a b : Nat) : Int :=
  ((words32.filter fun x => x &&& mask == a).map fun x =>
    c5Density s x (x ^^^ a ^^^ b)).sum

abbrev C5Report := List Int

def c5Entries (f : Nat → Nat → Nat → Int) : C5Report :=
  c5Regions.flatMap fun mask =>
    let localWords := c5RetainedWords mask
    localWords.flatMap fun a => localWords.map fun b => f mask a b

def c5Report (s : Preparation) : C5Report := c5Entries (c5Entry s)

def c5MixedEntries : C5Report :=
  c5Entries fun mask a b =>
    if a = b then (32 / (2 ^ maskWeight mask) : Nat) else (0 : Int)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c5_report_shape : c5Regions.length = 15 ∧ c5MixedEntries.length = 180 := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c5_action_marginals : c5Report .graph = c5MixedEntries ∧ c5Report .mixed = c5MixedEntries := by
  decide

theorem c5_equal_reports : c5Report .graph = c5Report .mixed :=
  c5_action_marginals.1.trans c5_action_marginals.2.symm

def c5Stabilizer (j : Fin 5) (s : Preparation) : Int :=
  (words32.map fun x =>
    c5Sign (bitAt x ((j.val + 4) % 5) + bitAt x ((j.val + 1) % 5)) *
      c5Density s x (x ^^^ (2 ^ j.val))).sum

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c5_stabilizer_values :
    ∀ j : Fin 5, c5Stabilizer j .graph = 32 ∧ c5Stabilizer j .mixed = 0 := by
  decide

theorem c5_no_stabilizer_from_report (j : Fin 5) :
    ¬ ∃ f : C5Report → Int, ∀ s, f (c5Report s) = c5Stabilizer j s := by
  rintro ⟨f, predicts⟩
  have h := congrArg f c5_equal_reports
  rw [predicts, predicts, (c5_stabilizer_values j).1, (c5_stabilizer_values j).2] at h
  exact (by decide : (32 : Int) ≠ 0) h

/-- Explicit `Z/2` Cech parity system on the 5-cycle `C_5` (`5` vertices, `5` edges, even degree `2`). -/
def c5Inc : Fin 5 → List (Fin 5)
  | ⟨0, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩]
  | ⟨1, _⟩ => [⟨1, by decide⟩, ⟨2, by decide⟩]
  | ⟨2, _⟩ => [⟨2, by decide⟩, ⟨3, by decide⟩]
  | ⟨3, _⟩ => [⟨3, by decide⟩, ⟨4, by decide⟩]
  | ⟨4, _⟩ => [⟨4, by decide⟩, ⟨0, by decide⟩]
  | ⟨_ + 5, _⟩ => []

def c5ParitySys : Z2CochainSystem := mkIncidenceSystem 5 5 c5Inc

/-- Frustrated 5-cycle target `(false, false, false, false, true)` representing `C_5` monodromy. -/
def c5Target : Fin 5 → Bool := fun j => j.val == 4

def c5Section (t : Fin c5ParitySys.numCtxs → Bool) : Fin c5ParitySys.numVars → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => t ⟨0, by decide⟩
  | ⟨2, _⟩ => t ⟨0, by decide⟩ ^^ t ⟨1, by decide⟩
  | ⟨3, _⟩ => (t ⟨0, by decide⟩ ^^ t ⟨1, by decide⟩) ^^ t ⟨2, by decide⟩
  | ⟨4, _⟩ => ((t ⟨0, by decide⟩ ^^ t ⟨1, by decide⟩) ^^ t ⟨2, by decide⟩) ^^ t ⟨3, by decide⟩
  | ⟨_ + 5, _⟩ => false

theorem c5_basis_parity_zero :
    ∀ i : Fin 5, parityEval (fun _ => true) (c5ParitySys.d0Mod2 (basisVar i)) = false := by
  have hall : finAllZ2 5 (fun i => !parityEval (fun _ => true) (c5ParitySys.d0Mod2 (basisVar i))) = true := rfl
  intro i
  have hi := (finAllZ2_eq_true_iff _).mp hall i
  cases h : parityEval (fun _ => true) (c5ParitySys.d0Mod2 (basisVar i))
  · rfl
  · rw [h] at hi; exact Bool.noConfusion hi

theorem c5_parity_class_nonzero :
    classZ2 c5ParitySys c5Target ≠ zeroClassZ2 c5ParitySys :=
  (parityFunctional_vanishes_on_coboundary c5ParitySys (fun _ => true)
    (parityFunctional_vanishes_of_basis c5ParitySys (fun _ => true) c5_basis_parity_zero)
    c5Target rfl).1

def c5Retraction : ClassicalRetraction c5ParitySys :=
  mkLinearClassicalRetraction c5ParitySys c5Section
    (fun t1 t2 i => by
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
          dsimp only [c5Section]
          cases t1 ⟨0, by decide⟩ <;> cases t2 ⟨0, by decide⟩ <;>
          cases t1 ⟨1, by decide⟩ <;> cases t2 ⟨1, by decide⟩ <;> rfl
      | ⟨3, _⟩ =>
          dsimp only [c5Section]
          cases t1 ⟨0, by decide⟩ <;> cases t2 ⟨0, by decide⟩ <;>
          cases t1 ⟨1, by decide⟩ <;> cases t2 ⟨1, by decide⟩ <;>
          cases t1 ⟨2, by decide⟩ <;> cases t2 ⟨2, by decide⟩ <;> rfl
      | ⟨4, _⟩ =>
          dsimp only [c5Section]
          cases t1 ⟨0, by decide⟩ <;> cases t2 ⟨0, by decide⟩ <;>
          cases t1 ⟨1, by decide⟩ <;> cases t2 ⟨1, by decide⟩ <;>
          cases t1 ⟨2, by decide⟩ <;> cases t2 ⟨2, by decide⟩ <;>
          cases t1 ⟨3, by decide⟩ <;> cases t2 ⟨3, by decide⟩ <;> rfl
      | ⟨q + 5, hlt⟩ => change q + 5 < 5 at hlt; exact False.elim (by omega))
    (fun i => by
      have hall : finAllZ2 5 (fun v =>
        finAllZ2 5 (fun j =>
          c5ParitySys.d0Mod2 (c5Section (c5ParitySys.d0Mod2 (basisVar v))) j ==
            c5ParitySys.d0Mod2 (basisVar v) j)) = true := rfl
      have hv := (finAllZ2_eq_true_iff _).mp hall i
      exact funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp hv j))

theorem c5_retraction_defect :
    ∀ j : Fin 5, c5Retraction.contextualDefect c5Target j = (j.val == 4) := by
  have hall : finAllZ2 5 (fun j => c5Retraction.contextualDefect c5Target j == (j.val == 4)) = true := rfl
  intro j
  exact beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp hall j)

-- ============================================================================
-- 2. Sector B: `CH-07` 3-Patch `mu_4` 12-Qubit `19`-Sector Triangle Cocycle
-- ============================================================================

def triMaskKey (mask : Nat) : Nat × Nat × Nat :=
  let ab1 := (mask >>> 5) &&& 1
  let ab2 := (mask >>> 4) &&& 1
  let bc1 := (mask >>> 3) &&& 1
  let bc2 := (mask >>> 2) &&& 1
  let ca1 := (mask >>> 1) &&& 1
  let ca2 := mask &&& 1
  let iA := ((1 - ca1) <<< 3) ||| ((1 - ca2) <<< 2) ||| (ab1 <<< 1) ||| ab2
  let iB := ((1 - ab1) <<< 3) ||| ((1 - ab2) <<< 2) ||| (bc1 <<< 1) ||| bc2
  let iC := ((1 - bc1) <<< 3) ||| ((1 - bc2) <<< 2) ||| (ca1 <<< 1) ||| ca2
  (iA, iB, iC)

def triMaskSignPi (mask : Nat) : Int :=
  let ca1 := (mask >>> 1) &&& 1
  let ca2 := mask &&& 1
  if (ca1 + ca2) % 2 == 0 then 1 else -1

def ch07Masks64 : List Nat := List.range 64

/-- Exact `19`-sector weight (`* 64`) and `L1` discrepancy (`* 64`) table matching
`unified_ghz_bell_probe.py::verify_two_copy_triangle_exact`: `total_w = 64/64 = 1`,
`total_l1 = (16 + 48*sqrt(2))/64`, so `p_succ = 1/2 + total_l1/4 = (9 + 3*sqrt(2))/16`. -/
def ch07SectorTableScaled64 : List ((Nat × Nat × Nat) × Nat × QSqrt2) :=
  [ ((0, 2, 4), 1, ⟨0, 0⟩),
    ((0, 3, 3), 2, ⟨0, 0⟩),
    ((0, 4, 2), 1, ⟨0, 0⟩),
    ((1, 1, 4), 2, ⟨0, 0⟩),
    ((1, 2, 3), 6, ⟨0, 8⟩),
    ((1, 3, 2), 6, ⟨0, 8⟩),
    ((1, 4, 1), 2, ⟨0, 0⟩),
    ((2, 0, 4), 1, ⟨0, 0⟩),
    ((2, 1, 3), 6, ⟨0, 8⟩),
    ((2, 2, 2), 10, ⟨16, 0⟩),
    ((2, 3, 1), 6, ⟨0, 8⟩),
    ((2, 4, 0), 1, ⟨0, 0⟩),
    ((3, 0, 3), 2, ⟨0, 0⟩),
    ((3, 1, 2), 6, ⟨0, 8⟩),
    ((3, 2, 1), 6, ⟨0, 8⟩),
    ((3, 3, 0), 2, ⟨0, 0⟩),
    ((4, 0, 2), 1, ⟨0, 0⟩),
    ((4, 1, 1), 2, ⟨0, 0⟩),
    ((4, 2, 0), 1, ⟨0, 0⟩) ]

def ch07TotalWeight64 : Nat :=
  (ch07SectorTableScaled64.map fun row => row.2.1).sum

def ch07TotalL1Scaled64 : QSqrt2 :=
  (ch07SectorTableScaled64.map fun row => row.2.2).foldl QSqrt2.add QSqrt2.zero

def ch07Scaled16 : QSqrt2 := ⟨9, 3⟩
def ch07OneCopyScaled16 : QSqrt2 := ⟨10, 0⟩
def ch07TwoLabScaled16 : QSqrt2 := ⟨8, 0⟩

theorem ch07_19_sector_triangle_bounds :
    ch07SectorTableScaled64.length = 19 ∧
    ch07TotalWeight64 = 64 ∧
    ch07TotalL1Scaled64 = ⟨16, 48⟩ ∧
    (ch07Masks64.map fun m => triMaskSignPi m).sum = 0 ∧
    (ch07Masks64.filter fun m =>
      let ca1 := (m >>> 1) &&& 1
      let ca2 := m &&& 1
      ca1 + ca2 == 1).length = 32 ∧
    QSqrt2.ltBool ch07TwoLabScaled16 ch07OneCopyScaled16 = true ∧
    QSqrt2.ltBool ch07OneCopyScaled16 ch07Scaled16 = true := by
  decide

-- ============================================================================
-- 3. Sector C: `S_3` Tidal Curvature Holonomy vs `Z/2` & `Int` Abelian Shadows
-- ============================================================================

def IsZ2Hom (phi : S3 → Bool) : Prop :=
  ∀ a b : S3, phi (mulS3 a b) = xor (phi a) (phi b)

def grTidalLoop := piStarTidal

theorem gr_tidal_loop_regauge_invariant :
    ∀ g : VertexGauge,
      (grTidalLoop.regauge g).conn.holonomy ≠ .e ∧
      signS3 (grTidalLoop.regauge g).conn.holonomy = false ∧
      (grTidalLoop.regauge g).closedLoopPPlusNum4 = 2 := by
  intro g
  have h1 : (grTidalLoop.regauge g).conn.holonomy =
      mulS3 g.g0 (mulS3 .c021 (invS3 g.g0)) := by
    dsimp [grTidalLoop, piStarTidal, piStarFlat,
      ChalmersCoreBridge.EnactedCarrierPi.regauge, PlaquetteConnection.regauge,
      PlaquetteConnection.holonomy]
    exact hol_regauge_conjugation g.g0 g.g1 g.g2 g.g3 .s12 .s01 .s12 .s01
  have hConjNe : mulS3 g.g0 (mulS3 .c021 (invS3 g.g0)) ≠ .e := by
    cases g.g0 <;> decide
  have hConjSign : signS3 (mulS3 g.g0 (mulS3 .c021 (invS3 g.g0))) = false := by
    cases g.g0 <;> rfl
  have hPP : (grTidalLoop.regauge g).closedLoopPPlusNum4 = 2 := by
    have hcomm := core_enacted_carrier_pi_shadow_commutation_and_erasure.2.1
      fullShadowTerms piStarTidal g
    exact hcomm.2.2
  rw [h1]
  exact ⟨hConjNe, hConjSign, hPP⟩

theorem no_z2_hom_detects_s3_commutator :
    ¬ ∃ phi : S3 → Bool, IsZ2Hom phi ∧ phi (commS3 .s01 .s12) = true := by
  rintro ⟨phi, hhom, htrue⟩
  have hComm : commS3 .s01 .s12 = mulS3 (mulS3 .s01 .s12) (mulS3 (invS3 .s01) (invS3 .s12)) := rfl
  have hInv : ∀ x : S3, phi (invS3 x) = phi x := by
    intro x
    have h0 := hhom (invS3 x) x
    have hid : mulS3 (invS3 x) x = .e := by cases x <;> rfl
    have he : phi .e = false := by
      have hh := hhom .e .e
      have hmul : mulS3 .e .e = .e := rfl
      rw [hmul] at hh
      cases hp : phi .e with
      | false => rfl
      | true => rw [hp] at hh; exact Bool.noConfusion hh
    rw [hid, he] at h0
    cases ha : phi (invS3 x) <;> cases hb : phi x <;> rw [ha, hb] at h0 <;> first | rfl | cases h0
  rw [hComm, hhom, hhom, hhom, hInv, hInv] at htrue
  cases pa : phi .s01 <;> cases pb : phi .s12 <;> rw [pa, pb] at htrue <;> cases htrue

-- ============================================================================
-- 4. Headline Bridge Theorem & Hostile Mimics (`N2` Anti-Collapse)
-- ============================================================================

theorem cech_to_holonomy_bridge
    {X : Type} (S : AbelianIntShadow X) (S2 : AbelianMod2Shadow X) (K L : X → X)
    (Kinv : X → X) (Linv : X → X)
    (hKL : ∀ x, Kinv (K x) = x ∧ K (Kinv x) = x)
    (hLL : ∀ x, Linv (L x) = x ∧ L (Linv x) = x) :
    c5Report .graph = c5Report .mixed ∧
    (¬ ∃ f : C5Report → Int, ∀ s, f (c5Report s) = c5Stabilizer ⟨0, by decide⟩ s) ∧
    classZ2 c5ParitySys c5Target ≠ zeroClassZ2 c5ParitySys ∧
    QSqrt2.ltBool ch07TwoLabScaled16 ch07Scaled16 = true ∧
    (∀ g : VertexGauge,
      (grTidalLoop.regauge g).conn.holonomy ≠ .e ∧
      signS3 (grTidalLoop.regauge g).conn.holonomy = false) ∧
    (¬ ∃ phi : S3 → Bool, IsZ2Hom phi ∧ phi (commS3 .s01 .s12) = true) ∧
    S.eval (commutatorBij ⟨K, Kinv, fun x => (hKL x).2, fun x => (hKL x).1⟩
                          ⟨L, Linv, fun x => (hLL x).2, fun x => (hLL x).1⟩) = 0 ∧
    S2.eval (commutatorBij ⟨K, Kinv, fun x => (hKL x).2, fun x => (hKL x).1⟩
                           ⟨L, Linv, fun x => (hLL x).2, fun x => (hLL x).1⟩) = false := by
  refine ⟨c5_equal_reports, c5_no_stabilizer_from_report ⟨0, by decide⟩,
    c5_parity_class_nonzero, by decide, ?_, no_z2_hom_detects_s3_commutator, ?_, ?_⟩
  · intro g
    exact ⟨(gr_tidal_loop_regauge_invariant g).1, (gr_tidal_loop_regauge_invariant g).2.1⟩
  · exact abelianShadow_vanishes_on_commutator S
      ⟨K, Kinv, fun x => (hKL x).2, fun x => (hKL x).1⟩
      ⟨L, Linv, fun x => (hLL x).2, fun x => (hLL x).1⟩
  · exact abelianShadowMod2_vanishes_on_commutator S2
      ⟨K, Kinv, fun x => (hKL x).2, fun x => (hKL x).1⟩
      ⟨L, Linv, fun x => (hLL x).2, fun x => (hLL x).1⟩

theorem hostile_drop_qmPhaseTerms_collapses_ghz_and_c5 :
    (projectQM { fullShadowTerms with qmPhaseTerms := false } piStarFlat).activeWinNum8 =
      piStarFlat.qmGhzClassicalCap8 ∧
    c5Report .graph = c5Report .mixed ∧
    (∀ (t : C5Report → Int), t (c5Report .graph) = t (c5Report .mixed)) :=
  ⟨rfl, c5_equal_reports, fun t => congrArg t c5_equal_reports⟩

theorem hostile_drop_grHolonomyTerms_collapses_tidal_detector :
    projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =
      projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal ∧
    piStarFlat.closedLoopPPlusNum4 = 4 ∧
    piStarTidal.closedLoopPPlusNum4 = 2 :=
  ⟨rfl, by decide, by decide⟩

#print axioms c5_report_shape
#print axioms c5_action_marginals
#print axioms c5_equal_reports
#print axioms c5_stabilizer_values
#print axioms c5_no_stabilizer_from_report
#print axioms c5_basis_parity_zero
#print axioms c5_parity_class_nonzero
#print axioms c5_retraction_defect
#print axioms ch07_19_sector_triangle_bounds
#print axioms gr_tidal_loop_regauge_invariant
#print axioms no_z2_hom_detects_s3_commutator
#print axioms cech_to_holonomy_bridge
#print axioms hostile_drop_qmPhaseTerms_collapses_ghz_and_c5
#print axioms hostile_drop_grHolonomyTerms_collapses_tidal_detector

end WitnessedDifference.CechToHolonomyBridge

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/DyadicEncounterHandover.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/DyadicEncounterHandover.lean`
- sha256: `3af2f307f595b4830d69b7660a1451cd9300e53565559adf3fbd371802e9e0ef`
- words: 2652

```lean
import Reasoning.EncounterTestimony
import Reasoning.ReportDescent
import WitnessedDifference.ResidueRefinement
import WitnessedDifference.NoSignallingCore
import WitnessedDifference.ChalmersCoreBridge

/-!
# DyadicEncounterHandover: Interacting Two-Observer `FirstPersonEncounterTerms` Composition Under `Prop. 2`

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, dependencies strictly within `{propext, Quot.sound}`).

Narrows `CH-11`, `UM-07`, `SD-08A`, and `OWE-11004` (`DER-16571`) while keeping constitutive
stalk/zombie exclusion open:
1. Separates intersubjective two-booth coordination `O_coord` (`16` trials over `Fin 4 x Fin 4`)
   from public unsealed packets (`0/16`) and certifies `ReportDescent.Descends` on sealed
   testimony at `2` bits under shared `HandoverSheet` `S_A = S_B` (`16/16`, with a `>= 2`-bit
   pigeonhole lower bound across the 4-element `(pulse_A = 0, pulse_B = 0)` fiber).
2. Under `Prop. 2` dark-copy lift `withDark st eA eB`, `q_sealed` is invariant in `(eA, eB)`
   and `O_stalk` fails to factor through `q_sealed` (`0/4`), even under `NoSignalling 2 2 2 2 P`,
   `S_A = S_B`, `SurvivesNTBijection`, and `AllNullQuantified` on non-supplied-premise candidates.
3. Explicit hostile mimics isolate every dropped term: dropping `SurvivesNTBijection` (`F-01`),
   dropping `AllNullQuantified`, breaking `S_A = S_B`, breaking `NoSignalling` (`sigTable`), and
   dropping `QualiaVerdictCertificate` / dark-twin invariance.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.DyadicEncounterHandover

open Reasoning.EncounterTestimony
  (Answer Account attribution pulse sealedAnswer)
open OmegaCodex.Reasoning.ReportDescent
  (Descends FibreConstant fin_injective_le descends_iff_fibre_constant)
open WitnessedDifference.NoSignallingCore
  (NoSignalling checkNoSignalling checkNoSignalling_sound coinTable sigTable sigTable_refused)
open WitnessedDifference.ChalmersCoreBridge
  (EnactedCarrierPi PublicOperationalTracePi publicOperationalTracePi fullShadowTerms
   ConstitutiveBridgeCandidate PubliclyGrounded NonCircularTerms SurvivesNTBijection
   AllNullQuantified FirstPersonEncounterTerms IsBijection CompatibleNullLift
   piStarFlat closedEncounterTerms)

-- ============================================================================
-- 1. Handover Sheets, Dyadic State, Public & Sealed Quotients, and Observables
-- ============================================================================

structure HandoverSheet where
  spA : Nat
  spB : Nat
  ev : Nat
  tellApartRule : Nat
  recordSchema : Nat
  handoverRule : Nat
  deriving DecidableEq, Repr

def canonicalSheet : HandoverSheet := ⟨1, 2, 3, 1, 1, 1⟩
def mismatchedSheet : HandoverSheet := ⟨1, 9, 3, 1, 1, 2⟩

inductive Qualia4 where
  | bot0 | bot1 | red | green
  deriving DecidableEq, Repr

def Qualia4.isNull : Qualia4 → Prop
  | .bot0 => True
  | .bot1 => True
  | .red => False
  | .green => False

structure DyadicBoothRecord where
  pi : EnactedCarrierPi
  acc : Account
  enc : FirstPersonEncounterTerms
  trial : Fin 4

structure DyadicState where
  boothA : DyadicBoothRecord
  boothB : DyadicBoothRecord
  darkA : Bool
  darkB : Bool

def withDark (st : DyadicState) (eA eB : Bool) : DyadicState :=
  { st with darkA := eA, darkB := eB }

def mkTrialAccount (sp ev : Nat) (tr : Fin 4) : Account where
  speaker := sp
  event := ev
  sealedBeforeReview := true
  confirmedAtReadback := true
  answer := if sealedAnswer tr then .yes else .no

def dyadicTrialState (i : Fin 16) (eA eB : Bool) : DyadicState :=
  let tA : Fin 4 := ⟨i.val / 4, by have := i.isLt; omega⟩
  let tB : Fin 4 := ⟨i.val % 4, by have := i.isLt; omega⟩
  ⟨⟨piStarFlat, mkTrialAccount canonicalSheet.spA canonicalSheet.ev tA, closedEncounterTerms, tA⟩,
   ⟨piStarFlat, mkTrialAccount canonicalSheet.spB canonicalSheet.ev tB, closedEncounterTerms, tB⟩,
   eA, eB⟩

def dyadicCorner4 (j : Fin 4) : Fin 16 :=
  match j.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨4, by decide⟩
  | _ => ⟨5, by decide⟩

structure PublicHandoverView where
  traceA : PublicOperationalTracePi
  traceB : PublicOperationalTracePi
  sameSheet : Bool
  pulseA : Fin 2
  pulseB : Fin 2
  noSignallingOk : Bool
  deriving DecidableEq, Repr

def q_pub (S_A S_B : HandoverSheet) (P : Nat → Nat → Nat → Nat → Int)
    (st : DyadicState) : PublicHandoverView where
  traceA := publicOperationalTracePi fullShadowTerms st.boothA.pi
  traceB := publicOperationalTracePi fullShadowTerms st.boothB.pi
  sameSheet := S_A == S_B
  pulseA := pulse st.boothA.trial
  pulseB := pulse st.boothB.trial
  noSignallingOk := checkNoSignalling 2 2 2 2 P

structure SealedHandoverView where
  pub : PublicHandoverView
  ansA : Answer
  ansB : Answer
  deriving DecidableEq

def q_sealed (S_A S_B : HandoverSheet) (P : Nat → Nat → Nat → Nat → Int)
    (st : DyadicState) : SealedHandoverView where
  pub := q_pub S_A S_B P st
  ansA := st.boothA.acc.answer
  ansB := st.boothB.acc.answer

def O_coord (S_A S_B : HandoverSheet) (st : DyadicState) : Bool × Option Bool × Option Bool :=
  if S_A == S_B then
    (true,
     attribution S_A.spA S_A.ev st.boothA.acc,
     attribution S_B.spB S_B.ev st.boothB.acc)
  else
    (false, none, none)

def O_stalk (st : DyadicState) : Bool × Bool :=
  (st.boothA.enc.closesStalk st.boothA.pi && st.darkA,
   st.boothB.enc.closesStalk st.boothB.pi && st.darkB)

def coordCodeInt (S_A S_B : HandoverSheet) (st : DyadicState) : Int :=
  match O_coord S_A S_B st with
  | (false, _, _) => -1
  | (true, some a, some b) =>
      (if a then 2 else 0) + (if b then 1 else 0)
  | (true, _, _) => -2

-- ============================================================================
-- 2. Mainline Theorems: Coordination vs Public Packets, 2-Bit Bound, & Prop. 2
-- ============================================================================

theorem dyadic_public_insufficiency
    (S_A S_B : HandoverSheet) (P : Nat → Nat → Nat → Nat → Int)
    (hSA : S_A = canonicalSheet) (hS : S_A = S_B)
    (f : PublicHandoverView → Option Bool × Option Bool) :
    ∃ st : DyadicState,
      O_coord S_A S_B st ≠
        (true, (f (q_pub S_A S_B P st)).1, (f (q_pub S_A S_B P st)).2) := by
  subst hS
  subst hSA
  let st0 := dyadicTrialState ⟨0, by decide⟩ false false
  let st1 := dyadicTrialState ⟨5, by decide⟩ false false
  have hPubEq : q_pub canonicalSheet canonicalSheet P st0 =
      q_pub canonicalSheet canonicalSheet P st1 := rfl
  have hC0 : O_coord canonicalSheet canonicalSheet st0 = (true, some true, some true) := rfl
  have hC1 : O_coord canonicalSheet canonicalSheet st1 = (true, some false, some false) := rfl
  cases h : (f (q_pub canonicalSheet canonicalSheet P st0)).1 with
  | none =>
      exact ⟨st0, fun heq => by rw [hC0, h] at heq; cases heq⟩
  | some b =>
      cases b with
      | false =>
          exact ⟨st0, fun heq => by rw [hC0, h] at heq; cases heq⟩
      | true =>
          refine ⟨st1, fun heq => ?_⟩
          rw [← hPubEq, h] at heq
          rw [hC1] at heq
          cases heq

theorem dyadic_sealed_descends_and_needs_two_bits
    (P : Nat → Nat → Nat → Nat → Int) :
    Descends (fun i : Fin 16 => q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i false false))
             (fun i : Fin 16 => coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState i false false)) ∧
    (∀ (k : Nat) (extra : Fin 16 → Fin k)
        (g : PublicHandoverView → Fin k → Int),
      (∀ i : Fin 16,
        coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState i false false) =
          g (q_pub canonicalSheet canonicalSheet P (dyadicTrialState i false false)) (extra i)) →
      4 ≤ k) := by
  refine ⟨?_, ?_⟩
  · rw [descends_iff_fibre_constant]
    intro i1 i2 hq
    have hns : (q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i1 false false)).ansA =
        (q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i2 false false)).ansA ∧
        (q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i1 false false)).ansB =
        (q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i2 false false)).ansB :=
      ⟨congrArg SealedHandoverView.ansA hq, congrArg SealedHandoverView.ansB hq⟩
    dsimp [coordCodeInt, O_coord, dyadicTrialState, attribution, q_sealed, mkTrialAccount] at hns ⊢
    rcases hns with ⟨hA, hB⟩
    rw [hA, hB]
  · intro k extra g hAns
    apply fin_injective_le 4 k (fun j => extra (dyadicCorner4 j))
    intro j1 j2 hExt
    have hPub : ∀ j : Fin 4,
        q_pub canonicalSheet canonicalSheet P (dyadicTrialState (dyadicCorner4 j) false false) =
          q_pub canonicalSheet canonicalSheet P (dyadicTrialState ⟨0, by decide⟩ false false) := by
      rintro ⟨j, hj⟩
      match j with
      | 0 => dsimp [q_pub, dyadicTrialState, dyadicCorner4, pulse]
      | 1 => dsimp [q_pub, dyadicTrialState, dyadicCorner4, pulse]
      | 2 => dsimp [q_pub, dyadicTrialState, dyadicCorner4, pulse]; rfl
      | 3 => dsimp [q_pub, dyadicTrialState, dyadicCorner4, pulse]; rfl
      | n + 4 => exact False.elim (by omega)
    have hc0 : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 0) false false) = 3 := by decide
    have hc1 : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 1) false false) = 2 := by decide
    have hc2 : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 2) false false) = 1 := by decide
    have hc3 : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 3) false false) = 0 := by decide
    have hCodeEq : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 j1) false false) =
        coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 j2) false false) := by
      rw [hAns (dyadicCorner4 j1), hAns (dyadicCorner4 j2), hPub j1, hPub j2, hExt]
    rcases j1 with ⟨v1, hv1⟩
    rcases j2 with ⟨v2, hv2⟩
    match v1, v2 with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 3, 3 => rfl
    | 0, 1 => have hA : (⟨0, hv1⟩ : Fin 4) = 0 := rfl; have hB : (⟨1, hv2⟩ : Fin 4) = 1 := rfl; rw [hA, hB, hc0, hc1] at hCodeEq; cases hCodeEq
    | 0, 2 => have hA : (⟨0, hv1⟩ : Fin 4) = 0 := rfl; have hB : (⟨2, hv2⟩ : Fin 4) = 2 := rfl; rw [hA, hB, hc0, hc2] at hCodeEq; cases hCodeEq
    | 0, 3 => have hA : (⟨0, hv1⟩ : Fin 4) = 0 := rfl; have hB : (⟨3, hv2⟩ : Fin 4) = 3 := rfl; rw [hA, hB, hc0, hc3] at hCodeEq; cases hCodeEq
    | 1, 0 => have hA : (⟨1, hv1⟩ : Fin 4) = 1 := rfl; have hB : (⟨0, hv2⟩ : Fin 4) = 0 := rfl; rw [hA, hB, hc1, hc0] at hCodeEq; cases hCodeEq
    | 1, 2 => have hA : (⟨1, hv1⟩ : Fin 4) = 1 := rfl; have hB : (⟨2, hv2⟩ : Fin 4) = 2 := rfl; rw [hA, hB, hc1, hc2] at hCodeEq; cases hCodeEq
    | 1, 3 => have hA : (⟨1, hv1⟩ : Fin 4) = 1 := rfl; have hB : (⟨3, hv2⟩ : Fin 4) = 3 := rfl; rw [hA, hB, hc1, hc3] at hCodeEq; cases hCodeEq
    | 2, 0 => have hA : (⟨2, hv1⟩ : Fin 4) = 2 := rfl; have hB : (⟨0, hv2⟩ : Fin 4) = 0 := rfl; rw [hA, hB, hc2, hc0] at hCodeEq; cases hCodeEq
    | 2, 1 => have hA : (⟨2, hv1⟩ : Fin 4) = 2 := rfl; have hB : (⟨1, hv2⟩ : Fin 4) = 1 := rfl; rw [hA, hB, hc2, hc1] at hCodeEq; cases hCodeEq
    | 2, 3 => have hA : (⟨2, hv1⟩ : Fin 4) = 2 := rfl; have hB : (⟨3, hv2⟩ : Fin 4) = 3 := rfl; rw [hA, hB, hc2, hc3] at hCodeEq; cases hCodeEq
    | 3, 0 => have hA : (⟨3, hv1⟩ : Fin 4) = 3 := rfl; have hB : (⟨0, hv2⟩ : Fin 4) = 0 := rfl; rw [hA, hB, hc3, hc0] at hCodeEq; cases hCodeEq
    | 3, 1 => have hA : (⟨3, hv1⟩ : Fin 4) = 3 := rfl; have hB : (⟨1, hv2⟩ : Fin 4) = 1 := rfl; rw [hA, hB, hc3, hc1] at hCodeEq; cases hCodeEq
    | 3, 2 => have hA : (⟨3, hv1⟩ : Fin 4) = 3 := rfl; have hB : (⟨2, hv2⟩ : Fin 4) = 2 := rfl; rw [hA, hB, hc3, hc2] at hCodeEq; cases hCodeEq
    | n + 4, _ => exact False.elim (by omega)
    | _, n + 4 => exact False.elim (by omega)

theorem dyadic_handover_coord_vs_stalk
    (S_A S_B : HandoverSheet) (P : Nat → Nat → Nat → Nat → Int)
    (hSA : S_A = canonicalSheet) (hS : S_A = S_B) :
    (∀ f : PublicHandoverView → Option Bool × Option Bool,
      ∃ st, O_coord S_A S_B st ≠
        (true, (f (q_pub S_A S_B P st)).1, (f (q_pub S_A S_B P st)).2)) ∧
    Descends (fun i : Fin 16 => q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i false false))
             (fun i : Fin 16 => coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState i false false)) ∧
    (∀ st eA eB,
      q_sealed S_A S_B P (withDark st eA eB) =
        q_sealed S_A S_B P (withDark st false false)) ∧
    (¬ ∃ dec : SealedHandoverView → Bool × Bool,
      ∀ st, dec (q_sealed S_A S_B P st) = O_stalk st) := by
  refine ⟨dyadic_public_insufficiency S_A S_B P hSA hS,
    (dyadic_sealed_descends_and_needs_two_bits P).1,
    fun _ _ _ => rfl, ?_⟩
  rintro ⟨dec, hdec⟩
  let stF := dyadicTrialState ⟨0, by decide⟩ false false
  let stT := dyadicTrialState ⟨0, by decide⟩ true true
  have hQ : q_sealed S_A S_B P stF = q_sealed S_A S_B P stT := rfl
  have hF : O_stalk stF = (false, false) := rfl
  have hT : O_stalk stT = (true, true) := rfl
  have hEq : O_stalk stF = O_stalk stT :=
    (hdec stF).symm.trans ((congrArg dec hQ).trans (hdec stT))
  rw [hF, hT] at hEq
  cases hEq

-- ============================================================================
-- 3. Five Hostile Finite Mimic Theorems (`survivesNT`, `AllNull`, `S_A=S_B`, `NS`, Dark Twin)
-- ============================================================================

def swapRedGreenQ : Qualia4 → Qualia4
  | .bot0 => .bot0
  | .bot1 => .bot1
  | .red => .green
  | .green => .red

def deceptiveRedGreenCandidate :
    ConstitutiveBridgeCandidate (EnactedCarrierPi × EnactedCarrierPi) (Qualia4 × Qualia4) Bool where
  r := fun _ => true
  s := fun qq => match qq.1, qq.2 with | .red, .red => true | .red, .green => true | _, _ => false
  nullSet := fun qq => Qualia4.isNull qq.1 ∨ Qualia4.isNull qq.2
  isComparator := fun _ => False
  isEnacted := fun _ => True
  antecedent := fun _ => True
  bridgePremiseSupplied := true

theorem hostile_drop_survives_nt_bijection :
    AllNullQuantified deceptiveRedGreenCandidate ∧
    ¬ SurvivesNTBijection deceptiveRedGreenCandidate := by
  refine ⟨⟨⟨(.bot0, .bot0), (.bot1, .bot0), Or.inl trivial, Or.inl trivial, by decide⟩, ?_⟩, ?_⟩
  · intro _ _ _ qq hnull
    rcases qq with ⟨q1, q2⟩
    cases q1 <;> cases q2
    all_goals
      try (intro hEq; cases hEq)
    · rcases hnull with h | h <;> cases h
    · rcases hnull with h | h <;> cases h
  · intro ⟨_, hSig, _⟩
    let σ : Qualia4 × Qualia4 → Qualia4 × Qualia4 := fun qq => (swapRedGreenQ qq.1, qq.2)
    have hBij : IsBijection σ σ := by
      refine ⟨?_, ?_⟩ <;>
      · rintro ⟨q1, q2⟩
        cases q1 <;> rfl
    have hNull : ∀ qq : Qualia4 × Qualia4,
        deceptiveRedGreenCandidate.nullSet (σ qq) ↔ deceptiveRedGreenCandidate.nullSet qq := by
      rintro ⟨q1, q2⟩
      cases q1 <;> cases q2 <;> exact Iff.rfl
    have hEq := hSig σ σ hBij hNull (.red, .red) (by
      intro h
      rcases h with h1 | h2
      · cases h1
      · cases h2)
    exact Bool.noConfusion hEq

theorem hostile_drop_all_null_quantified :
    ∃ c : ConstitutiveBridgeCandidate (EnactedCarrierPi × EnactedCarrierPi) (Qualia4 × Qualia4) Bool,
      (∀ pi, c.isEnacted pi → c.antecedent (pi, true) → c.r (pi, true) ≠ c.s (.bot0, .bot0)) ∧
      c.r ((piStarFlat, piStarFlat), true) = c.s (.bot1, .bot0) ∧
      ¬ AllNullQuantified c := by
  let c : ConstitutiveBridgeCandidate (EnactedCarrierPi × EnactedCarrierPi) (Qualia4 × Qualia4) Bool :=
    { r := fun _ => true
      s := fun qq => match qq.1 with | .bot0 => false | _ => true
      nullSet := fun qq => qq.1 = .bot0 ∨ qq.1 = .bot1
      isComparator := fun _ => False
      isEnacted := fun _ => True
      antecedent := fun _ => True
      bridgePremiseSupplied := true }
  refine ⟨c, ?_, rfl, ?_⟩
  · intro _ _ _ h; cases h
  · intro ⟨_, hAll⟩
    have hBad := hAll (piStarFlat, piStarFlat) trivial trivial (.bot1, .bot0) (Or.inr rfl)
    exact hBad rfl

theorem hostile_drop_shared_sheet_terms (st : DyadicState) :
    canonicalSheet ≠ mismatchedSheet →
    O_coord canonicalSheet mismatchedSheet st = (false, none, none) := by
  intro _
  rfl

theorem hostile_drop_no_signalling :
    checkNoSignalling 2 2 2 2 coinTable = true ∧
    checkNoSignalling 2 2 2 2 sigTable = false ∧
    (∃ dec : SealedHandoverView → Bool × Bool,
      (∀ st, (q_pub canonicalSheet canonicalSheet sigTable st).noSignallingOk = false) ∧
      dec (q_sealed canonicalSheet canonicalSheet sigTable (dyadicTrialState ⟨0, by decide⟩ false false)) =
        (sigTable 0 0 0 0 == 1, sigTable 0 1 0 0 == 1)) := by
  refine ⟨by decide, sigTable_refused, ⟨fun _ => (true, false), fun _ => rfl, rfl⟩⟩

theorem hostile_drop_verdict_certificate_dark_twin :
    q_sealed canonicalSheet canonicalSheet coinTable (dyadicTrialState ⟨0, by decide⟩ false true) =
      q_sealed canonicalSheet canonicalSheet coinTable (dyadicTrialState ⟨0, by decide⟩ true true) ∧
    O_coord canonicalSheet canonicalSheet (dyadicTrialState ⟨0, by decide⟩ false true) =
      O_coord canonicalSheet canonicalSheet (dyadicTrialState ⟨0, by decide⟩ true true) ∧
    O_stalk (dyadicTrialState ⟨0, by decide⟩ false true) ≠
      O_stalk (dyadicTrialState ⟨0, by decide⟩ true true) := by
  refine ⟨rfl, rfl, by decide⟩

#print axioms dyadic_public_insufficiency
#print axioms dyadic_sealed_descends_and_needs_two_bits
#print axioms dyadic_handover_coord_vs_stalk
#print axioms hostile_drop_survives_nt_bijection
#print axioms hostile_drop_all_null_quantified
#print axioms hostile_drop_shared_sheet_terms
#print axioms hostile_drop_no_signalling
#print axioms hostile_drop_verdict_certificate_dark_twin

end WitnessedDifference.DyadicEncounterHandover

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/GaussianQuadraticSelector.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/GaussianQuadraticSelector.lean`
- sha256: `41f826dd0689839078b694b84c470d0dee56b830af63afaca05129c722246da3`
- words: 20767
- also_byte_identical:
  - `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/src/WitnessedDifference/GaussianQuadraticSelector.lean`

```lean
import WitnessedDifference.FiniteHermitianization

/-!
# Separable and non-separable Gaussian-integer readout classification under mixing (Milestone 3.6)

Core-only Lean 4.33 formalization (imports `WitnessedDifference.FiniteHermitianization` only;
axioms within `propext` and `Quot.sound`; zero `Classical.choice`).

Setting. Each sector carries a Gaussian integer `z ∈ ℤ[i]` (`GI := Int × Int`).
A separable readout assigns anchored nonnegative rational sector maps `u_j : GI → Rat`
(`u_j(0) = 0`, `0 ≤ u_j(z)`, with at least one positive value `0 < u_{j₀}(z₀)`) whose sum scales
by a constant `c : Rat` under a reversible mixing map.

Main results:
1. **Sylvester Hadamard rigidity (`k ≥ 1`, `N = 2^k`, covering `N = 2, 4, 8`)**:
   * Paired spikes `v_i(z) = u_i(z) + u_i(-z)` force `c = 2^k` (`separable_multiplier_forced`),
     ruling out `c = 2` at `N = 4` (`n4_c_ne_two`).
   * Subtracted spikes `d_i(z) = u_i(z) - u_i(-z)` satisfy `H_N d = c d` and `H_N (H_N d) = N d`,
     forcing `(N^2 - N) d = 0`, so every `u_j` is even and all sector maps coincide: `u_j = q`
     (`separable_even_and_equal`).
   * Two-sector inputs yield the parallelogram identity `q(a + b) + q(a - b) = 2 (q(a) + q(b))`
     (`separable_parallelogram`).
   * Lattice polarization without dividing lattice points by two shows `q(m, n) = A m^2 + 2 B m n + C n^2`
     with rational `A, B, C` satisfying `0 ≤ A`, `0 ≤ C`, and `0 ≤ A C - B^2` (`parallelogram_iff_quadratic`,
     `nonneg_quadratic_iff_psd`, `separable_sylvester_iff_psd`).
2. **Quarter-turn invariance term (`OWE-10310`), finite-test non-forcing, and cyclic `C_4` mixing**:
   * Quarter-turn invariance `q(i z) = q(z)` holds on `A m^2 + 2 B m n + C n^2` iff `A = C` and `B = 0`,
     selecting isotropic multiples `A (m^2 + n^2)` (`quarter_turn_iff_isotropic`).
   * Without quarter-turn invariance, anisotropic forms such as `q(m, n) = m^2` and
     `q(m, n) = 2 m^2 + 2 m n + n^2` keep weight under every `H_{2^k}` (`anisotropic_witnesses_keep_weight`).
   * No finite input-pair test list forces the isotropic square: for any finite list of tested
     pairs, an explicit readout agrees with `m^2 + n^2` on every tested input and output while
     differing outside the tested window (`no_finite_pair_list_forces_square`).
   * Under the four-sector cyclic Fourier transform `C_4` (whose entries `{1, i, -1, -i}` include
     the quarter turn), arbitrary separable weight-keeping forces `c = 4`, equal sector maps,
     AND `q(m, n) = A (m^2 + n^2)` without supplying quarter-turn invariance as a separate term
     (`cyclic_c4_forces_isotropic`).
3. **Non-separable readout classification under `H_2` (decisive negative on deriving separability)**:
   * Constructive `H_2`-orbit peeling on `GI × GI` decomposes every nonzero pair uniquely as
     `H_2^k s` for a seed `s` outside the image of `H_2` (`orbitDecomp_spec`, `orbitDecomp_step`).
   * General anchored nonnegative `H_2` weight-keepers classify by `R(H_2^k s) = c^k f(s)` for
     arbitrary `0 ≤ c` and arbitrary nonnegative seed map `f`, realizing every rational `0 ≤ c`,
     including `c = 0, 1, 2, 3` (`seedReadout_keeps_weight`, `every_nonneg_multiplier_realized`).
   * Even among nonnegative quadratic forms at `c = 2`, `R(a, b) = 3 (Re a)^2 + 2 (Re a)(Re b) + (Re b)^2`
     keeps weight under `H_2` yet fails separability (`positive_quadratic_nonseparable_witness`).
   * Separability of an anchored readout holds iff `R(a, b) = R(a, 0) + R(0, b)` (`separable_iff_axis_sum`);
     swap and independent sign symmetries without quadraticity do not force separability
     (`symmetric_nonseparable_witness`).
-/

namespace WitnessedDifference.GaussianQuadraticSelector

open WitnessedDifference.FiniteHermitianization

set_option linter.unusedSimpArgs false

instance : Std.Associative (· + · : Q → Q → Q) := ⟨Q.add_assoc⟩
instance : Std.Commutative (· + · : Q → Q → Q) := ⟨Q.add_comm⟩
instance : Std.Associative (· * · : Q → Q → Q) := ⟨Q.mul_assoc⟩
instance : Std.Commutative (· * · : Q → Q → Q) := ⟨Q.mul_comm⟩

macro "q_expand" : tactic =>
  `(tactic| simp only [
    Q.sub_eq_add_neg, Q.two_mul, Q.mul_two,
    Q.mul_add, Q.add_mul, Q.mul_sub, Q.sub_mul,
    Q.mul_neg, Q.neg_mul,
    Q.neg_add, Q.neg_neg, Q.neg_zero,
    Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero,
    Q.add_zero, Q.zero_add])

/-! ## 1. Gaussian integer lattice `GI` and rational helper lemmas -/

abbrev GI := Int × Int

def gzero : GI := (0, 0)
def gone : GI := (1, 0)
def gi : GI := (0, 1)
def gadd (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
def gneg (x : GI) : GI := (-x.1, -x.2)
def gsub (x y : GI) : GI := (x.1 - y.1, x.2 - y.2)
def gturn (x : GI) : GI := (-x.2, x.1)
def gscale (k : Int) (x : GI) : GI := (k * x.1, k * x.2)

theorem gneg_gneg (x : GI) : gneg (gneg x) = x := by
  cases x; simp only [gneg, Prod.mk.injEq]; constructor <;> omega

theorem gturn_gturn (x : GI) : gturn (gturn x) = gneg x := by
  cases x; rfl

theorem gneg_gturn (x : GI) : gneg (gturn x) = gturn (gneg x) := by
  cases x; rfl

theorem gsub_gneg (x y : GI) : gsub (gneg x) (gneg y) = gneg (gsub x y) := by
  cases x; cases y; simp only [gsub, gneg, Prod.mk.injEq]; constructor <;> omega

theorem gadd_gneg (x y : GI) : gadd (gneg x) (gneg y) = gneg (gadd x y) := by
  cases x; cases y; simp only [gadd, gneg, Prod.mk.injEq]; constructor <;> omega

theorem gi_basis_decomp (z : GI) : z = gadd (gscale z.1 gone) (gscale z.2 gi) := by
  cases z; simp only [gadd, gscale, gone, gi, Prod.mk.injEq]; constructor <;> omega

theorem rat_ofInt_add (a b : Int) : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b := by
  apply Quotient.sound
  change (a + b) * (1 * 1) = (a * 1 + b * 1) * 1
  int_ring

theorem rat_ofInt_neg (a : Int) : Q.ofInt (-a) = -Q.ofInt a := by
  apply Quotient.sound
  change (-a) * 1 = (-a) * 1
  rfl

theorem rat_ofInt_sub (a b : Int) : Q.ofInt (a - b) = Q.ofInt a - Q.ofInt b := by
  apply Quotient.sound
  change (a - b) * (1 * 1) = (a * 1 - b * 1) * 1
  int_ring

theorem rat_ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b := by
  apply Quotient.sound
  change (a * b) * (1 * 1) = (a * b) * 1
  int_ring

theorem rat_ofInt_pos {n : Int} (hn : 0 < n) : (0 : Rat) < Q.ofInt n := by
  change 0 * 1 < n * 1
  omega

theorem rat_ofInt_nonneg {n : Int} (hn : 0 ≤ n) : (0 : Rat) ≤ Q.ofInt n := by
  change 0 * 1 ≤ n * 1
  omega

theorem rat_eq_zero_of_antisymm {a : Rat} (h1 : 0 ≤ a) (h2 : a ≤ 0) : a = 0 := by
  induction a using Quotient.ind with
  | _ a =>
    change 0 * a.den ≤ a.num * 1 at h1
    change a.num * 1 ≤ 0 * a.den at h2
    have h0 : 0 * a.den = 0 := Int.zero_mul _
    exact (Q.mk_eq_zero_iff a).mpr (by omega)

theorem rat_cancel_pos_left {c x y : Rat} (hc : 0 < c) (h : c * x = c * y) : x = y := by
  have h1 : x ≤ y := Q.le_of_mul_le_mul_left (by rw [h]; exact (Q.le_iff_sub_nonneg _ _).mpr (by rw [Q.sub_self]; exact rat_ofInt_nonneg (Int.le_refl 0))) hc
  have h2 : y ≤ x := Q.le_of_mul_le_mul_left (by rw [h]; exact (Q.le_iff_sub_nonneg _ _).mpr (by rw [Q.sub_self]; exact rat_ofInt_nonneg (Int.le_refl 0))) hc
  have hd1 : 0 ≤ y - x := (Q.le_iff_sub_nonneg x y).mp h1
  have hd2 : y - x ≤ 0 := by
    have := (Q.le_iff_sub_nonneg y x).mp h2
    induction x using Quotient.ind with
    | _ rx =>
      induction y using Quotient.ind with
      | _ ry =>
        change 0 * (rx.den * ry.den) ≤ (rx.num * ry.den - ry.num * rx.den) * 1 at this
        change (ry.num * rx.den - rx.num * ry.den) * 1 ≤ 0 * (ry.den * rx.den)
        have z1 : 0 * (rx.den * ry.den) = 0 := Int.zero_mul _
        have z2 : 0 * (ry.den * rx.den) = 0 := Int.zero_mul _
        omega
  exact (Q.eq_of_sub_eq_zero (rat_eq_zero_of_antisymm hd1 hd2)).symm

theorem rat_le_refl (x : Rat) : x ≤ x := by
  rw [Q.le_iff_sub_nonneg, Q.sub_self]
  exact rat_ofInt_nonneg (Int.le_refl 0)

theorem rat_nonneg_of_pos_mul {c x : Rat} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  have h0 : c * 0 ≤ c * x := by rw [Q.mul_zero]; exact h
  exact Q.le_of_mul_le_mul_left h0 hc

theorem rat_lt_or_le_zero (x : Rat) : 0 < x ∨ x ≤ 0 := by
  induction x using Quotient.ind with
  | _ rx =>
    change (0 * rx.den < rx.num * 1) ∨ (rx.num * 1 ≤ 0 * rx.den)
    have h0 : 0 * rx.den = 0 := Int.zero_mul _
    omega

theorem rat_le_of_lt {x : Rat} (hx : 0 < x) : 0 ≤ x := by
  induction x using Quotient.ind with
  | _ rx =>
    change 0 * rx.den < rx.num * 1 at hx
    change 0 * rx.den ≤ rx.num * 1
    omega

theorem rat_pos_add_nonneg {x y : Rat} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      change 0 * rx.den < rx.num * 1 at hx
      change 0 * ry.den ≤ ry.num * 1 at hy
      change 0 * (rx.den * ry.den) < (rx.num * ry.den + ry.num * rx.den) * 1
      have hdx := rx.den_pos
      have hdy := ry.den_pos
      have zx : 0 * rx.den = 0 := Int.zero_mul _
      have zy : 0 * ry.den = 0 := Int.zero_mul _
      have zxy : 0 * (rx.den * ry.den) = 0 := Int.zero_mul _
      have p1 := Int.mul_pos (by omega : 0 < rx.num) hdy
      have p2 := Int.mul_nonneg (by omega : 0 ≤ ry.num) (Int.le_of_lt hdx)
      omega

theorem rat_lt_of_lt_of_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 0 < b := by
  have hd : 0 ≤ b - a := (Q.le_iff_sub_nonneg a b).mp hab
  have heq : a + (b - a) = b := by rat_ring
  rw [← heq]
  exact rat_pos_add_nonneg ha hd

/-! ## 2. Recursive Sylvester Hadamard family `H_{2^k}` -/

abbrev SIdx : Nat → Type
  | 0 => Unit
  | k + 1 => Bool × SIdx k

abbrev sIdxDecEq : (k : Nat) → DecidableEq (SIdx k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    let _ := sIdxDecEq k
    inferInstanceAs (DecidableEq (Bool × SIdx k))

attribute [local instance] sIdxDecEq

def zeroIdx : (k : Nat) → SIdx k
  | 0 => ()
  | k + 1 => (false, zeroIdx k)

def sSum : (k : Nat) → (SIdx k → Rat) → Rat
  | 0, f => f ()
  | k + 1, f => sSum k (fun i => f (false, i)) + sSum k (fun i => f (true, i))

def pow2 : Nat → Rat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_pos : (k : Nat) → (0 : Rat) < pow2 k
  | 0 => by decide
  | k + 1 => Q.mul_pos (by decide : (0 : Rat) < 2) (pow2_pos k)

theorem pow2_sub_one_pos : (k : Nat) → 1 ≤ k → (0 : Rat) < pow2 k - 1
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := pow2_sub_one_pos (k + 1) (by omega)
    have hp := pow2_pos (k + 1)
    have heq : pow2 (k + 2) - 1 = pow2 (k + 1) + (pow2 (k + 1) - 1) := by
      simp only [pow2]; rat_ring
    rw [heq]
    exact rat_pos_add_nonneg hp (rat_le_of_lt ih)

theorem sSum_add : (k : Nat) → (f g : SIdx k → Rat) →
    sSum k (fun i => f i + g i) = sSum k f + sSum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sSum, sSum_add k]
    rat_ring

theorem sSum_sub : (k : Nat) → (f g : SIdx k → Rat) →
    sSum k (fun i => f i - g i) = sSum k f - sSum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sSum, sSum_sub k]
    rat_ring

theorem sSum_smul : (k : Nat) → (c : Rat) → (f : SIdx k → Rat) →
    sSum k (fun i => c * f i) = c * sSum k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    simp only [sSum, sSum_smul k]
    rat_ring

theorem sSum_const : (k : Nat) → (c : Rat) → sSum k (fun _ => c) = pow2 k * c
  | 0, c => by simp only [sSum, pow2]; rat_ring
  | k + 1, c => by
    simp only [sSum, pow2, sSum_const k]
    rat_ring

theorem sSum_nonneg : (k : Nat) → (f : SIdx k → Rat) → (∀ i, 0 ≤ f i) → 0 ≤ sSum k f
  | 0, _f, hf => hf ()
  | k + 1, _f, hf =>
    Q.add_nonneg (sSum_nonneg k _ (fun i => hf (false, i))) (sSum_nonneg k _ (fun i => hf (true, i)))

theorem term_le_sSum : (k : Nat) → (f : SIdx k → Rat) → (∀ i, 0 ≤ f i) → (j : SIdx k) →
    f j ≤ sSum k f
  | 0, f, _, () => rat_le_refl (f ())
  | k + 1, f, hf, (false, j) => by
    simp only [sSum]
    have h1 := term_le_sSum k (fun i => f (false, i)) (fun i => hf (false, i)) j
    have h2 := sSum_nonneg k (fun i => f (true, i)) (fun i => hf (true, i))
    rw [Q.le_iff_sub_nonneg] at h1 ⊢
    have heq : sSum k (fun i => f (false, i)) + sSum k (fun i => f (true, i)) - f (false, j) =
        (sSum k (fun i => f (false, i)) - f (false, j)) + sSum k (fun i => f (true, i)) := by rat_ring
    rw [heq]
    exact Q.add_nonneg h1 h2
  | k + 1, f, hf, (true, j) => by
    simp only [sSum]
    have h1 := sSum_nonneg k (fun i => f (false, i)) (fun i => hf (false, i))
    have h2 := term_le_sSum k (fun i => f (true, i)) (fun i => hf (true, i)) j
    rw [Q.le_iff_sub_nonneg] at h2 ⊢
    have heq : sSum k (fun i => f (false, i)) + sSum k (fun i => f (true, i)) - f (true, j) =
        sSum k (fun i => f (false, i)) + (sSum k (fun i => f (true, i)) - f (true, j)) := by rat_ring
    rw [heq]
    exact Q.add_nonneg h1 h2

def spike (k : Nat) (j : SIdx k) (z : GI) : SIdx k → GI :=
  fun i => if i = j then z else gzero

theorem sSum_on_spike : (k : Nat) → (u : SIdx k → GI → Rat) → (hu0 : ∀ i, u i gzero = 0) →
    (j : SIdx k) → (z : GI) → sSum k (fun i => u i (spike k j z i)) = u j z
  | 0, u, _, (), z => by unfold sSum spike; dsimp only; rw [if_pos rfl]
  | k + 1, u, hu0, (false, j), z => by
    simp only [sSum]
    have hL : (fun i => u (false, i) (spike (k + 1) (false, j) z (false, i))) =
        (fun i => u (false, i) (spike k j z i)) := by
      funext i; unfold spike
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (false, i) ≠ (false, j) := fun e => hij (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hij]
    have hR : (fun i => u (true, i) (spike (k + 1) (false, j) z (true, i))) = fun _ => 0 := by
      funext i; unfold spike
      have hne : (true, i) ≠ (false, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne, hu0 (true, i)]
    rw [hL, hR, sSum_on_spike k (fun i => u (false, i)) (fun i => hu0 (false, i)) j z,
      sSum_const k 0, Q.mul_zero, Q.add_zero]
  | k + 1, u, hu0, (true, j), z => by
    simp only [sSum]
    have hL : (fun i => u (false, i) (spike (k + 1) (true, j) z (false, i))) = fun _ => 0 := by
      funext i; unfold spike
      have hne : (false, i) ≠ (true, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne, hu0 (false, i)]
    have hR : (fun i => u (true, i) (spike (k + 1) (true, j) z (true, i))) =
        (fun i => u (true, i) (spike k j z i)) := by
      funext i; unfold spike
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (true, i) ≠ (true, j) := fun e => hij (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hij]
    rw [hL, hR, sSum_on_spike k (fun i => u (true, i)) (fun i => hu0 (true, i)) j z,
      sSum_const k 0, Q.mul_zero, Q.zero_add]

def sylvester : (k : Nat) → (SIdx k → GI) → (SIdx k → GI)
  | 0, x => x
  | k + 1, x => fun p =>
    let u := sylvester k (fun j => x (false, j)) p.2
    let v := sylvester k (fun j => x (true, j)) p.2
    if p.1 then gsub u v else gadd u v

def sSign : (k : Nat) → SIdx k → SIdx k → Bool
  | 0, (), () => false
  | k + 1, (b1, i1), (b2, i2) => xor (b1 && b2) (sSign k i1 i2)

theorem sSign_symm : (k : Nat) → (i j : SIdx k) → sSign k i j = sSign k j i
  | 0, (), () => rfl
  | k + 1, (b1, i1), (b2, i2) => by
    simp only [sSign, sSign_symm k i1 i2]
    cases b1 <;> cases b2 <;> rfl

theorem sSign_zero_right : (k : Nat) → (i : SIdx k) → sSign k i (zeroIdx k) = false
  | 0, () => rfl
  | k + 1, (b, i) => by simp [sSign, zeroIdx, sSign_zero_right k i]

theorem sylvester_zero : (k : Nat) → sylvester k (fun _ => gzero) = (fun _ => gzero)
  | 0 => rfl
  | k + 1 => by
    funext ⟨b, i⟩
    simp only [sylvester, sylvester_zero k]
    cases b <;> rfl

theorem sylvester_spike : (k : Nat) → (j : SIdx k) → (z : GI) → (i : SIdx k) →
    sylvester k (spike k j z) i = (if sSign k i j then gneg z else z)
  | 0, (), z, () => by unfold sylvester spike sSign; rw [if_pos rfl]; rfl
  | k + 1, (false, j), z, (b, i) => by
    have hL : (fun m => spike (k + 1) (false, j) z (false, m)) = spike k j z := by
      funext m; unfold spike
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, if_pos rfl]
      · have hne : (false, m) ≠ (false, j) := fun e => hmj (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hmj]
    have hR : (fun m => spike (k + 1) (false, j) z (true, m)) = (fun _ => gzero) := by
      funext m; unfold spike
      have hne : (true, m) ≠ (false, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne]
    simp only [sylvester, sSign, Bool.and_false, Bool.false_xor, hL, hR, sylvester_zero k,
      sylvester_spike k j z i]
    cases b <;> cases sSign k i j <;> cases z <;> simp [gadd, gsub, gneg, gzero]
  | k + 1, (true, j), z, (b, i) => by
    have hL : (fun m => spike (k + 1) (true, j) z (false, m)) = (fun _ => gzero) := by
      funext m; unfold spike
      have hne : (false, m) ≠ (true, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne]
    have hR : (fun m => spike (k + 1) (true, j) z (true, m)) = spike k j z := by
      funext m; unfold spike
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, if_pos rfl]
      · have hne : (true, m) ≠ (true, j) := fun e => hmj (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hmj]
    simp only [sylvester, sSign, Bool.and_true, hL, hR, sylvester_zero k,
      sylvester_spike k j z i]
    cases b <;> cases sSign k i j <;> cases z <;> simp [gadd, gsub, gneg, gzero]

def sylvesterRat : (k : Nat) → (SIdx k → Rat) → (SIdx k → Rat)
  | 0, f => f
  | k + 1, f => fun p =>
    let u := sylvesterRat k (fun j => f (false, j)) p.2
    let v := sylvesterRat k (fun j => f (true, j)) p.2
    if p.1 then u - v else u + v

theorem sylvesterRat_sq : (k : Nat) → (f : SIdx k → Rat) → (i : SIdx k) →
    sylvesterRat k (sylvesterRat k f) i = pow2 k * f i
  | 0, f, () => by simp only [sylvesterRat, pow2]; rat_ring
  | k + 1, f, (b, i) => by
    have lin_add : ∀ (m : Nat) (g1 g2 : SIdx m → Rat) (x : SIdx m),
        sylvesterRat m (fun y => g1 y + g2 y) x = sylvesterRat m g1 x + sylvesterRat m g2 x := by
      intro m
      induction m with
      | zero => intro _ _ (); rfl
      | succ m ih =>
        intro g1 g2 ⟨bb, xx⟩
        simp only [sylvesterRat, ih]
        cases bb <;> dsimp <;> rat_ring
    have lin_sub : ∀ (m : Nat) (g1 g2 : SIdx m → Rat) (x : SIdx m),
        sylvesterRat m (fun y => g1 y - g2 y) x = sylvesterRat m g1 x - sylvesterRat m g2 x := by
      intro m
      induction m with
      | zero => intro _ _ (); rfl
      | succ m ih =>
        intro g1 g2 ⟨bb, xx⟩
        simp only [sylvesterRat, ih]
        cases bb <;> dsimp <;> rat_ring
    simp only [sylvesterRat, pow2, ite_true, Bool.false_eq_true, ite_false]
    rw [lin_add k, lin_sub k, sylvesterRat_sq k, sylvesterRat_sq k]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> rat_ring

theorem sylvesterRat_as_signed_sum : (k : Nat) → (f : SIdx k → Rat) → (j : SIdx k) →
    sSum k (fun i => if sSign k i j then -f i else f i) = sylvesterRat k f j
  | 0, f, () => rfl
  | k + 1, f, (b, j) => by
    simp only [sSum, sylvesterRat, sSign]
    cases b with
    | false =>
      simp only [Bool.and_false, Bool.false_xor]
      rw [sylvesterRat_as_signed_sum k (fun i => f (false, i)) j,
          sylvesterRat_as_signed_sum k (fun i => f (true, i)) j]
      rfl
    | true =>
      simp only [Bool.and_true, Bool.false_xor, ite_true]
      have hneg : (fun i => if xor true (sSign k i j) then -f (true, i) else f (true, i)) =
          (fun i => (-1 : Rat) * (if sSign k i j then -f (true, i) else f (true, i))) := by
        funext i; cases sSign k i j <;> simp <;> rat_ring
      rw [hneg, sSum_smul k (-1),
          sylvesterRat_as_signed_sum k (fun i => f (false, i)) j,
          sylvesterRat_as_signed_sum k (fun i => f (true, i)) j]
      rat_ring

/-! ## 3. Separable rigidity for `H_{2^k}` (`k ≥ 1`) -/

structure SeparableKeep (k : Nat) (u : SIdx k → GI → Rat) (c : Rat) : Prop where
  anchored : ∀ j, u j gzero = 0
  nonneg : ∀ j z, 0 ≤ u j z
  nontrivial : ∃ j0 z0, 0 < u j0 z0
  keeps : ∀ x : SIdx k → GI,
    sSum k (fun i => u i (sylvester k x i)) = c * sSum k (fun j => u j (x j))

theorem paired_spike_identity {k : Nat} {u : SIdx k → GI → Rat} {c : Rat}
    (h : SeparableKeep k u c) (j : SIdx k) (z : GI) :
    sSum k (fun i => u i z + u i (gneg z)) = c * (u j z + u j (gneg z)) := by
  have h1 := h.keeps (spike k j z)
  have h2 := h.keeps (spike k j (gneg z))
  rw [sSum_on_spike k u h.anchored j z] at h1
  rw [sSum_on_spike k u h.anchored j (gneg z)] at h2
  have hsum : sSum k (fun i => u i (sylvester k (spike k j z) i)) +
      sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) =
      sSum k (fun i => u i z + u i (gneg z)) := by
    rw [← sSum_add]
    congr 1; funext i
    rw [sylvester_spike k j z i, sylvester_spike k j (gneg z) i, gneg_gneg]
    cases sSign k i j <;> simp [Q.add_comm]
  calc sSum k (fun i => u i z + u i (gneg z))
    _ = sSum k (fun i => u i (sylvester k (spike k j z) i)) +
        sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) := hsum.symm
    _ = c * u j z + c * u j (gneg z) := by rw [h1, h2]
    _ = c * (u j z + u j (gneg z)) := by rat_ring

theorem separable_multiplier_forced {k : Nat} {u : SIdx k → GI → Rat} {c : Rat}
    (h : SeparableKeep k u c) : c = pow2 k := by
  obtain ⟨j0, z0, hpos⟩ := h.nontrivial
  let v := fun j => u j z0 + u j (gneg z0)
  let S := sSum k v
  have hS_each : ∀ j, S = c * v j := fun j => paired_spike_identity h j z0
  have hsum : sSum k (fun _ => S) = sSum k (fun j => c * v j) := by
    congr 1; funext j; exact hS_each j
  rw [sSum_const k S, sSum_smul k c v] at hsum
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j => Q.add_nonneg (h.nonneg j z0) (h.nonneg j (gneg z0))
  have hv0_ge : u j0 z0 ≤ v j0 := by
    rw [Q.le_iff_sub_nonneg]
    have heq : v j0 - u j0 z0 = u j0 (gneg z0) := by dsimp [v]; rat_ring
    rw [heq]; exact h.nonneg j0 (gneg z0)
  have hS_ge_v0 : v j0 ≤ S := term_le_sSum k v hv_nonneg j0
  have hS_pos : 0 < S := by
    have hge : u j0 z0 ≤ S := by
      rw [Q.le_iff_sub_nonneg] at hv0_ge hS_ge_v0 ⊢
      have heq : S - u j0 z0 = (S - v j0) + (v j0 - u j0 z0) := by rat_ring
      rw [heq]; exact Q.add_nonneg hS_ge_v0 hv0_ge
    exact rat_lt_of_lt_of_le hpos hge
  have hcomm : S * pow2 k = S * c := by
    calc S * pow2 k = pow2 k * S := Q.mul_comm _ _
      _ = c * S := hsum
      _ = S * c := Q.mul_comm _ _
  exact (rat_cancel_pos_left hS_pos hcomm).symm

/-- At `N = 4` (`k = 2`), no separable weight-keeping readout has multiplier `c = 2`. -/
theorem n4_c_ne_two {u : SIdx 2 → GI → Rat} {c : Rat} (h : SeparableKeep 2 u c) : c ≠ 2 := by
  rw [separable_multiplier_forced h]
  decide

theorem separable_even_and_equal {k : Nat} (hk : 1 ≤ k) {u : SIdx k → GI → Rat} {c : Rat}
    (h : SeparableKeep k u c) :
    (∀ j z, u j (gneg z) = u j z) ∧ (∀ j z, u j z = u (zeroIdx k) z) := by
  have hc : c = pow2 k := separable_multiplier_forced h
  have heven : ∀ z j, u j (gneg z) = u j z := by
    intro z
    let d : SIdx k → Rat := fun i => u i z - u i (gneg z)
    have hd_eig : ∀ j, sylvesterRat k d j = pow2 k * d j := by
      intro j
      have h1 := h.keeps (spike k j z)
      have h2 := h.keeps (spike k j (gneg z))
      rw [sSum_on_spike k u h.anchored j z, hc] at h1
      rw [sSum_on_spike k u h.anchored j (gneg z), hc] at h2
      have hsub : sSum k (fun i => u i (sylvester k (spike k j z) i)) -
          sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) =
          sSum k (fun i => if sSign k i j then -d i else d i) := by
        rw [← sSum_sub]
        congr 1; funext i
        rw [sylvester_spike k j z i, sylvester_spike k j (gneg z) i, gneg_gneg]
        cases sSign k i j <;> dsimp [d] <;> rat_ring
      rw [sylvesterRat_as_signed_sum k d j] at hsub
      calc sylvesterRat k d j
        _ = sSum k (fun i => u i (sylvester k (spike k j z) i)) -
            sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) := hsub.symm
        _ = pow2 k * u j z - pow2 k * u j (gneg z) := by rw [h1, h2]
        _ = pow2 k * d j := by dsimp [d]; rat_ring
    have hd_fun : sylvesterRat k d = (fun j => pow2 k * d j) := funext hd_eig
    intro j
    have hsq := sylvesterRat_sq k d j
    have hlin : sylvesterRat k (fun m => pow2 k * d m) j = pow2 k * sylvesterRat k d j := by
      have smul_lem : ∀ (m : Nat) (s : Rat) (g : SIdx m → Rat) (x : SIdx m),
          sylvesterRat m (fun y => s * g y) x = s * sylvesterRat m g x := by
        intro m s
        induction m with
        | zero => intro _ (); rfl
        | succ m ih =>
          intro g ⟨b, x⟩
          simp only [sylvesterRat, ih]
          cases b <;> dsimp <;> rat_ring
      exact smul_lem k (pow2 k) d j
    rw [hd_fun, hlin, hd_eig j] at hsq
    have hzero : (pow2 k * (pow2 k - 1)) * d j = (pow2 k * (pow2 k - 1)) * 0 := by
      rw [Q.mul_zero]
      apply Q.eq_of_sub_eq_zero
      calc (pow2 k * (pow2 k - 1)) * d j - 0
        _ = pow2 k * (pow2 k * d j) - pow2 k * d j := by rat_ring
        _ = pow2 k * d j - pow2 k * d j := by rw [hsq]
        _ = 0 := Q.sub_self _
    have hfac_pos : 0 < pow2 k * (pow2 k - 1) :=
      Q.mul_pos (pow2_pos k) (pow2_sub_one_pos k hk)
    have hdj := rat_cancel_pos_left hfac_pos hzero
    exact (Q.eq_of_sub_eq_zero hdj).symm
  refine ⟨fun j z => heven z j, ?_⟩
  intro j z
  have hj := paired_spike_identity h j z
  have h0 := paired_spike_identity h (zeroIdx k) z
  rw [hc, heven z j] at hj
  rw [hc, heven z (zeroIdx k)] at h0
  have heq : (2 * pow2 k) * u j z = (2 * pow2 k) * u (zeroIdx k) z := by
    have p1 : pow2 k * (u j z + u j z) = (2 * pow2 k) * u j z := by rat_ring
    have p2 : pow2 k * (u (zeroIdx k) z + u (zeroIdx k) z) = (2 * pow2 k) * u (zeroIdx k) z := by rat_ring
    rw [← p1, ← hj, h0, p2]
  exact rat_cancel_pos_left (Q.mul_pos (by decide : (0 : Rat) < 2) (pow2_pos k)) heq

def twoSpike (k : Nat) (a b : GI) : SIdx (k + 1) → GI
  | (false, i) => spike k (zeroIdx k) a i
  | (true, i) => spike k (zeroIdx k) b i

theorem sylvester_twoSpike (k : Nat) (a b : GI) (i : SIdx k) :
    sylvester (k + 1) (twoSpike k a b) (false, i) = gadd a b ∧
    sylvester (k + 1) (twoSpike k a b) (true, i) = gsub a b := by
  have hL : (fun j => twoSpike k a b (false, j)) = spike k (zeroIdx k) a := rfl
  have hR : (fun j => twoSpike k a b (true, j)) = spike k (zeroIdx k) b := rfl
  simp only [sylvester, hL, hR, sylvester_spike k (zeroIdx k), sSign_zero_right k i, if_false]
  exact ⟨rfl, rfl⟩

theorem separable_parallelogram {k : Nat} {u : SIdx (k + 1) → GI → Rat} {c : Rat}
    (h : SeparableKeep (k + 1) u c) (a b : GI) :
    let q := u (zeroIdx (k + 1))
    q (gadd a b) + q (gsub a b) = 2 * (q a + q b) := by
  dsimp only
  have hc := separable_multiplier_forced h
  obtain ⟨_, heq_all⟩ := separable_even_and_equal (by omega) h
  let q := u (zeroIdx (k + 1))
  have hkeep := h.keeps (twoSpike k a b)
  have hLHS : sSum (k + 1) (fun p => u p (sylvester (k + 1) (twoSpike k a b) p)) =
      pow2 k * (q (gadd a b) + q (gsub a b)) := by
    simp only [sSum]
    have h0 : (fun i => u (false, i) (sylvester (k + 1) (twoSpike k a b) (false, i))) =
        (fun _ => q (gadd a b)) := by
      funext i
      rw [(sylvester_twoSpike k a b i).1, heq_all (false, i)]
    have h1 : (fun i => u (true, i) (sylvester (k + 1) (twoSpike k a b) (true, i))) =
        (fun _ => q (gsub a b)) := by
      funext i
      rw [(sylvester_twoSpike k a b i).2, heq_all (true, i)]
    rw [h0, h1, sSum_const k, sSum_const k]
    rat_ring
  have hRHS : sSum (k + 1) (fun p => u p (twoSpike k a b p)) = q a + q b := by
    simp only [sSum, twoSpike]
    have h0 : (fun i => u (false, i) (spike k (zeroIdx k) a i)) =
        (fun i => q (spike k (zeroIdx k) a i)) := by
      funext i; exact heq_all (false, i) _
    have h1 : (fun i => u (true, i) (spike k (zeroIdx k) b i)) =
        (fun i => q (spike k (zeroIdx k) b i)) := by
      funext i; exact heq_all (true, i) _
    rw [h0, h1,
        sSum_on_spike k (fun _ => q) (fun _ => h.anchored (zeroIdx (k + 1))) (zeroIdx k) a,
        sSum_on_spike k (fun _ => q) (fun _ => h.anchored (zeroIdx (k + 1))) (zeroIdx k) b]
  rw [hLHS, hRHS, hc] at hkeep
  apply rat_cancel_pos_left (pow2_pos k)
  calc pow2 k * (q (gadd a b) + q (gsub a b))
    _ = pow2 (k + 1) * (q a + q b) := hkeep
    _ = pow2 k * (2 * (q a + q b)) := by simp only [pow2]; rat_ring

/-! ## 4. Lattice polarization and rational PSD binary quadratic forms -/

def evalQ (A B C : Rat) (z : GI) : Rat :=
  A * Q.ofInt z.1 * Q.ofInt z.1 + 2 * B * Q.ofInt z.1 * Q.ofInt z.2 + C * Q.ofInt z.2 * Q.ofInt z.2

def IsPSD (A B C : Rat) : Prop :=
  0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ A * C - B * B

theorem evalQ_zero (A B C : Rat) : evalQ A B C gzero = 0 := by
  dsimp [evalQ, gzero]
  have z0 : Q.ofInt 0 = 0 := rfl
  rw [z0]
  rat_ring

theorem evalQ_parallelogram (A B C : Rat) (x y : GI) :
    evalQ A B C (gadd x y) + evalQ A B C (gsub x y) = 2 * (evalQ A B C x + evalQ A B C y) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  have p_sq : ∀ u v : Int,
      Q.ofInt (u + v) * Q.ofInt (u + v) + Q.ofInt (u - v) * Q.ofInt (u - v) =
      2 * (Q.ofInt u * Q.ofInt u + Q.ofInt v * Q.ofInt v) := by
    intro u v
    have hi : (u + v) * (u + v) + (u - v) * (u - v) = (u * u + v * v) + (u * u + v * v) := by int_ring
    rw [← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_add, hi, rat_ofInt_add, rat_ofInt_add,
      rat_ofInt_mul, rat_ofInt_mul, Q.two_mul]
  have p_bi :
      Q.ofInt (x1 + y1) * Q.ofInt (x2 + y2) + Q.ofInt (x1 - y1) * Q.ofInt (x2 - y2) =
      2 * (Q.ofInt x1 * Q.ofInt x2 + Q.ofInt y1 * Q.ofInt y2) := by
    have hi : (x1 + y1) * (x2 + y2) + (x1 - y1) * (x2 - y2) =
        (x1 * x2 + y1 * y2) + (x1 * x2 + y1 * y2) := by int_ring
    rw [← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_add, hi, rat_ofInt_add, rat_ofInt_add,
      rat_ofInt_mul, rat_ofInt_mul, Q.two_mul]
  dsimp [evalQ, gadd, gsub]
  have lhs_grp :
      A * Q.ofInt (x1 + y1) * Q.ofInt (x1 + y1) + 2 * B * Q.ofInt (x1 + y1) * Q.ofInt (x2 + y2) +
        C * Q.ofInt (x2 + y2) * Q.ofInt (x2 + y2) +
      (A * Q.ofInt (x1 - y1) * Q.ofInt (x1 - y1) + 2 * B * Q.ofInt (x1 - y1) * Q.ofInt (x2 - y2) +
        C * Q.ofInt (x2 - y2) * Q.ofInt (x2 - y2)) =
      A * (Q.ofInt (x1 + y1) * Q.ofInt (x1 + y1) + Q.ofInt (x1 - y1) * Q.ofInt (x1 - y1)) +
      (2 * B) * (Q.ofInt (x1 + y1) * Q.ofInt (x2 + y2) + Q.ofInt (x1 - y1) * Q.ofInt (x2 - y2)) +
      C * (Q.ofInt (x2 + y2) * Q.ofInt (x2 + y2) + Q.ofInt (x2 - y2) * Q.ofInt (x2 - y2)) := by
    q_expand; ac_rfl
  rw [lhs_grp, p_sq x1 y1, p_bi, p_sq x2 y2]
  q_expand; ac_rfl

theorem parallelogram_even {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (y : GI) :
    q (gneg y) = q y := by
  have h := hp gzero y
  have e1 : gadd gzero y = y := by cases y; simp [gadd, gzero]
  have e2 : gsub gzero y = gneg y := by cases y; simp [gsub, gneg, gzero]
  rw [e1, e2, hq0] at h
  apply Q.eq_of_sub_eq_zero
  calc q (gneg y) - q y
    _ = (q y + q (gneg y)) - 2 * (0 + q y) := by rat_ring
    _ = 2 * (0 + q y) - 2 * (0 + q y) := by rw [h]
    _ = 0 := Q.sub_self _

theorem parallelogram_double {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x : GI) :
    q (gadd x x) = 4 * q x := by
  have h := hp x x
  have e2 : gsub x x = gzero := by cases x; simp [gsub, gzero]
  rw [e2, hq0, Q.add_zero] at h
  have e4 : (2 : Rat) * (q x + q x) = 4 * q x := by
    have h4 : (4 : Rat) = 2 * 2 := rfl
    rw [h4]; rat_ring
  rw [← e4]; exact h

def polarD (q : GI → Rat) (x y : GI) : Rat := q (gadd x y) - q (gsub x y)

theorem polarD_symm {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x y : GI) :
    polarD q x y = polarD q y x := by
  dsimp [polarD]
  have e1 : gadd x y = gadd y x := by cases x; cases y; simp [gadd]; constructor <;> omega
  have e2 : gsub x y = gneg (gsub y x) := by cases x; cases y; simp [gsub, gneg]; constructor <;> omega
  rw [e1, e2, parallelogram_even hq0 hp]

theorem polarD_neg_left {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x y : GI) :
    polarD q (gneg x) y = -polarD q x y := by
  dsimp [polarD]
  have e1 : gadd (gneg x) y = gneg (gsub x y) := by cases x; cases y; simp [gadd, gsub, gneg]; constructor <;> omega
  have e2 : gsub (gneg x) y = gneg (gadd x y) := by cases x; cases y; simp [gadd, gsub, gneg]; constructor <;> omega
  rw [e1, e2, parallelogram_even hq0 hp, parallelogram_even hq0 hp]
  rat_ring

theorem polarD_add_left {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x t y : GI) :
    polarD q (gadd x t) y = polarD q x y + polarD q t y := by
  have mid : ∀ u v : GI, polarD q (gadd u v) y + polarD q (gsub u v) y = 2 * polarD q u y := by
    intro u v
    have h1 := hp (gadd u y) v
    have h2 := hp (gsub u y) v
    have a1 : gadd (gadd u y) v = gadd (gadd u v) y := by cases u; cases v; cases y; simp [gadd]; constructor <;> omega
    have a2 : gsub (gadd u y) v = gadd (gsub u v) y := by cases u; cases v; cases y; simp [gadd, gsub]; constructor <;> omega
    have b1 : gadd (gsub u y) v = gsub (gadd u v) y := by cases u; cases v; cases y; simp [gadd, gsub]; constructor <;> omega
    have b2 : gsub (gsub u y) v = gsub (gsub u v) y := by cases u; cases v; cases y; simp [gsub]; constructor <;> omega
    rw [a1, a2] at h1
    rw [b1, b2] at h2
    dsimp [polarD]
    apply Q.eq_of_sub_eq_zero
    calc (q (gadd (gadd u v) y) - q (gsub (gadd u v) y) +
          (q (gadd (gsub u v) y) - q (gsub (gsub u v) y))) -
          2 * (q (gadd u y) - q (gsub u y))
      _ = (q (gadd (gadd u v) y) + q (gadd (gsub u v) y)) -
          (q (gsub (gadd u v) y) + q (gsub (gsub u v) y)) -
          2 * (q (gadd u y) - q (gsub u y)) := by rat_ring
      _ = 2 * (q (gadd u y) + q v) - 2 * (q (gsub u y) + q v) -
          2 * (q (gadd u y) - q (gsub u y)) := by rw [h1, h2]
      _ = 0 := by rat_ring
  have m1 := mid x t
  have m2 := mid t x
  have eg : gadd t x = gadd x t := by cases x; cases t; simp [gadd]; constructor <;> omega
  have es : gsub t x = gneg (gsub x t) := by cases x; cases t; simp [gsub, gneg]; constructor <;> omega
  rw [eg, es, polarD_neg_left hq0 hp] at m2
  apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
  calc 2 * polarD q (gadd x t) y
    _ = (polarD q (gadd x t) y + polarD q (gsub x t) y) +
        (polarD q (gadd x t) y + -polarD q (gsub x t) y) := by rat_ring
    _ = 2 * polarD q x y + 2 * polarD q t y := by rw [m1, m2]
    _ = 2 * (polarD q x y + polarD q t y) := by rat_ring

theorem polarD_scale_nat {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) :
    (n : Nat) → (x y : GI) → polarD q (gscale (Int.ofNat n) x) y = Q.ofInt (Int.ofNat n) * polarD q x y
  | 0, x, y => by
    have e0 : gscale 0 x = gzero := by cases x; simp [gscale, gzero]
    change polarD q (gscale 0 x) y = Q.ofInt 0 * polarD q x y
    rw [e0]
    dsimp [polarD]
    have a1 : gadd gzero y = y := by cases y; simp [gadd, gzero]
    have a2 : gsub gzero y = gneg y := by cases y; simp [gsub, gneg, gzero]
    rw [a1, a2, parallelogram_even hq0 hp, Q.sub_self]
    have z0 : Q.ofInt 0 = 0 := rfl
    rw [z0, Q.zero_mul]
  | n + 1, x, y => by
    have en : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    have es : gscale (Int.ofNat (n + 1)) x = gadd (gscale (Int.ofNat n) x) x := by
      rw [en]; cases x; simp only [gscale, gadd, Prod.mk.injEq]; constructor <;> int_ring
    rw [es, polarD_add_left hq0 hp, polarD_scale_nat hq0 hp n x y, en, rat_ofInt_add]
    have e1 : Q.ofInt 1 = 1 := rfl
    rw [e1]; rat_ring

theorem polarD_scale_int {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (m : Int) (x y : GI) :
    polarD q (gscale m x) y = Q.ofInt m * polarD q x y := by
  if hm : 0 ≤ m then
    have hn : m = Int.ofNat m.toNat := (Int.toNat_of_nonneg hm).symm
    rw [hn]; exact polarD_scale_nat hq0 hp m.toNat x y
  else
    have hpos : 0 ≤ -m := by omega
    have hn : -m = Int.ofNat (-m).toNat := (Int.toNat_of_nonneg hpos).symm
    have eg : gscale m x = gneg (gscale (-m) x) := by
      cases x; simp only [gscale, gneg, Prod.mk.injEq]; constructor <;> int_ring
    rw [eg, polarD_neg_left hq0 hp, hn, polarD_scale_nat hq0 hp (-m).toNat x y, ← hn, rat_ofInt_neg]
    rat_ring

theorem parallelogram_iff_quadratic (q : GI → Rat) :
    (q gzero = 0 ∧ ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) ↔
    ∃ A B C : Rat, ∀ z, q z = evalQ A B C z := by
  constructor
  · rintro ⟨hq0, hp⟩
    let A := q gone
    let C := q gi
    let B := (q (gadd gone gi) - A - C) / 2
    refine ⟨A, B, C, fun z => ?_⟩
    have hdiag : ∀ w, polarD q w w = 4 * q w := by
      intro w
      dsimp [polarD]
      have ew : gsub w w = gzero := by cases w; simp [gsub, gzero]
      rw [ew, hq0, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
      exact parallelogram_double hq0 hp w
    have hD11 : polarD q gone gone = 4 * A := hdiag gone
    have hD22 : polarD q gi gi = 4 * C := hdiag gi
    have hD12 : polarD q gone gi = 4 * B := by
      have hp12 := hp gone gi
      dsimp [polarD, B, A, C]
      have h2ne : (2 : Rat) ≠ 0 := by decide
      have h4 : (4 : Rat) * ((q (gadd gone gi) - q gone - q gi) / 2) =
          2 * (q (gadd gone gi) - q gone - q gi) := by
        have e4 : (4 : Rat) = 2 * 2 := rfl
        rw [e4, Q.mul_assoc, Q.mul_div_cancel h2ne]
      rw [h4]
      apply Q.eq_of_sub_eq_zero
      calc (q (gadd gone gi) - q (gsub gone gi)) - 2 * (q (gadd gone gi) - q gone - q gi)
        _ = 2 * (q gone + q gi) - (q (gadd gone gi) + q (gsub gone gi)) := by rat_ring
        _ = 2 * (q gone + q gi) - 2 * (q gone + q gi) := by rw [hp12]
        _ = 0 := Q.sub_self _
    have hz : polarD q z z = 4 * evalQ A B C z := by
      conv => lhs; arg 2; rw [gi_basis_decomp z]
      rw [polarD_add_left hq0 hp, polarD_scale_int hq0 hp, polarD_scale_int hq0 hp]
      rw [polarD_symm hq0 hp gone z, polarD_symm hq0 hp gi z]
      conv => lhs; arg 1; arg 2; arg 2; rw [gi_basis_decomp z]
      conv => lhs; arg 2; arg 2; arg 2; rw [gi_basis_decomp z]
      rw [polarD_add_left hq0 hp, polarD_add_left hq0 hp]
      rw [polarD_scale_int hq0 hp, polarD_scale_int hq0 hp,
          polarD_scale_int hq0 hp, polarD_scale_int hq0 hp]
      rw [polarD_symm hq0 hp gone gone, polarD_symm hq0 hp gi gone,
          polarD_symm hq0 hp gi gi, hD11, hD12, hD22]
      dsimp [evalQ]
      have e4 : (4 : Rat) = 2 + 2 := rfl
      rw [e4]; q_expand; ac_rfl
    rw [hdiag z] at hz
    exact rat_cancel_pos_left (by decide : (0 : Rat) < 4) hz
  · rintro ⟨A, B, C, hq⟩
    have hfn : q = evalQ A B C := funext hq
    rw [hfn]
    exact ⟨evalQ_zero A B C, evalQ_parallelogram A B C⟩

/-- PSD equivalence over `Rat`, checked on integer lattice points with zero reals or limits. -/
theorem nonneg_quadratic_iff_psd (A B C : Rat) :
    (∀ z : GI, 0 ≤ evalQ A B C z) ↔ IsPSD A B C := by
  constructor
  · intro hnn
    have hA : 0 ≤ A := by
      have h := hnn gone
      have e : evalQ A B C gone = A := by
        dsimp [evalQ, gone]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rwa [e] at h
    have hC : 0 ≤ C := by
      have h := hnn gi
      have e : evalQ A B C gi = C := by
        dsimp [evalQ, gi]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rwa [e] at h
    refine ⟨hA, hC, ?_⟩
    by_cases hA0 : A = 0
    · by_cases hC0 : C = 0
      · have h1 := hnn (1, 1)
        have h2 := hnn (1, -1)
        have e1 : evalQ A B C (1, 1) = 2 * B := by
          rw [hA0, hC0]; dsimp [evalQ]
          have o1 : Q.ofInt 1 = 1 := rfl
          rw [o1]; rat_ring
        have e2 : evalQ A B C (1, -1) = -(2 * B) := by
          rw [hA0, hC0]; dsimp [evalQ]
          have o1 : Q.ofInt 1 = 1 := rfl
          have om1 : Q.ofInt (-1) = -1 := rat_ofInt_neg 1
          rw [o1, om1]; rat_ring
        rw [e1] at h1
        rw [e2] at h2
        have h2B0 : 2 * B = 0 := by
          apply rat_eq_zero_of_antisymm h1
          rw [Q.le_iff_sub_nonneg, Q.sub_eq_add_neg, Q.zero_add]; exact h2
        have hB0 : B = 0 := rat_cancel_pos_left (by decide : (0 : Rat) < 2) (by rw [h2B0, Q.mul_zero])
        rw [hA0, hC0, hB0]
        have z0 : (0 : Rat) * 0 - 0 * 0 = 0 := by rat_ring
        rw [z0]; exact rat_ofInt_nonneg (Int.le_refl 0)
      · have hCpos : 0 < C := Q.pos_of_nonneg_of_ne_zero hC hC0
        induction B using Quotient.ind with
        | _ rb =>
          induction C using Quotient.ind with
          | _ rc =>
            let d : Int := rb.den * rc.den
            have hd_pos : 0 < d := Int.mul_pos rb.den_pos rc.den_pos
            let mB : Int := rb.num * rc.den
            let mC : Int := rc.num * rb.den
            have hmB : Q.ofInt d * Q.mk rb = Q.ofInt mB := by
              apply Quotient.sound
              change (d * rb.num) * 1 = mB * (1 * rb.den)
              dsimp [mB, d]; int_ring
            have hmC : Q.ofInt d * Q.mk rc = Q.ofInt mC := by
              apply Quotient.sound
              change (d * rc.num) * 1 = mC * (1 * rc.den)
              dsimp [mB, mC, d]; int_ring
            let x0 : Int := -(mC + 1)
            let y0 : Int := 2 * mB
            have hpt2 := hnn (x0, y0)
            have heval : Q.ofInt d * evalQ 0 (Q.mk rb) (Q.mk rc) (x0, y0) =
                Q.ofInt (-4 * (mB * mB)) := by
              dsimp [evalQ]
              have lhs_eq : Q.ofInt d * (0 * Q.ofInt x0 * Q.ofInt x0 +
                  2 * Q.mk rb * Q.ofInt x0 * Q.ofInt y0 +
                  Q.mk rc * Q.ofInt y0 * Q.ofInt y0) =
                  Q.ofInt 2 * (Q.ofInt d * Q.mk rb) * Q.ofInt x0 * Q.ofInt y0 +
                  (Q.ofInt d * Q.mk rc) * Q.ofInt y0 * Q.ofInt y0 := by
                change Q.ofInt d * (0 * Q.ofInt x0 * Q.ofInt x0 +
                  Q.ofInt 2 * Q.mk rb * Q.ofInt x0 * Q.ofInt y0 +
                  Q.mk rc * Q.ofInt y0 * Q.ofInt y0) = _
                q_expand; ac_rfl
              rw [lhs_eq, hmB, hmC, ← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_mul,
                ← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_add]
              apply congrArg Q.ofInt
              dsimp [x0, y0]
              have h4 : (-4 : Int) * (mB * mB) = -((mB * mB + mB * mB) + (mB * mB + mB * mB)) := by omega
              have h2y : 2 * mB = mB + mB := Int.two_mul _
              have h2t : (2 : Int) * mB * -(mC + 1) = -((mB + mB) * (mC + 1)) := by
                rw [h2y, Int.mul_neg]
              rw [h4, h2t, h2y]
              int_ring
            rw [hA0] at hpt2 ⊢
            have hge0 : (0 : Rat) ≤ Q.ofInt (-4 * (mB * mB)) := by
              rw [← heval]
              exact Q.mul_nonneg (rat_ofInt_nonneg (Int.le_of_lt hd_pos)) hpt2
            change 0 * 1 ≤ (-4 * (mB * mB)) * 1 at hge0
            have hmB_sq := int_sq_nonneg mB
            have hmB0 : mB = 0 := by
              if hz : mB = 0 then exact hz
              else have := int_sq_pos hz; omega
            have hrb0 : rb.num = 0 := by
              have hrc_pos := rc.den_pos
              dsimp [mB] at hmB0
              exact (int_mul_eq_zero hmB0).resolve_right (by omega)
            have hB0 : Q.mk rb = 0 := (Q.mk_eq_zero_iff rb).mpr hrb0
            change 0 ≤ 0 * Q.mk rc - Q.mk rb * Q.mk rb
            rw [hB0]
            have z0 : (0 : Rat) * Q.mk rc - 0 * 0 = 0 := by rat_ring
            rw [z0]; exact rat_ofInt_nonneg (Int.le_refl 0)
    · have hApos : 0 < A := Q.pos_of_nonneg_of_ne_zero hA hA0
      induction A using Quotient.ind with
      | _ ra =>
        induction B using Quotient.ind with
        | _ rb =>
          induction C using Quotient.ind with
          | _ rc =>
            let d : Int := ra.den * rb.den * rc.den
            have hd_pos : 0 < d := Int.mul_pos (Int.mul_pos ra.den_pos rb.den_pos) rc.den_pos
            let mA : Int := ra.num * rb.den * rc.den
            let mB : Int := rb.num * ra.den * rc.den
            have hmA : Q.ofInt mA = Q.ofInt d * Q.mk ra := by
              apply Quotient.sound
              change mA * (1 * ra.den) = (d * ra.num) * 1
              dsimp [mA, d]; int_ring
            have hmB : Q.ofInt mB = Q.ofInt d * Q.mk rb := by
              apply Quotient.sound
              change mB * (1 * rb.den) = (d * rb.num) * 1
              dsimp [mB, d]; int_ring
            have hpt := hnn (-mB, mA)
            have heval : evalQ (Q.mk ra) (Q.mk rb) (Q.mk rc) (-mB, mA) =
                (Q.ofInt d * Q.ofInt d * Q.mk ra) * (Q.mk ra * Q.mk rc - Q.mk rb * Q.mk rb) := by
              dsimp [evalQ]
              rw [rat_ofInt_neg, hmA, hmB]
              generalize Q.ofInt d = qd
              generalize Q.mk ra = qa
              generalize Q.mk rb = qb
              generalize Q.mk rc = qc
              have t1 : qa * -(qd * qb) * -(qd * qb) = (qd * qd * qa) * (qb * qb) := by q_expand; ac_rfl
              have t2 : 2 * qb * -(qd * qb) * (qd * qa) =
                  -((qd * qd * qa) * (qb * qb) + (qd * qd * qa) * (qb * qb)) := by q_expand; ac_rfl
              have t3 : qc * (qd * qa) * (qd * qa) = (qd * qd * qa) * (qa * qc) := by ac_rfl
              rw [t1, t2, t3]
              generalize qd * qd * qa = F
              generalize qb * qb = B2
              generalize qa * qc = AC
              rat_ring
            rw [heval] at hpt
            have hfac : 0 < Q.ofInt d * Q.ofInt d * Q.mk ra :=
              Q.mul_pos (Q.mul_pos (rat_ofInt_pos hd_pos) (rat_ofInt_pos hd_pos)) hApos
            exact rat_nonneg_of_pos_mul hfac hpt
  · rintro ⟨hA, hC, hdet⟩ z
    by_cases hA0 : A = 0
    · have hBsq_le : B * B ≤ 0 := by
        rw [hA0, Q.zero_mul] at hdet
        rw [Q.le_iff_sub_nonneg]
        exact hdet
      have hB0_sq : B * B = 0 := rat_eq_zero_of_antisymm (rat_square_nonnegative B) hBsq_le
      have hB0 : B = 0 := by
        rcases Q.mul_eq_zero.mp hB0_sq with h | h <;> exact h
      rw [hA0, hB0]
      have e : evalQ 0 0 C z = C * (Q.ofInt z.2 * Q.ofInt z.2) := by dsimp [evalQ]; rat_ring
      rw [e]
      exact Q.mul_nonneg hC (rat_square_nonnegative _)
    · have hApos : 0 < A := Q.pos_of_nonneg_of_ne_zero hA hA0
      apply rat_nonneg_of_pos_mul hApos
      have hsos : A * evalQ A B C z =
          (A * Q.ofInt z.1 + B * Q.ofInt z.2) * (A * Q.ofInt z.1 + B * Q.ofInt z.2) +
          (A * C - B * B) * (Q.ofInt z.2 * Q.ofInt z.2) := by
        dsimp [evalQ]; rat_ring
      rw [hsos]
      exact Q.add_nonneg (rat_square_nonnegative _) (Q.mul_nonneg hdet (rat_square_nonnegative _))

theorem sylvester_keeps_common_parallelogram :
    (k : Nat) → (q : GI → Rat) →
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) →
    (x : SIdx k → GI) →
    sSum k (fun i => q (sylvester k x i)) = pow2 k * sSum k (fun j => q (x j))
  | 0, q, _, x => by simp only [sSum, sylvester, pow2]; rat_ring
  | k + 1, q, hp, x => by
    simp only [sSum, sylvester, pow2]
    let u := sylvester k (fun j => x (false, j))
    let v := sylvester k (fun j => x (true, j))
    have hsum : sSum k (fun i => q (gadd (u i) (v i))) + sSum k (fun i => q (gsub (u i) (v i))) =
        2 * (sSum k (fun i => q (u i)) + sSum k (fun i => q (v i))) := by
      rw [← sSum_add]
      have hpt : (fun i => q (gadd (u i) (v i)) + q (gsub (u i) (v i))) =
          (fun i => 2 * (q (u i) + q (v i))) := funext (fun i => hp (u i) (v i))
      rw [hpt, sSum_smul k 2, sSum_add]
    calc sSum k (fun i => q (gadd (u i) (v i))) + sSum k (fun i => q (gsub (u i) (v i)))
      _ = 2 * (sSum k (fun i => q (u i)) + sSum k (fun i => q (v i))) := hsum
      _ = 2 * (pow2 k * sSum k (fun j => q (x (false, j))) +
               pow2 k * sSum k (fun j => q (x (true, j)))) := by
          rw [sylvester_keeps_common_parallelogram k q hp (fun j => x (false, j)),
              sylvester_keeps_common_parallelogram k q hp (fun j => x (true, j))]
      _ = (2 * pow2 k) * (sSum k (fun j => q (x (false, j))) +
                          sSum k (fun j => q (x (true, j)))) := by rat_ring

/-- Full Sylvester Hadamard classification (`k ≥ 1`, covering `N = 2, 4, 8, ...`):
separable weight-keeping holds iff `c = 2^k` and every sector map equals one nonzero rational PSD
binary quadratic form `A m^2 + 2 B m n + C n^2`. -/
theorem separable_sylvester_iff_psd {k : Nat} (hk : 1 ≤ k) (u : SIdx k → GI → Rat) (c : Rat) :
    SeparableKeep k u c ↔
    (c = pow2 k ∧ ∃ A B C : Rat, IsPSD A B C ∧ (A ≠ 0 ∨ C ≠ 0) ∧ ∀ j z, u j z = evalQ A B C z) := by
  constructor
  · intro h
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
    | succ m =>
      have hc := separable_multiplier_forced h
      obtain ⟨_, heq_all⟩ := separable_even_and_equal (by omega) h
      let q := u (zeroIdx (m + 1))
      have hpar : ∀ a b, q (gadd a b) + q (gsub a b) = 2 * (q a + q b) :=
        separable_parallelogram h
      obtain ⟨A, B, C, hq⟩ := (parallelogram_iff_quadratic q).mp ⟨h.anchored _, hpar⟩
      have hpsd : IsPSD A B C := (nonneg_quadratic_iff_psd A B C).mp (fun z => by
        rw [← hq z]; exact h.nonneg _ z)
      have hnz : A ≠ 0 ∨ C ≠ 0 := by
        by_cases hA : A = 0
        · by_cases hC : C = 0
          · exfalso
            have hdet := hpsd.2.2
            rw [hA, Q.zero_mul] at hdet
            have hB0_sq : B * B = 0 := rat_eq_zero_of_antisymm (rat_square_nonnegative B)
              ((Q.le_iff_sub_nonneg _ _).mpr hdet)
            have hB0 : B = 0 := by rcases Q.mul_eq_zero.mp hB0_sq with hb | hb <;> exact hb
            obtain ⟨j0, z0, hpos⟩ := h.nontrivial
            dsimp only [q] at hq
            rw [heq_all j0 z0, hq z0, hA, hB0, hC] at hpos
            have ez : evalQ 0 0 0 z0 = 0 := by dsimp [evalQ]; rat_ring
            rw [ez] at hpos
            exact Q.ne_of_gt hpos rfl
          · exact Or.inr hC
        · exact Or.inl hA
      exact ⟨hc, A, B, C, hpsd, hnz, fun j z => (heq_all j z).trans (hq z)⟩
  · rintro ⟨rfl, A, B, C, hpsd, hnz, hu⟩
    have hnn := (nonneg_quadratic_iff_psd A B C).mpr hpsd
    have hfn : u = (fun _ z => evalQ A B C z) := funext (fun j => funext (fun z => hu j z))
    rw [hfn]
    refine ⟨fun _ => evalQ_zero A B C, fun _ z => hnn z, ?_,
      sylvester_keeps_common_parallelogram k (evalQ A B C) (evalQ_parallelogram A B C)⟩
    rcases hnz with hA | hC
    · refine ⟨zeroIdx k, gone, ?_⟩
      have e : evalQ A B C gone = A := by
        dsimp [evalQ, gone]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rw [e]; exact Q.pos_of_nonneg_of_ne_zero hpsd.1 hA
    · refine ⟨zeroIdx k, gi, ?_⟩
      have e : evalQ A B C gi = C := by
        dsimp [evalQ, gi]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rw [e]; exact Q.pos_of_nonneg_of_ne_zero hpsd.2.1 hC

/-! ## 5. Quarter-turn invariance term, finite-test non-forcing, and cyclic `C_4` mixing -/

/-- Quarter-turn invariance `q(i z) = q(z)` holds on `evalQ A B C` iff `A = C` and `B = 0`. -/
theorem quarter_turn_iff_isotropic (A B C : Rat) :
    (∀ z : GI, evalQ A B C (gturn z) = evalQ A B C z) ↔ (A = C ∧ B = 0) := by
  constructor
  · intro h
    have h1 := h gone
    have e1 : evalQ A B C (gturn gone) = C := by
      dsimp [evalQ, gturn, gone]
      have o0 : Q.ofInt 0 = 0 := rfl
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [o0, o1]; rat_ring
    have e2 : evalQ A B C gone = A := by
      dsimp [evalQ, gone]
      have o0 : Q.ofInt 0 = 0 := rfl
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [o0, o1]; rat_ring
    rw [e1, e2] at h1
    have hAC : A = C := h1.symm
    have h2 := h (1, 1)
    have e3 : evalQ A B C (gturn (1, 1)) = A - 2 * B + C := by
      dsimp [evalQ, gturn]
      have om1 : Q.ofInt (-1) = -1 := rat_ofInt_neg 1
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [om1, o1]; rat_ring
    have e4 : evalQ A B C (1, 1) = A + 2 * B + C := by
      dsimp [evalQ]
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [o1]; rat_ring
    rw [e3, e4] at h2
    have h4B : (4 : Rat) * B = 4 * 0 := by
      rw [Q.mul_zero]
      apply Q.eq_of_sub_eq_zero
      have f4 : (4 : Rat) = 2 + 2 := rfl
      calc (4 : Rat) * B - 0
        _ = (A + 2 * B + C) - (A - 2 * B + C) := by rw [f4]; rat_ring
        _ = (A + 2 * B + C) - (A + 2 * B + C) := by rw [h2]
        _ = 0 := Q.sub_self _
    exact ⟨hAC, rat_cancel_pos_left (by decide : (0 : Rat) < 4) h4B⟩
  · rintro ⟨rfl, rfl⟩ z
    rcases z with ⟨m, n⟩
    dsimp [evalQ, gturn]
    rw [rat_ofInt_neg]
    rat_ring

/-- Rank-one `q(m, n) = m^2` and anisotropic `q(m, n) = 2 m^2 + 2 m n + n^2` both keep weight
under `H_{2^k}` for every `k ≥ 1`, while violating quarter-turn invariance. -/
theorem anisotropic_witnesses_keep_weight (k : Nat) (hk : 1 ≤ k) :
    SeparableKeep k (fun _ => evalQ 1 0 0) (pow2 k) ∧
    evalQ 1 0 0 (gturn gone) ≠ evalQ 1 0 0 gone ∧
    SeparableKeep k (fun _ => evalQ 2 1 1) (pow2 k) ∧
    evalQ 2 1 1 (gturn gone) ≠ evalQ 2 1 1 gone := by
  have p1 : IsPSD 1 0 0 := ⟨by decide, by decide, by decide⟩
  have p2 : IsPSD 2 1 1 := ⟨by decide, by decide, by decide⟩
  refine ⟨(separable_sylvester_iff_psd hk _ _).mpr ⟨rfl, 1, 0, 0, p1, Or.inl (by decide), fun _ _ => rfl⟩,
    by decide,
    (separable_sylvester_iff_psd hk _ _).mpr ⟨rfl, 2, 1, 1, p2, Or.inl (by decide), fun _ _ => rfl⟩,
    by decide⟩

/-- Norm-squared integer energy `m^2 + n^2` on `GI`. -/
def gEnergy (z : GI) : Nat := (z.1 * z.1 + z.2 * z.2).toNat

def pairMaxEnergy : List (GI × GI) → Nat
  | [] => 1
  | (a, b) :: rest =>
    let cur := 2 * (gEnergy a + gEnergy b) + 1
    let r := pairMaxEnergy rest
    if cur < r then r else cur

theorem gEnergy_pos_of_coord_ge {z : GI} {B : Nat} (h : B ≤ z.1.natAbs) : B * B ≤ gEnergy z := by
  dsimp [gEnergy]
  have h1 : (B : Int) ≤ z.1.natAbs := Int.ofNat_le.mpr h
  have hsq1 : (B : Int) * (B : Int) ≤ (z.1.natAbs : Int) * (z.1.natAbs : Int) :=
    Int.mul_le_mul h1 h1 (by omega) (by omega)
  have hnat : (z.1.natAbs : Int) * (z.1.natAbs : Int) = z.1 * z.1 := by
    rcases Int.natAbs_eq z.1 with hz | hz
    · rw [← hz]
    · calc (z.1.natAbs : Int) * (z.1.natAbs : Int)
        _ = (-(z.1.natAbs : Int)) * (-(z.1.natAbs : Int)) := by int_ring
        _ = z.1 * z.1 := by rw [← hz]
  rw [hnat] at hsq1
  have h2 := int_sq_nonneg z.2
  have hsum : 0 ≤ z.1 * z.1 + z.2 * z.2 := Int.add_nonneg (int_sq_nonneg z.1) h2
  have hle : (B * B : Int) ≤ z.1 * z.1 + z.2 * z.2 := by omega
  have hto : ((z.1 * z.1 + z.2 * z.2).toNat : Int) = z.1 * z.1 + z.2 * z.2 := Int.toNat_of_nonneg hsum
  omega

theorem pairMaxEnergy_ge (L : List (GI × GI)) (p : GI × GI) (hp : p ∈ L) :
    2 * (gEnergy p.1 + gEnergy p.2) ≤ pairMaxEnergy L := by
  induction L with
  | nil => cases hp
  | cons hd tl ih =>
    unfold pairMaxEnergy
    dsimp only
    rcases List.mem_cons.mp hp with rfl | htl
    · split <;> omega
    · have := ih htl
      split <;> omega

/-- No finite test list of `(a, b)` pairs forces `m^2 + n^2`: for any finite list `T`, an explicit
anchored nonnegative readout `q_T` satisfies `q_T(a + b) + q_T(a - b) = 2 (q_T(a) + q_T(b))` on all
`(a, b) ∈ T` and agrees with `m^2 + n^2` at `(1, 0)` and `(0, 1)`, yet disagrees outside `T`. -/
theorem no_finite_pair_list_forces_square (T : List (GI × GI)) :
    let M := pairMaxEnergy T
    let qSq : GI → Rat := evalQ 1 0 1
    let qPert : GI → Rat := fun z => if gEnergy z ≤ M then qSq z else 2 * qSq z
    qPert gzero = 0 ∧
    (∀ z, 0 ≤ qPert z) ∧
    qPert gone = qSq gone ∧
    qPert gi = qSq gi ∧
    (∀ p ∈ T, qPert (gadd p.1 p.2) + qPert (gsub p.1 p.2) = 2 * (qPert p.1 + qPert p.2)) ∧
    qPert ((M + 1 : Nat), 0) ≠ qSq ((M + 1 : Nat), 0) := by
  intro M qSq qPert
  have hM_ge1 : 1 ≤ M := by
    cases T with
    | nil => decide
    | cons hd tl =>
      dsimp [M]
      unfold pairMaxEnergy
      dsimp only
      split <;> omega
  have hSq_nn : ∀ z, 0 ≤ qSq z := (nonneg_quadratic_iff_psd 1 0 1).mpr ⟨by decide, by decide, by decide⟩
  have hEnergy_add_sub : ∀ a b : GI,
      gEnergy a ≤ 2 * (gEnergy a + gEnergy b) ∧
      gEnergy b ≤ 2 * (gEnergy a + gEnergy b) ∧
      gEnergy (gadd a b) ≤ 2 * (gEnergy a + gEnergy b) ∧
      gEnergy (gsub a b) ≤ 2 * (gEnergy a + gEnergy b) := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [gEnergy, gadd, gsub]
    have na : 0 ≤ a1 * a1 + a2 * a2 := Int.add_nonneg (int_sq_nonneg a1) (int_sq_nonneg a2)
    have nb : 0 ≤ b1 * b1 + b2 * b2 := Int.add_nonneg (int_sq_nonneg b1) (int_sq_nonneg b2)
    have np : 0 ≤ (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) :=
      Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
    have nm : 0 ≤ (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) :=
      Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
    have id1 : ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) +
        ((a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2)) =
        2 * ((a1 * a1 + a2 * a2) + (b1 * b1 + b2 * b2)) := by
      rw [Int.two_mul]; int_ring
    have ta := Int.toNat_of_nonneg na
    have tb := Int.toNat_of_nonneg nb
    have tp := Int.toNat_of_nonneg np
    have tm := Int.toNat_of_nonneg nm
    refine ⟨by omega, by omega, by omega, by omega⟩
  have h_in_T : ∀ p ∈ T, 2 * (gEnergy p.1 + gEnergy p.2) ≤ M :=
    fun p hp => pairMaxEnergy_ge T p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [qPert, qSq]
    have ez : gEnergy gzero = 0 := rfl
    rw [if_pos (by omega)]; exact evalQ_zero 1 0 1
  · intro z; dsimp [qPert]
    split
    · exact hSq_nn z
    · exact Q.mul_nonneg (by decide : (0 : Rat) ≤ 2) (hSq_nn z)
  · dsimp [qPert]
    have e1 : gEnergy gone = 1 := rfl
    rw [if_pos (by omega)]
  · dsimp [qPert]
    have e1 : gEnergy gi = 1 := rfl
    rw [if_pos (by omega)]
  · intro p hp
    have hbnd := h_in_T p hp
    obtain ⟨ha, hb, hp_ab, hm_ab⟩ := hEnergy_add_sub p.1 p.2
    dsimp [qPert]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    exact evalQ_parallelogram 1 0 1 p.1 p.2
  · let zBig : GI := (Int.ofNat (M + 1), 0)
    change qPert zBig ≠ qSq zBig
    have hgt : ¬ gEnergy zBig ≤ M := by
      have habs : M + 1 ≤ zBig.1.natAbs := by
        dsimp [zBig]
        omega
      have hge := gEnergy_pos_of_coord_ge (z := zBig) (B := M + 1) habs
      have h1 : M + 1 ≤ (M + 1) * (M + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    dsimp only [qPert]
    rw [if_neg hgt]
    intro heq
    have hpos : 0 < qSq zBig := by
      dsimp [qSq, evalQ, zBig]
      have o0 : Q.ofInt 0 = 0 := rfl
      have ec : (M : Int) + 1 = Int.ofNat (M + 1) := rfl
      rw [o0, ec]
      have es : 1 * Q.ofInt (Int.ofNat (M + 1)) * Q.ofInt (Int.ofNat (M + 1)) +
          2 * 0 * Q.ofInt (Int.ofNat (M + 1)) * 0 + 1 * 0 * 0 =
          Q.ofInt (Int.ofNat (M + 1) * Int.ofNat (M + 1)) := by
        rw [rat_ofInt_mul]; rat_ring
      rw [es]
      exact rat_ofInt_pos (by
        have hm : 0 < Int.ofNat (M + 1) := by omega
        exact Int.mul_pos hm hm)
    have h12 : (2 : Rat) = 1 := rat_cancel_pos_left hpos (by
      calc qSq zBig * 2 = 2 * qSq zBig := Q.mul_comm _ _
        _ = qSq zBig := heq
        _ = qSq zBig * 1 := (Q.mul_one _).symm)
    exact (by decide : (2 : Rat) ≠ 1) h12

private theorem add_congr {a b c d : Rat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

private theorem sub_congr {a b c d : Rat} (h1 : a = b) (h2 : c = d) : a - c = b - d := by
  rw [h1, h2]

private theorem four_sub_two (x : Rat) : 4 * x - 2 * x = 2 * x := by
  have f4 : (4 : Rat) = 2 + 2 := rfl
  rw [f4]; rat_ring

/-- Four-sector cyclic Fourier transform `C_4` on `GI^4`:
`F_k = ∑_{j=0}^3 i^{j k} x_j`. -/
def c4Mix (x0 x1 x2 x3 : GI) : GI × GI × GI × GI :=
  (gadd (gadd x0 x1) (gadd x2 x3),
   gadd (gadd x0 (gturn x1)) (gadd (gneg x2) (gneg (gturn x3))),
   gadd (gsub x0 x1) (gsub x2 x3),
   gadd (gsub x0 (gturn x1)) (gsub (gneg x2) (gneg (gturn x3))))

structure SeparableC4Keep (u0 u1 u2 u3 : GI → Rat) (c : Rat) : Prop where
  anchored : u0 gzero = 0 ∧ u1 gzero = 0 ∧ u2 gzero = 0 ∧ u3 gzero = 0
  nonneg : ∀ z, 0 ≤ u0 z ∧ 0 ≤ u1 z ∧ 0 ≤ u2 z ∧ 0 ≤ u3 z
  nontrivial : ∃ z0, 0 < u0 z0 + u1 z0 + u2 z0 + u3 z0
  keeps : ∀ x0 x1 x2 x3 : GI,
    let y := c4Mix x0 x1 x2 x3
    u0 y.1 + u1 y.2.1 + u2 y.2.2.1 + u3 y.2.2.2 = c * (u0 x0 + u1 x1 + u2 x2 + u3 x3)

/-- Under `C_4` cyclic mixing, arbitrary separable weight-keeping forces `c = 4`, equal sector maps,
and isotropic `A (m^2 + n^2)` WITHOUT an added quarter-turn invariance term. -/
theorem cyclic_c4_forces_isotropic (u0 u1 u2 u3 : GI → Rat) (c : Rat) :
    SeparableC4Keep u0 u1 u2 u3 c ↔
    (c = 4 ∧ ∃ A : Rat, 0 < A ∧
      ∀ z, u0 z = evalQ A 0 A z ∧ u1 z = evalQ A 0 A z ∧ u2 z = evalQ A 0 A z ∧ u3 z = evalQ A 0 A z) := by
  constructor
  · intro h
    obtain ⟨hz0, hz1, hz2, hz3⟩ := h.anchored
    let v0 := fun z => u0 z + u0 (gneg z)
    let v1 := fun z => u1 z + u1 (gneg z)
    let v2 := fun z => u2 z + u2 (gneg z)
    let v3 := fun z => u3 z + u3 (gneg z)
    let E := fun z => v0 z + v2 z
    let O := fun z => v1 z + v3 z
    have hsp0 : ∀ z, E z + O z = c * v0 z := by
      intro z
      have p1 := h.keeps z gzero gzero gzero
      have p2 := h.keeps (gneg z) gzero gzero gzero
      have m1 : c4Mix z gzero gzero gzero = (z, z, z, z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix (gneg z) gzero gzero gzero = (gneg z, gneg z, gneg z, gneg z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz1, hz2, hz3] at p1
      rw [m2, hz1, hz2, hz3] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 z + u2 z + u3 z) + (u0 (gneg z) + u1 (gneg z) + u2 (gneg z) + u3 (gneg z)) =
          E z + O z := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (u0 z + 0 + 0 + 0) + c * (u0 (gneg z) + 0 + 0 + 0) = c * v0 z := by
        dsimp [v0]; q_expand
      rwa [hl, hr] at hsum
    have hsp2 : ∀ z, E z + O z = c * v2 z := by
      intro z
      have p1 := h.keeps gzero gzero z gzero
      have p2 := h.keeps gzero gzero (gneg z) gzero
      have m1 : c4Mix gzero gzero z gzero = (z, gneg z, z, gneg z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix gzero gzero (gneg z) gzero = (gneg z, z, gneg z, z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz0, hz1, hz3] at p1
      rw [m2, hz0, hz1, hz3] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 (gneg z) + u2 z + u3 (gneg z)) + (u0 (gneg z) + u1 z + u2 (gneg z) + u3 z) =
          E z + O z := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (0 + 0 + u2 z + 0) + c * (0 + 0 + u2 (gneg z) + 0) = c * v2 z := by
        dsimp [v2]; q_expand
      rwa [hl, hr] at hsum
    have hsp1 : ∀ z, E z + O (gturn z) = c * v1 z := by
      intro z
      have p1 := h.keeps gzero z gzero gzero
      have p2 := h.keeps gzero (gneg z) gzero gzero
      have m1 : c4Mix gzero z gzero gzero = (z, gturn z, gneg z, gneg (gturn z)) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix gzero (gneg z) gzero gzero = (gneg z, gneg (gturn z), z, gturn z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz0, hz2, hz3] at p1
      rw [m2, hz0, hz2, hz3] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 (gturn z) + u2 (gneg z) + u3 (gneg (gturn z))) +
          (u0 (gneg z) + u1 (gneg (gturn z)) + u2 z + u3 (gturn z)) =
          E z + O (gturn z) := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (0 + u1 z + 0 + 0) + c * (0 + u1 (gneg z) + 0 + 0) = c * v1 z := by
        dsimp [v1]; q_expand
      rwa [hl, hr] at hsum
    have hsp3 : ∀ z, E z + O (gturn z) = c * v3 z := by
      intro z
      have p1 := h.keeps gzero gzero gzero z
      have p2 := h.keeps gzero gzero gzero (gneg z)
      have m1 : c4Mix gzero gzero gzero z = (z, gneg (gturn z), gneg z, gturn z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix gzero gzero gzero (gneg z) = (gneg z, gturn z, z, gneg (gturn z)) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz0, hz1, hz2] at p1
      rw [m2, hz0, hz1, hz2] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 (gneg (gturn z)) + u2 (gneg z) + u3 (gturn z)) +
          (u0 (gneg z) + u1 (gturn z) + u2 z + u3 (gneg (gturn z))) =
          E z + O (gturn z) := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (0 + 0 + 0 + u3 z) + c * (0 + 0 + 0 + u3 (gneg z)) = c * v3 z := by
        dsimp [v3]; q_expand
      rwa [hl, hr] at hsum
    have hO_neg : ∀ z, O (gneg z) = O z := by
      intro z; dsimp [O, v1, v3]; rw [gneg_gneg]; ac_rfl
    have hc4 : c = 4 := by
      obtain ⟨z0, hpos0⟩ := h.nontrivial
      let T := E z0 + E (gturn z0) + O z0 + O (gturn z0)
      have he1 : 2 * (E z0 + O z0) = c * E z0 := by
        have a := hsp0 z0; have b := hsp2 z0
        calc 2 * (E z0 + O z0)
          _ = (E z0 + O z0) + (E z0 + O z0) := Q.two_mul _
          _ = c * v0 z0 + c * v2 z0 := add_congr a b
          _ = c * E z0 := by dsimp [E]; rw [← Q.mul_add]
      have he2 : 2 * (E (gturn z0) + O (gturn z0)) = c * E (gturn z0) := by
        have a := hsp0 (gturn z0); have b := hsp2 (gturn z0)
        calc 2 * (E (gturn z0) + O (gturn z0))
          _ = (E (gturn z0) + O (gturn z0)) + (E (gturn z0) + O (gturn z0)) := Q.two_mul _
          _ = c * v0 (gturn z0) + c * v2 (gturn z0) := add_congr a b
          _ = c * E (gturn z0) := by dsimp [E]; rw [← Q.mul_add]
      have ho1 : 2 * (E z0 + O (gturn z0)) = c * O z0 := by
        have a := hsp1 z0; have b := hsp3 z0
        calc 2 * (E z0 + O (gturn z0))
          _ = (E z0 + O (gturn z0)) + (E z0 + O (gturn z0)) := Q.two_mul _
          _ = c * v1 z0 + c * v3 z0 := add_congr a b
          _ = c * O z0 := by dsimp [O]; rw [← Q.mul_add]
      have ho2 : 2 * (E (gturn z0) + O z0) = c * O (gturn z0) := by
        have a := hsp1 (gturn z0); have b := hsp3 (gturn z0)
        rw [gturn_gturn, hO_neg] at a b
        calc 2 * (E (gturn z0) + O z0)
          _ = (E (gturn z0) + O z0) + (E (gturn z0) + O z0) := Q.two_mul _
          _ = c * v1 (gturn z0) + c * v3 (gturn z0) := add_congr a b
          _ = c * O (gturn z0) := by dsimp [O]; rw [← Q.mul_add]
      have hT_eq : T * 4 = T * c := by
        have f4 : (4 : Rat) = 2 + 2 := rfl
        calc T * 4
          _ = 2 * (E z0 + O z0) + 2 * (E (gturn z0) + O (gturn z0)) +
              2 * (E z0 + O (gturn z0)) + 2 * (E (gturn z0) + O z0) := by
              dsimp [T]; rw [f4]; q_expand; ac_rfl
          _ = c * E z0 + c * E (gturn z0) + c * O z0 + c * O (gturn z0) := by
              rw [he1, he2, ho1, ho2]
          _ = T * c := by dsimp [T]; q_expand; ac_rfl
      have hT_pos : 0 < T := by
        have nn0 := h.nonneg (gneg z0)
        have nt := h.nonneg (gturn z0)
        have nnt := h.nonneg (gneg (gturn z0))
        let rem := ((u0 (gneg z0) + u1 (gneg z0)) + (u2 (gneg z0) + u3 (gneg z0))) +
            (((u0 (gturn z0) + u0 (gneg (gturn z0))) + (u2 (gturn z0) + u2 (gneg (gturn z0)))) +
             ((u1 (gturn z0) + u1 (gneg (gturn z0))) + (u3 (gturn z0) + u3 (gneg (gturn z0)))))
        have hrem_nn : 0 ≤ rem :=
          Q.add_nonneg
            (Q.add_nonneg (Q.add_nonneg nn0.1 nn0.2.1) (Q.add_nonneg nn0.2.2.1 nn0.2.2.2))
            (Q.add_nonneg
              (Q.add_nonneg (Q.add_nonneg nt.1 nnt.1) (Q.add_nonneg nt.2.2.1 nnt.2.2.1))
              (Q.add_nonneg (Q.add_nonneg nt.2.1 nnt.2.1) (Q.add_nonneg nt.2.2.2 nnt.2.2.2)))
        have hTeq : T = (u0 z0 + u1 z0 + u2 z0 + u3 z0) + rem := by
          dsimp [T, E, O, v0, v1, v2, v3, rem]; ac_rfl
        rw [hTeq]
        exact rat_pos_add_nonneg hpos0 hrem_nn
      exact (rat_cancel_pos_left hT_pos hT_eq).symm
    -- Now prove odd parts vanish: d0 = d1 = d2 = d3 = 0
    let d0 := fun z => u0 z - u0 (gneg z)
    let d1 := fun z => u1 z - u1 (gneg z)
    let d2 := fun z => u2 z - u2 (gneg z)
    let d3 := fun z => u3 z - u3 (gneg z)
    have hd_zero : ∀ z, d0 z = 0 ∧ d1 z = 0 ∧ d2 z = 0 ∧ d3 z = 0 := by
      have eq0 : ∀ z, d0 z + d1 z + d2 z + d3 z = 4 * d0 z := by
        intro z
        have p1 := h.keeps z gzero gzero gzero
        have p2 := h.keeps (gneg z) gzero gzero gzero
        have m1 : c4Mix z gzero gzero gzero = (z, z, z, z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix (gneg z) gzero gzero gzero = (gneg z, gneg z, gneg z, gneg z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz1, hz2, hz3, hc4] at p1
        rw [m2, hz1, hz2, hz3, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 z + u2 z + u3 z) - (u0 (gneg z) + u1 (gneg z) + u2 (gneg z) + u3 (gneg z)) =
            d0 z + d1 z + d2 z + d3 z := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (u0 z + 0 + 0 + 0) - 4 * (u0 (gneg z) + 0 + 0 + 0) = 4 * d0 z := by
          dsimp [d0]; q_expand
        rwa [hl, hr] at hdiff
      have eq2 : ∀ z, d0 z - d1 z + d2 z - d3 z = 4 * d2 z := by
        intro z
        have p1 := h.keeps gzero gzero z gzero
        have p2 := h.keeps gzero gzero (gneg z) gzero
        have m1 : c4Mix gzero gzero z gzero = (z, gneg z, z, gneg z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix gzero gzero (gneg z) gzero = (gneg z, z, gneg z, z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz0, hz1, hz3, hc4] at p1
        rw [m2, hz0, hz1, hz3, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 (gneg z) + u2 z + u3 (gneg z)) - (u0 (gneg z) + u1 z + u2 (gneg z) + u3 z) =
            d0 z - d1 z + d2 z - d3 z := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (0 + 0 + u2 z + 0) - 4 * (0 + 0 + u2 (gneg z) + 0) = 4 * d2 z := by
          dsimp [d2]; q_expand
        rwa [hl, hr] at hdiff
      have eq1 : ∀ z, d0 z + d1 (gturn z) - d2 z - d3 (gturn z) = 4 * d1 z := by
        intro z
        have p1 := h.keeps gzero z gzero gzero
        have p2 := h.keeps gzero (gneg z) gzero gzero
        have m1 : c4Mix gzero z gzero gzero = (z, gturn z, gneg z, gneg (gturn z)) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix gzero (gneg z) gzero gzero = (gneg z, gneg (gturn z), z, gturn z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz0, hz2, hz3, hc4] at p1
        rw [m2, hz0, hz2, hz3, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 (gturn z) + u2 (gneg z) + u3 (gneg (gturn z))) -
            (u0 (gneg z) + u1 (gneg (gturn z)) + u2 z + u3 (gturn z)) =
            d0 z + d1 (gturn z) - d2 z - d3 (gturn z) := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (0 + u1 z + 0 + 0) - 4 * (0 + u1 (gneg z) + 0 + 0) = 4 * d1 z := by
          dsimp [d1]; q_expand
        rwa [hl, hr] at hdiff
      have eq3 : ∀ z, d0 z - d1 (gturn z) - d2 z + d3 (gturn z) = 4 * d3 z := by
        intro z
        have p1 := h.keeps gzero gzero gzero z
        have p2 := h.keeps gzero gzero gzero (gneg z)
        have m1 : c4Mix gzero gzero gzero z = (z, gneg (gturn z), gneg z, gturn z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix gzero gzero gzero (gneg z) = (gneg z, gturn z, z, gneg (gturn z)) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz0, hz1, hz2, hc4] at p1
        rw [m2, hz0, hz1, hz2, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 (gneg (gturn z)) + u2 (gneg z) + u3 (gturn z)) -
            (u0 (gneg z) + u1 (gturn z) + u2 z + u3 (gneg (gturn z))) =
            d0 z - d1 (gturn z) - d2 z + d3 (gturn z) := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (0 + 0 + 0 + u3 z) - 4 * (0 + 0 + 0 + u3 (gneg z)) = 4 * d3 z := by
          dsimp [d3]; q_expand
        rwa [hl, hr] at hdiff
      have hd02 : ∀ z, d0 z = 0 ∧ d2 z = 0 ∧ d3 z = -d1 z := by
        intro z
        have s02 : 2 * (d0 z + d2 z) = 0 := by
          have hadd := add_congr (eq0 z) (eq2 z)
          have hl : (d0 z + d1 z + d2 z + d3 z) + (d0 z - d1 z + d2 z - d3 z) = 2 * (d0 z + d2 z) := by
            generalize d0 z = a; generalize d1 z = b; generalize d2 z = cc; generalize d3 z = dd
            rat_ring
          have hr : 4 * d0 z + 4 * d2 z = 4 * (d0 z + d2 z) := (Q.mul_add 4 (d0 z) (d2 z)).symm
          rw [hl, hr] at hadd
          apply Q.eq_of_sub_eq_zero
          calc 2 * (d0 z + d2 z) - 0
            _ = 4 * (d0 z + d2 z) - 2 * (d0 z + d2 z) := by rw [four_sub_two, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
            _ = 2 * (d0 z + d2 z) - 2 * (d0 z + d2 z) := by rw [← hadd]
            _ = 0 := Q.sub_self _
        have sum02 : d0 z + d2 z = 0 :=
          rat_cancel_pos_left (by decide : (0 : Rat) < 2) (by rw [s02, Q.mul_zero])
        have hd2_neg : d2 z = -d0 z := by
          apply Q.eq_of_sub_eq_zero
          calc d2 z - -d0 z = d0 z + d2 z := by rat_ring
            _ = 0 := sum02
        have s13 : d1 z + d3 z = 4 * d0 z := by
          have e0 := eq0 z
          have hl : d0 z + d1 z + d2 z + d3 z = (d0 z + d2 z) + (d1 z + d3 z) := by ac_rfl
          rw [hl, sum02, Q.zero_add] at e0
          exact e0
        have s13_alt : 2 * (d0 z - d2 z) = 4 * (d1 z + d3 z) := by
          have hadd := add_congr (eq1 z) (eq3 z)
          have hl : (d0 z + d1 (gturn z) - d2 z - d3 (gturn z)) +
              (d0 z - d1 (gturn z) - d2 z + d3 (gturn z)) = 2 * (d0 z - d2 z) := by
            generalize d0 z = a; generalize d2 z = cc
            generalize d1 (gturn z) = bt; generalize d3 (gturn z) = dt
            rat_ring
          have hr : 4 * d1 z + 4 * d3 z = 4 * (d1 z + d3 z) := (Q.mul_add 4 (d1 z) (d3 z)).symm
          rwa [hl, hr] at hadd
        have h12 : 12 * d0 z = 0 := by
          rw [hd2_neg, s13] at s13_alt
          apply Q.eq_of_sub_eq_zero
          have f12 : (12 : Rat) = 4 * 4 - 2 * 2 := by decide
          calc 12 * d0 z - 0
            _ = 4 * (4 * d0 z) - 2 * (d0 z - -d0 z) := by
                rw [f12]; generalize d0 z = a; rat_ring
            _ = 4 * (4 * d0 z) - 4 * (4 * d0 z) := by rw [s13_alt]
            _ = 0 := Q.sub_self _
        have hd0_z : d0 z = 0 :=
          rat_cancel_pos_left (by decide : (0 : Rat) < 12) (by rw [h12, Q.mul_zero])
        have hd2_z : d2 z = 0 := by rw [hd2_neg, hd0_z]; rat_ring
        have hd3_neg : d3 z = -d1 z := by
          rw [hd0_z] at s13
          apply Q.eq_of_sub_eq_zero
          calc d3 z - -d1 z = (d1 z + d3 z) - 4 * 0 := by rat_ring
            _ = 0 := by rw [s13]; rat_ring
        exact ⟨hd0_z, hd2_z, hd3_neg⟩
      have hd1_step : ∀ z, d1 (gturn z) = 2 * d1 z := by
        intro z
        have h1 := eq1 z
        obtain ⟨hd0_z, hd2_z, _⟩ := hd02 z
        obtain ⟨_, _, hd3_tz⟩ := hd02 (gturn z)
        rw [hd0_z, hd2_z, hd3_tz] at h1
        apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
        have f4 : (4 : Rat) = 2 * 2 := rfl
        calc 2 * d1 (gturn z)
          _ = 0 + d1 (gturn z) - 0 - -d1 (gturn z) := by rat_ring
          _ = 4 * d1 z := h1
          _ = 2 * (2 * d1 z) := by rw [f4]; rat_ring
      intro z
      obtain ⟨hd0_z, hd2_z, hd3_neg⟩ := hd02 z
      have hd1_two := hd1_step (gturn z)
      rw [gturn_gturn, hd1_step z] at hd1_two
      have hd1_odd : d1 (gneg z) = -d1 z := by
        dsimp [d1]; rw [gneg_gneg]; rat_ring
      rw [hd1_odd] at hd1_two
      have h5 : 5 * d1 z = 0 := by
        apply Q.eq_of_sub_eq_zero
        have f5 : (5 : Rat) = 2 * 2 + 1 := rfl
        calc 5 * d1 z - 0
          _ = 2 * (2 * d1 z) - (-d1 z) := by rw [f5]; rat_ring
          _ = -d1 z - (-d1 z) := by rw [← hd1_two]
          _ = 0 := Q.sub_self _
      have hd1_z : d1 z = 0 :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 5) (by rw [h5, Q.mul_zero])
      have hd3_z : d3 z = 0 := by rw [hd3_neg, hd1_z]; rat_ring
      exact ⟨hd0_z, hd1_z, hd2_z, hd3_z⟩
    have heven : ∀ z, u0 (gneg z) = u0 z ∧ u1 (gneg z) = u1 z ∧ u2 (gneg z) = u2 z ∧ u3 (gneg z) = u3 z := by
      intro z
      obtain ⟨e0, e1, e2, e3⟩ := hd_zero z
      exact ⟨(Q.eq_of_sub_eq_zero e0).symm, (Q.eq_of_sub_eq_zero e1).symm,
             (Q.eq_of_sub_eq_zero e2).symm, (Q.eq_of_sub_eq_zero e3).symm⟩
    have hv_eq : ∀ z, v0 z = 2 * u0 z ∧ v1 z = 2 * u1 z ∧ v2 z = 2 * u2 z ∧ v3 z = 2 * u3 z := by
      intro z
      obtain ⟨e0, e1, e2, e3⟩ := heven z
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [v0]; rw [e0]; rat_ring
      · dsimp [v1]; rw [e1]; rat_ring
      · dsimp [v2]; rw [e2]; rat_ring
      · dsimp [v3]; rw [e3]; rat_ring
    have hu_all : ∀ z, u1 z = u0 z ∧ u2 z = u0 z ∧ u3 z = u0 z ∧ u0 (gturn z) = u0 z := by
      have hOE : ∀ z, O z = E z := by
        intro z
        have a := hsp0 z; have b := hsp2 z
        rw [hc4] at a b
        apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
        calc 2 * O z
          _ = ((E z + O z) + (E z + O z)) - 2 * E z := by
              generalize E z = ez; generalize O z = oz; rat_ring
          _ = (4 * v0 z + 4 * v2 z) - 2 * E z := sub_congr (add_congr a b) rfl
          _ = 4 * E z - 2 * E z := by dsimp [E]; rw [← Q.mul_add]
          _ = 2 * E z := four_sub_two (E z)
      have hEt : ∀ z, E (gturn z) = E z := by
        intro z
        have a := hsp1 z; have b := hsp3 z
        rw [hc4, hOE (gturn z)] at a b
        apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
        calc 2 * E (gturn z)
          _ = ((E z + E (gturn z)) + (E z + E (gturn z))) - 2 * E z := by
              generalize E z = ez; generalize E (gturn z) = et; rat_ring
          _ = (4 * v1 z + 4 * v3 z) - 2 * E z := sub_congr (add_congr a b) rfl
          _ = 4 * O z - 2 * E z := by dsimp [O]; rw [← Q.mul_add]
          _ = 4 * E z - 2 * E z := by rw [hOE z]
          _ = 2 * E z := four_sub_two (E z)
      intro z
      have a0 := hsp0 z; have a2 := hsp2 z; have a1 := hsp1 z; have a3 := hsp3 z
      rw [hc4, hOE z] at a0 a2
      rw [hc4, hOE (gturn z), hEt z] at a1 a3
      have hv20 : v2 z = v0 z :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 4) (a2.symm.trans a0)
      have hv10 : v1 z = v0 z :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 4) (a1.symm.trans a0)
      have hv30 : v3 z = v0 z :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 4) (a3.symm.trans a0)
      have hvt : v0 (gturn z) = v0 z := by
        have at0 := hsp0 (gturn z)
        rw [hc4, hOE (gturn z), hEt z] at at0
        exact rat_cancel_pos_left (by decide : (0 : Rat) < 4) (at0.symm.trans a0)
      obtain ⟨w0, w1, w2, w3⟩ := hv_eq z
      have wt0 := (hv_eq (gturn z)).1
      rw [w1, w0] at hv10
      rw [w2, w0] at hv20
      rw [w3, w0] at hv30
      rw [wt0, w0] at hvt
      exact ⟨rat_cancel_pos_left (by decide : (0 : Rat) < 2) hv10,
             rat_cancel_pos_left (by decide : (0 : Rat) < 2) hv20,
             rat_cancel_pos_left (by decide : (0 : Rat) < 2) hv30,
             rat_cancel_pos_left (by decide : (0 : Rat) < 2) hvt⟩
    have hpar : ∀ a b, u0 (gadd a b) + u0 (gsub a b) = 2 * (u0 a + u0 b) := by
      intro a b
      have hk_ab := h.keeps a gzero b gzero
      dsimp only at hk_ab
      have mab : c4Mix a gzero b gzero = (gadd a b, gsub a b, gadd a b, gsub a b) := by
        cases a; cases b; simp only [c4Mix, gadd, gsub, gturn, gneg, gzero, Prod.mk.injEq]
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      rw [mab] at hk_ab
      dsimp only at hk_ab
      rw [hc4, hz1, hz3,
          (hu_all (gsub a b)).1, (hu_all (gadd a b)).2.1, (hu_all (gsub a b)).2.2.1,
          (hu_all b).2.1] at hk_ab
      apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
      have f4 : (4 : Rat) = 2 * 2 := rfl
      calc 2 * (u0 (gadd a b) + u0 (gsub a b))
        _ = u0 (gadd a b) + u0 (gsub a b) + u0 (gadd a b) + u0 (gsub a b) := by rat_ring
        _ = 4 * (u0 a + 0 + u0 b + 0) := hk_ab
        _ = 2 * (2 * (u0 a + u0 b)) := by rw [f4]; rat_ring
    obtain ⟨A, B, C, hq⟩ := (parallelogram_iff_quadratic u0).mp ⟨hz0, hpar⟩
    have hpsd : IsPSD A B C :=
      (nonneg_quadratic_iff_psd A B C).mp (fun z => by rw [← hq z]; exact (h.nonneg z).1)
    have hqt : ∀ z, evalQ A B C (gturn z) = evalQ A B C z := by
      intro z; rw [← hq (gturn z), ← hq z]; exact (hu_all z).2.2.2
    obtain ⟨hAC, hB0⟩ := (quarter_turn_iff_isotropic A B C).mp hqt
    subst hAC; subst hB0
    have hA_pos : 0 < A := by
      if hA0 : A = 0 then
        exfalso
        obtain ⟨z0, hpos0⟩ := h.nontrivial
        rw [(hu_all z0).1, (hu_all z0).2.1, (hu_all z0).2.2.1, hq z0, hA0] at hpos0
        have ez : evalQ 0 0 0 z0 = 0 := by dsimp [evalQ]; rat_ring
        rw [ez] at hpos0
        have z4 : (0 : Rat) + 0 + 0 + 0 = 0 := rfl
        rw [z4] at hpos0
        exact Q.ne_of_gt hpos0 rfl
      else
        exact Q.pos_of_nonneg_of_ne_zero hpsd.1 hA0
    refine ⟨hc4, A, hA_pos, fun z => ?_⟩
    exact ⟨hq z, (hu_all z).1.trans (hq z), (hu_all z).2.1.trans (hq z), (hu_all z).2.2.1.trans (hq z)⟩
  · rintro ⟨rfl, A, hA_pos, hu⟩
    have hA_nn : 0 ≤ A := by
      induction A using Quotient.ind with
      | _ ra =>
        change 0 * ra.den < ra.num * 1 at hA_pos
        change 0 * ra.den ≤ ra.num * 1
        omega
    have hpsd : IsPSD A 0 A := ⟨hA_nn, hA_nn, by
      have e : A * A - 0 * 0 = A * A := by rat_ring
      rw [e]; exact rat_square_nonnegative A⟩
    have hnn := (nonneg_quadratic_iff_psd A 0 A).mpr hpsd
    have hfn0 : u0 = evalQ A 0 A := funext (fun z => (hu z).1)
    have hfn1 : u1 = evalQ A 0 A := funext (fun z => (hu z).2.1)
    have hfn2 : u2 = evalQ A 0 A := funext (fun z => (hu z).2.2.1)
    have hfn3 : u3 = evalQ A 0 A := funext (fun z => (hu z).2.2.2)
    rw [hfn0, hfn1, hfn2, hfn3]
    refine ⟨⟨evalQ_zero A 0 A, evalQ_zero A 0 A, evalQ_zero A 0 A, evalQ_zero A 0 A⟩,
      fun z => ⟨hnn z, hnn z, hnn z, hnn z⟩, ⟨gone, ?_⟩, ?_⟩
    · have e : evalQ A 0 A gone = A := by
        dsimp [evalQ, gone]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rw [e]
      have f4 : A + A + A + A = 4 * A := by
        have c4 : (4 : Rat) = 2 + 2 := rfl
        rw [c4]; rat_ring
      rw [f4]
      exact Q.mul_pos (by decide : (0 : Rat) < 4) hA_pos
    · intro x0 x1 x2 x3
      let normZ : GI → Int := fun z => z.1 * z.1 + z.2 * z.2
      have hev : ∀ z : GI, evalQ A 0 A z = A * Q.ofInt (normZ z) := by
        intro ⟨m, n⟩
        dsimp [evalQ, normZ]
        rw [rat_ofInt_add, rat_ofInt_mul, rat_ofInt_mul]
        q_expand; ac_rfl
      have hparZ : ∀ u v : GI, normZ (gadd u v) + normZ (gsub u v) = 2 * (normZ u + normZ v) := by
        intro ⟨u1, u2⟩ ⟨v1, v2⟩
        dsimp [normZ, gadd, gsub]
        rw [Int.two_mul]; int_ring
      have hturnZ : ∀ w : GI, normZ (gturn w) = normZ w := by
        intro ⟨w1, w2⟩
        dsimp [normZ, gturn]; int_ring
      dsimp only
      let y := c4Mix x0 x1 x2 x3
      have hy0 : y.1 = gadd (gadd x0 x2) (gadd x1 x3) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, Prod.mk.injEq]; constructor <;> omega
      have hy2 : y.2.2.1 = gsub (gadd x0 x2) (gadd x1 x3) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, gsub, Prod.mk.injEq]; constructor <;> omega
      have hy1 : y.2.1 = gadd (gsub x0 x2) (gturn (gsub x1 x3)) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, gsub, gturn, gneg, Prod.mk.injEq]; constructor <;> omega
      have hy3 : y.2.2.2 = gsub (gsub x0 x2) (gturn (gsub x1 x3)) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, gsub, gturn, gneg, Prod.mk.injEq]; constructor <;> omega
      rw [hev, hev, hev, hev, hev, hev, hev, hev]
      have hz_id : normZ y.1 + normZ y.2.1 + normZ y.2.2.1 + normZ y.2.2.2 =
          4 * (normZ x0 + normZ x1 + normZ x2 + normZ x3) := by
        rw [hy0, hy2, hy1, hy3]
        have s1 := hparZ (gadd x0 x2) (gadd x1 x3)
        have s2 := hparZ (gsub x0 x2) (gturn (gsub x1 x3))
        rw [hturnZ] at s2
        have s3 := hparZ x0 x2
        have s4 := hparZ x1 x3
        omega
      have hl : A * Q.ofInt (normZ y.1) + A * Q.ofInt (normZ y.2.1) +
          A * Q.ofInt (normZ y.2.2.1) + A * Q.ofInt (normZ y.2.2.2) =
          A * Q.ofInt (normZ y.1 + normZ y.2.1 + normZ y.2.2.1 + normZ y.2.2.2) := by
        generalize normZ y.1 = ny0
        generalize normZ y.2.1 = ny1
        generalize normZ y.2.2.1 = ny2
        generalize normZ y.2.2.2 = ny3
        rw [rat_ofInt_add, rat_ofInt_add, rat_ofInt_add]
        q_expand
      have hr : 4 * (A * Q.ofInt (normZ x0) + A * Q.ofInt (normZ x1) +
          A * Q.ofInt (normZ x2) + A * Q.ofInt (normZ x3)) =
          A * Q.ofInt (4 * (normZ x0 + normZ x1 + normZ x2 + normZ x3)) := by
        generalize normZ x0 = nx0
        generalize normZ x1 = nx1
        generalize normZ x2 = nx2
        generalize normZ x3 = nx3
        rw [rat_ofInt_mul, rat_ofInt_add, rat_ofInt_add, rat_ofInt_add]
        have o4 : Q.ofInt 4 = 4 := rfl
        rw [o4]; q_expand; ac_rfl
      rw [hl, hr, hz_id]

/-! ## 6. Non-separable readouts under `H_2` and exact separability criteria -/

def h2Mix (p : GI × GI) : GI × GI := (gadd p.1 p.2, gsub p.1 p.2)

def pairEnergy (p : GI × GI) : Nat := gEnergy p.1 + gEnergy p.2

theorem pairEnergy_pos {p : GI × GI} (hp : p ≠ (gzero, gzero)) : 0 < pairEnergy p := by
  rcases p with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [pairEnergy, gEnergy]
  have s1 := int_sq_nonneg a1
  have s2 := int_sq_nonneg a2
  have t1 := int_sq_nonneg b1
  have t2 := int_sq_nonneg b2
  have na : 0 ≤ a1 * a1 + a2 * a2 := Int.add_nonneg s1 s2
  have nb : 0 ≤ b1 * b1 + b2 * b2 := Int.add_nonneg t1 t2
  by_cases ha1 : a1 = 0
  · by_cases ha2 : a2 = 0
    · by_cases hb1 : b1 = 0
      · by_cases hb2 : b2 = 0
        · exfalso; apply hp
          subst ha1; subst ha2; subst hb1; subst hb2; rfl
        · have := int_sq_pos hb2; have := Int.toNat_of_nonneg nb; omega
      · have := int_sq_pos hb1; have := Int.toNat_of_nonneg nb; omega
    · have := int_sq_pos ha2; have := Int.toNat_of_nonneg na; omega
  · have := int_sq_pos ha1; have := Int.toNat_of_nonneg na; omega

theorem pairEnergy_h2 (p : GI × GI) : pairEnergy (h2Mix p) = 2 * pairEnergy p := by
  rcases p with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [pairEnergy, h2Mix, gEnergy, gadd, gsub]
  have na : 0 ≤ a1 * a1 + a2 * a2 := Int.add_nonneg (int_sq_nonneg a1) (int_sq_nonneg a2)
  have nb : 0 ≤ b1 * b1 + b2 * b2 := Int.add_nonneg (int_sq_nonneg b1) (int_sq_nonneg b2)
  have np : 0 ≤ (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) :=
    Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have nm : 0 ≤ (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) :=
    Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have id1 : ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) +
      ((a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2)) =
      2 * ((a1 * a1 + a2 * a2) + (b1 * b1 + b2 * b2)) := by
    rw [Int.two_mul]; int_ring
  have ta := Int.toNat_of_nonneg na
  have tb := Int.toNat_of_nonneg nb
  have tp := Int.toNat_of_nonneg np
  have tm := Int.toNat_of_nonneg nm
  omega

def inH2Image (y : GI × GI) : Bool :=
  ((y.1.1 + y.2.1) % 2 == 0) && ((y.1.2 + y.2.2) % 2 == 0)

def h2Parent (y : GI × GI) : GI × GI :=
  let a : GI := ((y.1.1 + y.2.1) / 2, (y.1.2 + y.2.2) / 2)
  (a, gsub y.1 a)

theorem h2Mix_parent {y : GI × GI} (hy : inH2Image y = true) : h2Mix (h2Parent y) = y := by
  rcases y with ⟨⟨p1, p2⟩, ⟨r1, r2⟩⟩
  simp only [inH2Image, Bool.and_eq_true, beq_iff_eq] at hy
  dsimp [h2Parent, h2Mix, gadd, gsub]
  simp only [Prod.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem inH2Image_h2Mix (x : GI × GI) : inH2Image (h2Mix x) = true := by
  rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  simp only [inH2Image, h2Mix, gadd, gsub, Bool.and_eq_true, beq_iff_eq]
  exact ⟨by omega, by omega⟩

theorem h2Parent_h2Mix (x : GI × GI) : h2Parent (h2Mix x) = x := by
  rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [h2Parent, h2Mix, gadd, gsub]
  simp only [Prod.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem h2Mix_ne_zero {x : GI × GI} (hx : x ≠ (gzero, gzero)) : h2Mix x ≠ (gzero, gzero) := by
  intro hz
  have := congrArg h2Parent hz
  rw [h2Parent_h2Mix] at this
  exact hx this

theorem pairEnergy_parent_lt {y : GI × GI} (hy0 : y ≠ (gzero, gzero)) (him : inH2Image y = true) :
    pairEnergy (h2Parent y) < pairEnergy y := by
  have heq := congrArg pairEnergy (h2Mix_parent him)
  rw [pairEnergy_h2] at heq
  have hpos := pairEnergy_pos hy0
  omega

def orbitDecompAux : Nat → GI × GI → Nat × (GI × GI)
  | 0, y => (0, y)
  | fuel + 1, y =>
    if y = (gzero, gzero) then (0, (gzero, gzero))
    else if inH2Image y then
      let r := orbitDecompAux fuel (h2Parent y)
      (r.1 + 1, r.2)
    else (0, y)

private theorem orbitDecompAux_zero_arg (fuel : Nat) :
    orbitDecompAux fuel (gzero, gzero) = (0, (gzero, gzero)) := by
  cases fuel with
  | zero => rfl
  | succ f => unfold orbitDecompAux; rw [if_pos rfl]

private theorem orbitDecompAux_eq_of_ge (f1 : Nat) : ∀ (f2 : Nat) (y : GI × GI),
    pairEnergy y ≤ f1 → pairEnergy y ≤ f2 →
    orbitDecompAux f1 y = orbitDecompAux f2 y := by
  induction f1 with
  | zero =>
    intro f2 y hf1 _
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0
      rw [orbitDecompAux_zero_arg 0, orbitDecompAux_zero_arg f2]
    · exfalso
      have hpos := pairEnergy_pos hy0
      omega
  | succ f1 ih =>
    intro f2 y hf1 hf2
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0
      rw [orbitDecompAux_zero_arg (f1 + 1), orbitDecompAux_zero_arg f2]
    · have hpos := pairEnergy_pos hy0
      cases f2 with
      | zero => exfalso; omega
      | succ f2 =>
        unfold orbitDecompAux
        rw [if_neg hy0, if_neg hy0]
        cases him : inH2Image y with
        | false => rfl
        | true =>
          dsimp only
          have hlt := pairEnergy_parent_lt hy0 him
          rw [ih f2 (h2Parent y) (by omega) (by omega)]

def orbitDecomp (y : GI × GI) : Nat × (GI × GI) :=
  orbitDecompAux (pairEnergy y) y

theorem orbitDecomp_unfold_image {y : GI × GI} (hy0 : y ≠ (gzero, gzero)) (him : inH2Image y = true) :
    orbitDecomp y = ((orbitDecomp (h2Parent y)).1 + 1, (orbitDecomp (h2Parent y)).2) := by
  conv => lhs; unfold orbitDecomp
  have hpos := pairEnergy_pos hy0
  have hlt := pairEnergy_parent_lt hy0 him
  obtain ⟨f, hf⟩ : ∃ f, pairEnergy y = f + 1 := ⟨pairEnergy y - 1, by omega⟩
  rw [hf]
  unfold orbitDecompAux
  rw [if_neg hy0, him]
  dsimp only
  rw [orbitDecompAux_eq_of_ge f (pairEnergy (h2Parent y)) (h2Parent y) (by omega) (Nat.le_refl _)]
  rfl

theorem orbitDecomp_zero : orbitDecomp (gzero, gzero) = (0, (gzero, gzero)) :=
  orbitDecompAux_zero_arg _

theorem orbitDecomp_seed {s : GI × GI} (hs0 : s ≠ (gzero, gzero)) (hseed : inH2Image s = false) :
    orbitDecomp s = (0, s) := by
  unfold orbitDecomp
  cases hE : pairEnergy s with
  | zero => rfl
  | succ f =>
    unfold orbitDecompAux
    rw [if_neg hs0, hseed]
    rfl

theorem orbitDecomp_step {x : GI × GI} (hx : x ≠ (gzero, gzero)) :
    orbitDecomp (h2Mix x) = ((orbitDecomp x).1 + 1, (orbitDecomp x).2) := by
  rw [orbitDecomp_unfold_image (h2Mix_ne_zero hx) (inH2Image_h2Mix x), h2Parent_h2Mix x]

def h2Iter : Nat → GI × GI → GI × GI
  | 0, s => s
  | k + 1, s => h2Mix (h2Iter k s)

private theorem orbitDecomp_spec_aux (fuel : Nat) : ∀ (y : GI × GI),
    pairEnergy y ≤ fuel → y ≠ (gzero, gzero) →
    inH2Image (orbitDecomp y).2 = false ∧
    (orbitDecomp y).2 ≠ (gzero, gzero) ∧
    h2Iter (orbitDecomp y).1 (orbitDecomp y).2 = y := by
  induction fuel with
  | zero =>
    intro y hf hy0
    exfalso; have := pairEnergy_pos hy0; omega
  | succ fuel ih =>
    intro y hf hy0
    cases him : inH2Image y with
    | false =>
      rw [orbitDecomp_seed hy0 him]
      exact ⟨him, hy0, rfl⟩
    | true =>
      have hlt := pairEnergy_parent_lt hy0 him
      have hpar_ne : h2Parent y ≠ (gzero, gzero) := by
        intro hz
        have := h2Mix_parent him
        rw [hz] at this
        exact hy0 this.symm
      have ih_res := ih (h2Parent y) (by omega) hpar_ne
      rw [orbitDecomp_unfold_image hy0 him]
      refine ⟨ih_res.1, ih_res.2.1, ?_⟩
      dsimp [h2Iter]
      rw [ih_res.2.2]
      exact h2Mix_parent him

/-- Every nonzero point in `GI × GI` equals `H_2^k s` for a unique depth `k` and a seed `s`
outside `Im(H_2)`. -/
theorem orbitDecomp_spec (y : GI × GI) (hy0 : y ≠ (gzero, gzero)) :
    inH2Image (orbitDecomp y).2 = false ∧
    (orbitDecomp y).2 ≠ (gzero, gzero) ∧
    h2Iter (orbitDecomp y).1 (orbitDecomp y).2 = y :=
  orbitDecomp_spec_aux (pairEnergy y) y (Nat.le_refl _) hy0

def powRat (c : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => c * powRat c k

theorem powRat_nonneg {c : Rat} (hc : 0 ≤ c) (k : Nat) : 0 ≤ powRat c k := by
  induction k with
  | zero => exact rat_ofInt_nonneg (by decide : (0 : Int) ≤ 1)
  | succ k ih => exact Q.mul_nonneg hc ih

def seedReadout (c : Rat) (f : GI × GI → Rat) (x : GI × GI) : Rat :=
  if x = (gzero, gzero) then 0
  else powRat c (orbitDecomp x).1 * f (orbitDecomp x).2

theorem seedReadout_keeps_weight (c : Rat) (hc : 0 ≤ c) (f : GI × GI → Rat)
    (hf : ∀ s, 0 ≤ f s) :
    seedReadout c f (gzero, gzero) = 0 ∧
    (∀ x, 0 ≤ seedReadout c f x) ∧
    (∀ x, seedReadout c f (h2Mix x) = c * seedReadout c f x) := by
  refine ⟨by unfold seedReadout; rw [if_pos rfl], ?_, ?_⟩
  · intro x
    dsimp [seedReadout]
    by_cases hx : x = (gzero, gzero)
    · rw [if_pos hx]; exact rat_ofInt_nonneg (Int.le_refl 0)
    · rw [if_neg hx]; exact Q.mul_nonneg (powRat_nonneg hc _) (hf _)
  · intro x
    by_cases hx : x = (gzero, gzero)
    · subst hx
      have hz : h2Mix (gzero, gzero) = (gzero, gzero) := rfl
      rw [hz]
      unfold seedReadout
      rw [if_pos rfl]
      rat_ring
    · have hmx := h2Mix_ne_zero hx
      unfold seedReadout
      rw [if_neg hmx, if_neg hx, orbitDecomp_step hx]
      dsimp [powRat]
      rat_ring

/-- Every rational multiplier `0 ≤ c` (including `c = 0, 1, 2, 3`) is realized by a nontrivial
anchored nonnegative readout keeping weight under `H_2`. -/
theorem every_nonneg_multiplier_realized (c : Rat) (hc : 0 ≤ c) :
    let f : GI × GI → Rat := fun s => if s = (gone, gzero) then 1 else 0
    let R := seedReadout c f
    R (gzero, gzero) = 0 ∧
    (∀ x, 0 ≤ R x) ∧
    0 < R (gone, gzero) ∧
    R (gneg gone, gzero) = 0 ∧
    (∀ x, R (h2Mix x) = c * R x) := by
  intro f R
  have hf_nn : ∀ s, 0 ≤ f s := by
    intro s; dsimp [f]
    by_cases hs : s = (gone, gzero)
    · rw [if_pos hs]; decide
    · rw [if_neg hs]; decide
  obtain ⟨h0, hnn, hk⟩ := seedReadout_keeps_weight c hc f hf_nn
  have hs1 : (gone, gzero) ≠ (gzero, gzero) := by decide
  have him1 : inH2Image (gone, gzero) = false := by decide
  have hs2 : (gneg gone, gzero) ≠ (gzero, gzero) := by decide
  have him2 : inH2Image (gneg gone, gzero) = false := by decide
  have hne12 : (gneg gone, gzero) ≠ (gone, gzero) := by decide
  refine ⟨h0, hnn, ?_, ?_, hk⟩
  · dsimp [R, seedReadout]
    rw [if_neg hs1, orbitDecomp_seed hs1 him1]
    dsimp [powRat, f]
    decide
  · dsimp [R, seedReadout]
    rw [if_neg hs2, orbitDecomp_seed hs2 him2]
    dsimp [powRat, f]
    rw [if_neg hne12]
    rat_ring

private theorem general_h2_uniqueness_aux (R : GI × GI → Rat) (c : Rat)
    (h0 : R (gzero, gzero) = 0) (hk : ∀ x, R (h2Mix x) = c * R x) (fuel : Nat) :
    ∀ (y : GI × GI), pairEnergy y ≤ fuel → R y = seedReadout c R y := by
  induction fuel with
  | zero =>
    intro y hf
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0; unfold seedReadout; rw [if_pos rfl, h0]
    · exfalso; have := pairEnergy_pos hy0; omega
  | succ fuel ih =>
    intro y hf
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0; unfold seedReadout; rw [if_pos rfl, h0]
    · cases him : inH2Image y with
      | false =>
        unfold seedReadout
        rw [if_neg hy0, orbitDecomp_seed hy0 him]
        dsimp [powRat]
        rat_ring
      | true =>
        have hlt := pairEnergy_parent_lt hy0 him
        have hpar_ne : h2Parent y ≠ (gzero, gzero) := by
          intro hz
          have := h2Mix_parent him
          rw [hz] at this
          exact hy0 this.symm
        have ih_res := ih (h2Parent y) (by omega)
        have hstep : R y = c * R (h2Parent y) := by
          conv => lhs; rw [← h2Mix_parent him]
          exact hk (h2Parent y)
        rw [hstep, ih_res]
        unfold seedReadout
        rw [if_neg hy0, if_neg hpar_ne, orbitDecomp_unfold_image hy0 him]
        dsimp [powRat]
        rat_ring

/-- Every general `H_2` weight-keeper is uniquely determined by its restriction to seeds. -/
theorem general_h2_uniqueness (R : GI × GI → Rat) (c : Rat)
    (h0 : R (gzero, gzero) = 0) (hk : ∀ x, R (h2Mix x) = c * R x) (y : GI × GI) :
    R y = seedReadout c R y :=
  general_h2_uniqueness_aux R c h0 hk (pairEnergy y) y (Nat.le_refl _)

/-- Necessary and sufficient algebraic test for separability of any anchored two-sector readout. -/
theorem separable_iff_axis_sum (R : GI × GI → Rat) (h0 : R (gzero, gzero) = 0) :
    (∃ u v : GI → Rat, u gzero = 0 ∧ v gzero = 0 ∧ ∀ a b, R (a, b) = u a + v b) ↔
    (∀ a b, R (a, b) = R (a, gzero) + R (gzero, b)) := by
  constructor
  · rintro ⟨u, v, hu0, hv0, hR⟩ a b
    rw [hR a b, hR a gzero, hR gzero b, hu0, hv0]
    rat_ring
  · intro hax
    exact ⟨fun a => R (a, gzero), fun b => R (gzero, b), h0, h0, hax⟩

def quadNonSep (p : GI × GI) : Rat :=
  3 * Q.ofInt p.1.1 * Q.ofInt p.1.1 + 2 * Q.ofInt p.1.1 * Q.ofInt p.2.1 + Q.ofInt p.2.1 * Q.ofInt p.2.1

/-- Positive quadratic non-separable witness at `c = 2`:
`R(a, b) = 3 x^2 + 2 x y + y^2` (`x = Re a`, `y = Re b`) is anchored, nonnegative everywhere,
and satisfies `R(H_2 p) = 2 R(p)`, yet fails `R(1, 1) = R(1, 0) + R(0, 1)`. -/
theorem positive_quadratic_nonseparable_witness :
    quadNonSep (gzero, gzero) = 0 ∧
    (∀ p, 0 ≤ quadNonSep p) ∧
    (∀ p, quadNonSep (h2Mix p) = 2 * quadNonSep p) ∧
    quadNonSep (gone, gone) ≠ quadNonSep (gone, gzero) + quadNonSep (gzero, gone) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro ⟨⟨x, _⟩, ⟨y, _⟩⟩
    have hsos : quadNonSep ((x, 0), (y, 0)) =
        (Q.ofInt x + Q.ofInt y) * (Q.ofInt x + Q.ofInt y) +
        2 * (Q.ofInt x * Q.ofInt x) := by
      dsimp [quadNonSep]
      have f3 : (3 : Rat) = 2 + 1 := rfl
      rw [f3]; rat_ring
    change 0 ≤ quadNonSep ((x, 0), (y, 0))
    rw [hsos]
    exact Q.add_nonneg (rat_square_nonnegative _)
      (Q.mul_nonneg (by decide : (0 : Rat) ≤ 2) (rat_square_nonnegative _))
  · intro ⟨⟨x, x2⟩, ⟨y, y2⟩⟩
    dsimp [quadNonSep, h2Mix, gadd, gsub]
    rw [rat_ofInt_add, rat_ofInt_sub]
    have f3 : (3 : Rat) = 2 + 1 := rfl
    rw [f3]; rat_ring

def symNonSep (p : GI × GI) : Rat :=
  if (p.1.2 == 0) && (p.2.2 == 0) then
    Q.ofInt (p.1.1 * p.1.1 + p.2.1 * p.2.1)
  else 0

/-- Without quadraticity, swap symmetry and independent sector sign symmetries at `c = 2` still
do not force separability: `symNonSep` has all those symmetries and keeps weight under `H_2`,
yet fails `symNonSep(1, i) = symNonSep(1, 0) + symNonSep(0, i)`. -/
theorem symmetric_nonseparable_witness :
    symNonSep (gzero, gzero) = 0 ∧
    (∀ p, 0 ≤ symNonSep p) ∧
    (∀ a b, symNonSep (b, a) = symNonSep (a, b)) ∧
    (∀ a b, symNonSep (gneg a, b) = symNonSep (a, b)) ∧
    (∀ a b, symNonSep (a, gneg b) = symNonSep (a, b)) ∧
    (∀ p, symNonSep (h2Mix p) = 2 * symNonSep p) ∧
    symNonSep (gone, gi) ≠ symNonSep (gone, gzero) + symNonSep (gzero, gi) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [symNonSep]
    cases (a2 == 0) && (b2 == 0)
    · rw [if_neg Bool.noConfusion]; exact rat_ofInt_nonneg (Int.le_refl 0)
    · rw [if_pos rfl]; exact rat_ofInt_nonneg (Int.add_nonneg (int_sq_nonneg a1) (int_sq_nonneg b1))
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [symNonSep]
    cases ha : (a2 == 0) <;> cases hb : (b2 == 0)
    · rfl
    · rfl
    · rfl
    · change Q.ofInt (b1 * b1 + a1 * a1) = Q.ofInt (a1 * a1 + b1 * b1)
      rw [Int.add_comm]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [symNonSep, gneg]
    have hneg0 : ((-a2) == 0) = (a2 == 0) := by
      by_cases h : a2 = 0
      · subst h; rfl
      · have hn : -a2 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr h]
    rw [hneg0]
    have hsq : (-a1) * (-a1) = a1 * a1 := by int_ring
    rw [hsq]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [symNonSep, gneg]
    have hneg0 : ((-b2) == 0) = (b2 == 0) := by
      by_cases h : b2 = 0
      · subst h; rfl
      · have hn : -b2 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr h]
    rw [hneg0]
    have hsq : (-b1) * (-b1) = b1 * b1 := by int_ring
    rw [hsq]
  · intro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [symNonSep, h2Mix, gadd, gsub]
    have heqv : (((a2 + b2 == 0) && (a2 - b2 == 0))) = ((a2 == 0) && (b2 == 0)) := by
      by_cases h1 : a2 = 0 <;> by_cases h2 : b2 = 0
      · subst h1; subst h2; rfl
      · subst h1
        have n1 : 0 + b2 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr h2]; rfl
      · subst h2
        have n1 : a2 + 0 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr h1]; rfl
      · by_cases hs : a2 + b2 = 0
        · have nd : a2 - b2 ≠ 0 := by omega
          rw [beq_iff_eq.mpr hs, beq_eq_false_iff_ne.mpr nd, beq_eq_false_iff_ne.mpr h1]; rfl
        · rw [beq_eq_false_iff_ne.mpr hs, beq_eq_false_iff_ne.mpr h1]; rfl
    rw [heqv]
    cases (a2 == 0) && (b2 == 0)
    · rw [if_neg Bool.noConfusion, if_neg Bool.noConfusion]; rat_ring
    · rw [if_pos rfl, if_pos rfl]
      have id1 : (a1 + b1) * (a1 + b1) + (a1 - b1) * (a1 - b1) =
          2 * (a1 * a1 + b1 * b1) := by
        rw [Int.two_mul]; int_ring
      rw [id1, rat_ofInt_mul]
      rfl

end WitnessedDifference.GaussianQuadraticSelector


```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean`
- sha256: `5b0ffcaf838a83b15ad4710adb3b641767a2bc4bfb92f894f6c1fb418ef06427`
- words: 4463

```lean
import Reasoning.ReportClosure
import WitnessedDifference.CechContextCohomology
import WitnessedDifference.ComponentHolonomy
import WitnessedDifference.RelatedFamily2Groupoid

/-!
# LocalGlobalObstructionSchema: unified local-section / global-obstruction schema across report closure, Z/2 contextuality, and gauge holonomy; constructive OWE-33 discharge and exact WLEM price of OWE-28 (DER-14502)

Layer: formal distinction and structural obstruction. Nothing here is an operational specification
or a performed witnessing.

Context (Rung 6, Stage 5 Problem 3, retiring `OWE-33` and `OWE-28`). Across `DER-13004`
(`ReportClosure`), `DER-116` / `DER-14501` (`CechContextCohomology`), and `DER-361`
(`ComponentHolonomy`), local sections exist at every declared index while global gluing fails when
an explicit obstruction witness is inhabited. At the same time, Rung `R6` holds two open
holonomy/obstruction terms with different constructive status:
- `OWE-33` (`obstruction_witness_under_closure_terms`): asks whether fixed-point / loop-holonomy
  obstruction data is invariant across `D`, `freeClosure D`, and sound `relatedClosure D E sound`;
- `OWE-28` (`holonomy_root_choice_terms`): asks whether `LocalLoopPairs D` yields a global natural
  section without supplied component representatives and routes.

This module establishes:

1. **Unified `LocalGlobalSystem` and `CompleteLocalGlobalSystem` schema:**
   - `LocalGlobalSystem` (`Idx`, `LocalSec`, `GlobalSec`, `restrict`, `ObstructionWitness`,
     `sound_obstruction`) with `LocalFine`, `GlobalExists`, and `no_global_of_obstruction`;
   - `CompleteLocalGlobalSystem` adding constructive `(ObstructionWitness → Empty) → GlobalExists`
     (`global_iff_obstruction_empty`).
2. **Three domain instantiations:**
   - `reasoningClosureCompleteInstance` (`DER-13004`): global decoders vs `Same`-identified residue
     pairs, instantiated on `r12` singletons (obstructed) vs combined `r12` (unobstructed);
   - `contextualityCompleteInstance` (`DER-116`, `DER-14501`): local context valuations vs global
     valuations and nonzero `H1Z2` class witnesses, instantiated on Mermin-Peres, GHZ, and 3-window
     Specker vs even/flipped positive controls;
   - `gaugeHolonomyInstance` (`DER-361`): admissible fiber pairs vs natural sections `HIsNatural`
     and root loop-movement witnesses, instantiated on `xorParallelFamily` and `squareAdj` (obstructed)
     plus constructive completeness on routed finite `Bool` fibers (`oneObjectBoolCompleteInstance`).
3. **Constructive discharge of `OWE-33` vs exact `WLEM` price of `OWE-28`:**
   - `owe33_closure_obstruction_iff`: in `S0_lean_core_host` (zero `WLEM`), `LoopFixed`,
     `LocalLoopPairs`, fixed-point-free loop obstruction inhabitation, and `HIsNatural` section
     existence are all equivalent across `D`, `freeClosure D`, and `relatedClosure D E sound`,
     retiring `OWE-33` as `DISCHARGED_BY DER-14502`;
   - `routed_gluing_constructive`: with explicit `ComponentRoutes D`, `LocalLoopPairs D` yields a
     natural section constructively in `S0_lean_core_host`;
   - `unrestrictedGluing_on_signFamilies_iff_wlem`: on public two-object proposition-indexed
     families `SignPropFamily p`, `LocalLoopPairs (SignPropFamily p)` always holds, its loop
     obstruction witness type is empty (`signPropFamily_loopObstruction_empty`), and existence of a
     natural section for all `p : Prop` is equivalent to weak excluded middle `∀ p : Prop, ¬ p ∨ ¬¬ p`,
     pricing `OWE-28` (`holonomy_root_choice_terms`) at `WLEM` (`PRICED` by `WLEM` / `DER-14502`);
   - `fork5_heyting_wlem_separation`: finite Heyting algebra check showing `WLEM` evaluates to top
     on the 3-chain and 4-element Boolean diamond yet fails at `{l}` on the 5-element Kripke fork
     upset algebra `Fork5 = {∅, {l}, {t}, {l, t}, {r, l, t}}`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.LocalGlobalObstructionSchema

open OmegaCodex.Reasoning.ReportClosure
  (Same Recoverable findJoint findJoint_spec closure_iff r12 a3 combined_reports)
open WitnessedDifference.CechContextCohomology
  (finAllZ2 finAllZ2_eq_true_iff Z2CochainSystem classZ2 zeroClassZ2 glues_iff_class_zero
   mpSys mpTarget mpEvenTarget merminPeres_local_sections_inhabited
   merminPeres_class_nonzero merminPeres_evenControl_glues_and_class_zero
   ghzSys ghzTarget ghzFlippedTarget ghz_local_sections_inhabited
   ghz_class_nonzero ghz_flippedControl_glues_and_class_zero
   speckerSys speckerTarget speckerParity_local_and_pairwise_inhabited speckerParity_class_nonzero)
open WitnessedDifference.FamilyClosureNaturality
  (NonZeroPair PresIso HFamily HSec HIsNatural
   mapPair_refl mapPair_symm_right boolEqObs negIso boolPair negIso_moves)
open WitnessedDifference.NaturalSectionHolonomy
  (Walk transport_of_natural LoopFixed oneObject
   flipFamily squareAdj squareWalk squareWalk_transport)
open WitnessedDifference.ComponentHolonomy
  (LocalLoopPairs component_values_iff_unique_section UnrestrictedGluing
   unrestricted_gluing_implies_weak_excluded_middle)
open WitnessedDifference.FamilyRelations
  (freeClosure Equations RespectsEquations relatedClosure
   heterogeneous_closure_naturality related_closure_naturality)
open WitnessedDifference.RelatedFamily2Groupoid
  (freeClosure_natural_and_loops relatedClosure_closed_walk_actions_iff
   xorParallelFamily xorNegArrowWalk walkWPath_mapPair walkIso_xorNegArrowWalk xorNegPath_moves_pair)

/-! ## 1. Unified `LocalGlobalSystem` and `CompleteLocalGlobalSystem` schema -/

/-- Unified local-section / global-obstruction schema across declared local indices `Idx`. -/
structure LocalGlobalSystem where
  Idx : Type
  LocalSec : Idx → Type
  GlobalSec : Type
  restrict : ∀ i : Idx, GlobalSec → LocalSec i
  ObstructionWitness : Type
  sound_obstruction : ObstructionWitness → ¬ Nonempty GlobalSec

namespace LocalGlobalSystem

/-- Every local index admits at least one local section. -/
def LocalFine (S : LocalGlobalSystem) : Prop :=
  ∀ i : S.Idx, Nonempty (S.LocalSec i)

/-- At least one global section exists. -/
def GlobalExists (S : LocalGlobalSystem) : Prop :=
  Nonempty S.GlobalSec

/-- Any inhabited obstruction witness refutes global section existence. -/
theorem no_global_of_obstruction (S : LocalGlobalSystem) (w : S.ObstructionWitness) :
    ¬ S.GlobalExists :=
  S.sound_obstruction w

/-- Any global section restricts to witness `LocalFine` at every index. -/
theorem localFine_of_globalExists (S : LocalGlobalSystem) (hg : S.GlobalExists) :
    S.LocalFine := by
  obtain ⟨g⟩ := hg
  exact fun i => ⟨S.restrict i g⟩

end LocalGlobalSystem

/-- Constructively complete local-to-global system: refuting all obstruction witnesses constructs a
global section without choice assumptions. -/
structure CompleteLocalGlobalSystem extends LocalGlobalSystem where
  complete_gluing : (ObstructionWitness → Empty) → Nonempty GlobalSec

theorem global_iff_obstruction_empty (S : CompleteLocalGlobalSystem) :
    S.toLocalGlobalSystem.GlobalExists ↔ ¬ Nonempty S.ObstructionWitness := by
  constructor
  · rintro hg ⟨w⟩
    exact S.sound_obstruction w hg
  · intro hne
    exact S.complete_gluing (fun w => (hne ⟨w⟩).elim)

/-! ## 2. Domain 1 (`DER-13004`): Reasoning report closure and residue-pair obstructions -/

/-- Constructively complete `LocalGlobalSystem` for `ReportClosure.Recoverable F a`:
local records carry `a x`, global sections are joint-report decoders `g`, and obstruction witnesses
are `Same`-identified record pairs disagreeing on `a`. -/
def reasoningClosureCompleteInstance {n f r : Nat}
    (F : Fin f → Fin n → Fin r) (a : Fin n → Int) : CompleteLocalGlobalSystem where
  Idx := Fin n
  LocalSec x := { v : Int // v = a x }
  GlobalSec := { g : (Fin f → Fin r) → Int // ∀ x : Fin n, a x = g (fun j => F j x) }
  restrict x g := ⟨g.val (fun j => F j x), (g.property x).symm⟩
  ObstructionWitness := { p : Fin n × Fin n // Same F p.1 p.2 ∧ a p.1 ≠ a p.2 }
  sound_obstruction := by
    rintro ⟨⟨x, y⟩, hsame, hne⟩ ⟨⟨g, hg⟩⟩
    exact hne ((closure_iff F a).mp ⟨g, hg⟩ x y hsame)
  complete_gluing := by
    intro noObs
    have hc : ∀ x y : Fin n, Same F x y → a x = a y := by
      intro x y hsame
      by_cases heq : a x = a y
      · exact heq
      · exact (noObs ⟨(x, y), hsame, heq⟩).elim
    exact ⟨⟨fun v => findJoint F a v n, fun x => (findJoint_spec F a hc x n x.isLt).symm⟩⟩

abbrev reasoningClosureInstance {n f r : Nat}
    (F : Fin f → Fin n → Fin r) (a : Fin n → Int) : LocalGlobalSystem :=
  (reasoningClosureCompleteInstance F a).toLocalGlobalSystem

theorem reasoningClosure_localFine {n f r : Nat}
    (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    (reasoningClosureInstance F a).LocalFine :=
  fun x => ⟨⟨a x, rfl⟩⟩

theorem reasoningClosure_global_iff_recoverable {n f r : Nat}
    (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    (reasoningClosureInstance F a).GlobalExists ↔ Recoverable F a :=
  ⟨fun ⟨⟨g, hg⟩⟩ => ⟨g, hg⟩, fun ⟨g, hg⟩ => ⟨⟨g, hg⟩⟩⟩

/-- Concrete `DER-13004` separation inside `LocalGlobalSystem`: singleton report `r12 0` is locally
fine yet obstructed by residue pair `(0, 1)`, whereas combined `r12` has empty obstruction and glues. -/
theorem reasoningClosure_r12_separation :
    (reasoningClosureInstance (fun _ : Fin 1 => r12 0) a3).LocalFine ∧
    Nonempty (reasoningClosureInstance (fun _ : Fin 1 => r12 0) a3).ObstructionWitness ∧
    ¬ (reasoningClosureInstance (fun _ : Fin 1 => r12 0) a3).GlobalExists ∧
    (reasoningClosureInstance r12 a3).GlobalExists := by
  have hobs : (reasoningClosureInstance (fun _ : Fin 1 => r12 0) a3).ObstructionWitness :=
    ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), fun _ => rfl, by decide⟩
  refine ⟨reasoningClosure_localFine _ _, ⟨hobs⟩,
    LocalGlobalSystem.no_global_of_obstruction _ hobs, ?_⟩
  exact (reasoningClosure_global_iff_recoverable r12 a3).mpr combined_reports.2.2

/-! ## 3. Domain 2 (`DER-116`, `DER-14501`): `Z/2` Cech contextuality systems -/

/-- Prepend a head `Bool` bit `b` to `f : Fin n → Bool` to obtain `Fin (n + 1) → Bool`. -/
def consBitVec {n : Nat} (b : Bool) (f : Fin n → Bool) : Fin (n + 1) → Bool
  | ⟨0, _⟩ => b
  | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Tail of `x : Fin (n + 1) → Bool` on `Fin n`. -/
def tailBitVec {n : Nat} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem consBitVec_head_tail {n : Nat} (x : Fin (n + 1) → Bool) :
    consBitVec (x ⟨0, Nat.zero_lt_succ n⟩) (tailBitVec x) = x := by
  funext ⟨val, isLt⟩
  cases val <;> rfl

/-- Exhaustive constructive enumeration of all `2^n` functions `Fin n → Bool`. -/
def allBitVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allBitVecs n).map (consBitVec false) ++ (allBitVecs n).map (consBitVec true)

theorem mem_allBitVecs : ∀ {n : Nat} (x : Fin n → Bool), x ∈ allBitVecs n
  | 0, x => by
      have heq : x = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
      rw [heq]
      exact List.mem_singleton_self _
  | n + 1, x => by
      rw [← consBitVec_head_tail x]
      unfold allBitVecs
      rw [List.mem_append]
      have htail := mem_allBitVecs (tailBitVec x)
      cases x ⟨0, Nat.zero_lt_succ n⟩ with
      | false => exact Or.inl (List.mem_map.mpr ⟨tailBitVec x, htail, rfl⟩)
      | true => exact Or.inr (List.mem_map.mpr ⟨tailBitVec x, htail, rfl⟩)

/-- Search a candidate list for a global valuation solving `S.d0Mod2 x = target`. -/
def findValuationIn (S : Z2CochainSystem) (target : Fin S.numCtxs → Bool) :
    List (Fin S.numVars → Bool) → Option { x : Fin S.numVars → Bool // S.d0Mod2 x = target }
  | [] => none
  | x :: xs =>
      if h : finAllZ2 S.numCtxs (fun j => S.d0Mod2 x j == target j) = true then
        some ⟨x, funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h j)⟩
      else
        findValuationIn S target xs

theorem findValuationIn_none_imp_not_mem (S : Z2CochainSystem)
    (target : Fin S.numCtxs → Bool) :
    ∀ (L : List (Fin S.numVars → Bool)),
      findValuationIn S target L = none →
      ∀ x ∈ L, S.d0Mod2 x ≠ target
  | [], _, _, hmem => by cases hmem
  | x :: xs, hnone, y, hmem => by
      dsimp only [findValuationIn] at hnone
      by_cases h : finAllZ2 S.numCtxs (fun j => S.d0Mod2 x j == target j) = true
      · rw [dif_pos h] at hnone
        nomatch hnone
      · rw [dif_neg h] at hnone
        rcases List.mem_cons.mp hmem with rfl | htail
        · intro heq
          apply h
          refine (finAllZ2_eq_true_iff _).mpr fun j => ?_
          rw [congrFun heq j]
          simp
        · exact findValuationIn_none_imp_not_mem S target xs hnone y htail

/-- Constructively complete `LocalGlobalSystem` for any finite `Z2CochainSystem`:
local sections satisfy context `j`, global sections solve `S.d0Mod2 x = target`, and obstruction
witnesses are nonzero cohomology certificates `PLift (classZ2 S target ≠ zeroClassZ2 S)`. -/
def contextualityCompleteInstance (S : Z2CochainSystem)
    (target : Fin S.numCtxs → Bool) : CompleteLocalGlobalSystem where
  Idx := Fin S.numCtxs
  LocalSec j := { xLoc : Fin S.numVars → Bool // S.d0Mod2 xLoc j = target j }
  GlobalSec := { x : Fin S.numVars → Bool // S.d0Mod2 x = target }
  restrict j g := ⟨g.val, congrFun g.property j⟩
  ObstructionWitness := PLift (classZ2 S target ≠ zeroClassZ2 S)
  sound_obstruction := by
    rintro ⟨hnez⟩ ⟨⟨x, hx⟩⟩
    exact hnez ((glues_iff_class_zero S target).mp ⟨x, hx⟩)
  complete_gluing := by
    intro noObs
    cases hfind : findValuationIn S target (allBitVecs S.numVars) with
    | some sol => exact ⟨sol⟩
    | none =>
        have hno : ¬ ∃ x : Fin S.numVars → Bool, S.d0Mod2 x = target := by
          rintro ⟨x, hx⟩
          exact findValuationIn_none_imp_not_mem S target (allBitVecs S.numVars) hfind
            x (mem_allBitVecs x) hx
        have hnez : classZ2 S target ≠ zeroClassZ2 S :=
          fun hz => hno ((glues_iff_class_zero S target).mpr hz)
        exact (noObs ⟨hnez⟩).elim

abbrev contextualityInstance (S : Z2CochainSystem)
    (target : Fin S.numCtxs → Bool) : LocalGlobalSystem :=
  (contextualityCompleteInstance S target).toLocalGlobalSystem

/-- Mermin-Peres, GHZ, and 3-window Specker inside `contextualityInstance`: all three satisfy
`LocalFine` with inhabited `ObstructionWitness`, while their positive controls satisfy `GlobalExists`. -/
theorem contextuality_benchmarks_in_schema :
    (contextualityInstance mpSys mpTarget).LocalFine ∧
    Nonempty (contextualityInstance mpSys mpTarget).ObstructionWitness ∧
    (contextualityInstance mpSys mpEvenTarget).GlobalExists ∧
    (contextualityInstance ghzSys ghzTarget).LocalFine ∧
    Nonempty (contextualityInstance ghzSys ghzTarget).ObstructionWitness ∧
    (contextualityInstance ghzSys ghzFlippedTarget).GlobalExists ∧
    (contextualityInstance speckerSys speckerTarget).LocalFine ∧
    Nonempty (contextualityInstance speckerSys speckerTarget).ObstructionWitness := by
  refine ⟨?_, ⟨⟨merminPeres_class_nonzero⟩⟩, ?_, ?_, ⟨⟨ghz_class_nonzero⟩⟩, ?_, ?_,
    ⟨⟨speckerParity_class_nonzero⟩⟩⟩
  · intro j
    obtain ⟨xLoc, hx⟩ := merminPeres_local_sections_inhabited j
    exact ⟨⟨xLoc, hx⟩⟩
  · exact ⟨⟨_, merminPeres_evenControl_glues_and_class_zero.1⟩⟩
  · intro j
    obtain ⟨xLoc, hx⟩ := ghz_local_sections_inhabited j
    exact ⟨⟨xLoc, hx⟩⟩
  · exact ⟨⟨_, ghz_flippedControl_glues_and_class_zero.1⟩⟩
  · intro j
    obtain ⟨xLoc, hx⟩ := speckerParity_local_and_pairwise_inhabited.1 j
    exact ⟨⟨xLoc, hx⟩⟩

/-! ## 4. Domain 3 (`DER-361`): Gauge holonomy over `HFamily` -/

/-- General `LocalGlobalSystem` for natural sections over `D : HFamily`:
local sections are admissible `NonZeroPair` values per object, global sections are natural sections
`{ s : HSec D // HIsNatural D s }`, and an obstruction witness picks an object `a` where every
admissible pair `q` is moved by some closed walk `w : Walk D a a`. -/
def gaugeHolonomyInstance (D : HFamily) : LocalGlobalSystem where
  Idx := D.Obj
  LocalSec a := NonZeroPair (D.obs a)
  GlobalSec := { s : HSec D // HIsNatural D s }
  restrict a g := g.val a
  ObstructionWitness := Σ a : D.Obj, ∀ q : NonZeroPair (D.obs a), { w : Walk D a a // w.transport q ≠ q }
  sound_obstruction := by
    rintro ⟨a, hmove⟩ ⟨⟨s, hs⟩⟩
    exact (hmove (s a)).property (transport_of_natural hs (hmove (s a)).val)

/-- Constructively complete `LocalGlobalSystem` on the one-object `Bool` holonomy family carrying
`negIso` (`b = true`) or `PresIso.refl boolEqObs` (`b = false`). -/
def oneObjectBoolCompleteInstance (b : Bool) : CompleteLocalGlobalSystem where
  toLocalGlobalSystem :=
    gaugeHolonomyInstance (oneObject boolEqObs (cond b negIso (PresIso.refl boolEqObs)))
  complete_gluing := by
    intro noObs
    cases b with
    | false =>
        refine ⟨⟨fun _ => boolPair, ?_⟩⟩
        intro u v h
        cases u; cases v; cases h
        exact mapPair_refl boolEqObs boolPair
    | true =>
        let loop : Walk (oneObject boolEqObs negIso) () () :=
          Walk.fwd (D := oneObject boolEqObs negIso) () (Walk.nil (D := oneObject boolEqObs negIso) ())
        have hobs : (gaugeHolonomyInstance (oneObject boolEqObs negIso)).ObstructionWitness :=
          ⟨(), fun q => ⟨loop, negIso_moves q⟩⟩
        exact (noObs hobs).elim

/-- Concrete gauge holonomy obstructions inside `gaugeHolonomyInstance`: both `xorParallelFamily`
and the 4-site 2-label square `flipFamily boolEqObs negIso squareAdj` satisfy `LocalFine` and carry
explicit closed-walk obstruction witnesses refuting `GlobalExists`. -/
theorem gaugeHolonomy_xor_and_square_obstructions :
    (gaugeHolonomyInstance xorParallelFamily).LocalFine ∧
    Nonempty (gaugeHolonomyInstance xorParallelFamily).ObstructionWitness ∧
    ¬ (gaugeHolonomyInstance xorParallelFamily).GlobalExists ∧
    (gaugeHolonomyInstance (flipFamily boolEqObs negIso squareAdj)).LocalFine ∧
    Nonempty (gaugeHolonomyInstance (flipFamily boolEqObs negIso squareAdj)).ObstructionWitness ∧
    ¬ (gaugeHolonomyInstance (flipFamily boolEqObs negIso squareAdj)).GlobalExists := by
  have hobsXor : (gaugeHolonomyInstance xorParallelFamily).ObstructionWitness :=
    ⟨(), fun q => ⟨xorNegArrowWalk, by
      rw [← walkWPath_mapPair xorNegArrowWalk q, walkIso_xorNegArrowWalk]
      exact xorNegPath_moves_pair q⟩⟩
  have hobsSq : (gaugeHolonomyInstance (flipFamily boolEqObs negIso squareAdj)).ObstructionWitness :=
    ⟨.c01, fun q => ⟨squareWalk boolEqObs negIso, by
      rw [squareWalk_transport boolEqObs negIso q]
      exact negIso_moves q⟩⟩
  exact ⟨fun _ => ⟨⟨(false, true), fun hh => Bool.noConfusion hh⟩⟩,
         ⟨hobsXor⟩,
         LocalGlobalSystem.no_global_of_obstruction _ hobsXor,
         fun _ => ⟨boolPair⟩,
         ⟨hobsSq⟩,
         LocalGlobalSystem.no_global_of_obstruction _ hobsSq⟩

/-! ## 5. Constructive discharge of `OWE-33`: closure obstruction equivalence -/

theorem loopFixed_iff_freeClosure (D : HFamily) (a : D.Obj)
    (q : NonZeroPair (D.obs a)) :
    LoopFixed D a q ↔ LoopFixed (freeClosure D) a q := by
  constructor
  · intro hfix W
    have hex : ∃ w : Walk D a a, ∀ p, w.transport p = W.transport p :=
      (freeClosure_natural_and_loops (D := D)).2 a W.transport |>.mpr ⟨W, fun _ => rfl⟩
    obtain ⟨w, hw⟩ := hex
    exact (hw q).symm.trans (hfix w)
  · intro hfix w
    have hex : ∃ W : Walk (freeClosure D) a a, ∀ p, W.transport p = w.transport p := by
      obtain ⟨W, hW⟩ := (freeClosure_natural_and_loops (D := D)).2 a w.transport |>.mp ⟨w, fun _ => rfl⟩
      exact ⟨W, hW⟩
    obtain ⟨W, hW⟩ := hex
    exact (hW q).symm.trans (hfix W)

theorem loopFixed_iff_relatedClosure (D : HFamily) (E : Equations D)
    (sound : RespectsEquations E) (a : D.Obj) (q : NonZeroPair (D.obs a)) :
    LoopFixed D a q ↔ LoopFixed (relatedClosure D E sound) a q := by
  constructor
  · intro hfix W
    obtain ⟨w, hw⟩ :=
      (relatedClosure_closed_walk_actions_iff D E sound a W.transport).mpr ⟨W, fun _ => rfl⟩
    exact (hw q).symm.trans (hfix w)
  · intro hfix w
    obtain ⟨W, hW⟩ :=
      (relatedClosure_closed_walk_actions_iff D E sound a w.transport).mp ⟨w, fun _ => rfl⟩
    exact (hW q).symm.trans (hfix W)

theorem localLoopPairs_iff_closures (D : HFamily) (E : Equations D)
    (sound : RespectsEquations E) :
    (LocalLoopPairs D ↔ LocalLoopPairs (freeClosure D)) ∧
    (LocalLoopPairs D ↔ LocalLoopPairs (relatedClosure D E sound)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, fun a => (loopFixed_iff_freeClosure D a (p a)).mp (hp a)⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, fun a => (loopFixed_iff_freeClosure D a (p a)).mpr (hp a)⟩
  · constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, fun a => (loopFixed_iff_relatedClosure D E sound a (p a)).mp (hp a)⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, fun a => (loopFixed_iff_relatedClosure D E sound a (p a)).mpr (hp a)⟩

/-- `OWE-33` (`obstruction_witness_under_closure_terms` -> `DISCHARGED_BY DER-14502`):
in `S0_lean_core_host`, root loop-obstruction witness inhabitation and global natural-section
existence are constructively equivalent across `D`, `freeClosure D`, and `relatedClosure D E sound`. -/
theorem owe33_closure_obstruction_iff (D : HFamily) (E : Equations D)
    (sound : RespectsEquations E) (a : D.Obj) :
    ((∀ q : NonZeroPair (D.obs a), ∃ w : Walk D a a, w.transport q ≠ q) ↔
      (∀ q : NonZeroPair ((freeClosure D).obs a), ∃ W : Walk (freeClosure D) a a, W.transport q ≠ q)) ∧
    ((∀ q : NonZeroPair (D.obs a), ∃ w : Walk D a a, w.transport q ≠ q) ↔
      (∀ q : NonZeroPair ((relatedClosure D E sound).obs a),
        ∃ W : Walk (relatedClosure D E sound) a a, W.transport q ≠ q)) ∧
    ((∃ s : HSec D, HIsNatural D s) ↔
      (∃ s : HSec (freeClosure D), HIsNatural (freeClosure D) s)) ∧
    ((∃ s : HSec D, HIsNatural D s) ↔
      (∃ s : HSec (relatedClosure D E sound), HIsNatural (relatedClosure D E sound) s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hobs q
      obtain ⟨w, hw⟩ := hobs q
      obtain ⟨W, hW⟩ :=
        (freeClosure_natural_and_loops (D := D)).2 a w.transport |>.mp ⟨w, fun _ => rfl⟩
      exact ⟨W, fun heq => hw ((hW q).symm.trans heq)⟩
    · intro hobs q
      obtain ⟨W, hW⟩ := hobs q
      obtain ⟨w, hw⟩ :=
        (freeClosure_natural_and_loops (D := D)).2 a W.transport |>.mpr ⟨W, fun _ => rfl⟩
      exact ⟨w, fun heq => hW ((hw q).symm.trans heq)⟩
  · constructor
    · intro hobs q
      obtain ⟨w, hw⟩ := hobs q
      obtain ⟨W, hW⟩ :=
        (relatedClosure_closed_walk_actions_iff D E sound a w.transport).mp ⟨w, fun _ => rfl⟩
      exact ⟨W, fun heq => hw ((hW q).symm.trans heq)⟩
    · intro hobs q
      obtain ⟨W, hW⟩ := hobs q
      obtain ⟨w, hw⟩ :=
        (relatedClosure_closed_walk_actions_iff D E sound a W.transport).mpr ⟨W, fun _ => rfl⟩
      exact ⟨w, fun heq => hW ((hw q).symm.trans heq)⟩
  · exact ⟨fun ⟨s, hs⟩ => ⟨s, (heterogeneous_closure_naturality D s).mp hs⟩,
           fun ⟨s, hs⟩ => ⟨s, (heterogeneous_closure_naturality D s).mpr hs⟩⟩
  · exact ⟨fun ⟨s, hs⟩ => ⟨s, (related_closure_naturality D E sound s).mp hs⟩,
           fun ⟨s, hs⟩ => ⟨s, (related_closure_naturality D E sound s).mpr hs⟩⟩

/-! ## 6. Constructive routed gluing vs `OWE-28` (`SignPropFamily` priced at `WLEM`) -/

/-- Explicit component representatives and routes for `D : HFamily`. -/
structure ComponentRoutes (D : HFamily) where
  Comp : Type
  rep : Comp → D.Obj
  compOf : D.Obj → Comp
  rightInv : ∀ c : Comp, compOf (rep c) = c
  route : ∀ a : D.Obj, Walk D (rep (compOf a)) a
  sameComp : ∀ {a b : D.Obj}, D.Hom a b → compOf a = compOf b

/-- With supplied `ComponentRoutes D`, `LocalLoopPairs D` glues constructively to a natural section
in `S0_lean_core_host` without `WLEM`. -/
theorem routed_gluing_constructive (D : HFamily) (R : ComponentRoutes D)
    (hloc : LocalLoopPairs D) :
    ∃ s : HSec D, HIsNatural D s := by
  obtain ⟨p, hp⟩ := hloc
  obtain ⟨s, hs, _, _⟩ :=
    (component_values_iff_unique_section (D := D) R.rep R.compOf R.rightInv R.route R.sameComp
      (fun c => p (R.rep c))).mp (fun c => hp (R.rep c))
  exact ⟨s, hs⟩

/-- Public sign-tagged arrow witness between `false` and `true` indexed by `p : Prop`. -/
inductive SignWitness (p : Prop) : Type where
  | agree : p → SignWitness p
  | disagree : (¬ p) → SignWitness p

def signWitnessIso {p : Prop} : SignWitness p → PresIso boolEqObs boolEqObs
  | .agree _ => PresIso.refl boolEqObs
  | .disagree _ => negIso

theorem signWitnessIso_eq {p : Prop} (u v : SignWitness p) :
    signWitnessIso u = signWitnessIso v := by
  cases u with
  | agree hp =>
      cases v with
      | agree _ => rfl
      | disagree hnp => exact (hnp hp).elim
  | disagree hnp =>
      cases v with
      | agree hp => exact (hnp hp).elim
      | disagree _ => rfl

/-- Public two-object proposition-indexed family pricing `OWE-28` at `WLEM`. -/
abbrev SignPropFamily (p : Prop) : HFamily where
  Obj := Bool
  car _ := Bool
  res _ := Bool
  obs _ := boolEqObs
  Hom
    | false, true => SignWitness p
    | _, _ => Empty
  iso
    | false, true, h => signWitnessIso h
    | false, false, h => h.elim
    | true, false, h => h.elim
    | true, true, h => h.elim

def signHomExtract {p : Prop} {a b : Bool} : (SignPropFamily p).Hom a b → SignWitness p :=
  match a, b with
  | false, true => id
  | false, false => Empty.elim
  | true, false => Empty.elim
  | true, true => Empty.elim

def signBasedSection {p : Prop} (root : Bool) (h : SignWitness p) : HSec (SignPropFamily p)
  | false => cond root ((signWitnessIso h).symm.mapPair boolPair) boolPair
  | true => cond root boolPair ((signWitnessIso h).mapPair boolPair)

theorem signBasedSection_at {p : Prop} (root : Bool) (h : SignWitness p) :
    signBasedSection root h root = boolPair := by
  cases root <;> rfl

theorem signBasedSection_natural {p : Prop} (root : Bool) (h : SignWitness p) :
    HIsNatural (SignPropFamily p) (signBasedSection root h) := by
  intro a b g
  cases a <;> cases b
  · exact g.elim
  · change (signWitnessIso g).mapPair (signBasedSection root h false) = signBasedSection root h true
    rw [signWitnessIso_eq g h]
    cases root
    · rfl
    · exact mapPair_symm_right (signWitnessIso h) boolPair
  · exact g.elim
  · exact g.elim

theorem signLoop_fixes_boolPair_aux {p : Prop} :
    ∀ {a b : Bool} (w : Walk (SignPropFamily p) a b),
      a = b → w.transport boolPair = boolPair
  | _, _, .nil _, _ => rfl
  | a, _, .fwd g tail, rfl => by
      have hnat := signBasedSection_natural a (signHomExtract g)
      have holds := transport_of_natural hnat (.fwd g tail)
      rwa [signBasedSection_at] at holds
  | a, _, .bwd g tail, rfl => by
      have hnat := signBasedSection_natural a (signHomExtract g)
      have holds := transport_of_natural hnat (.bwd g tail)
      rwa [signBasedSection_at] at holds

theorem signLoop_fixes_boolPair {p : Prop} {a : Bool}
    (w : Walk (SignPropFamily p) a a) : w.transport boolPair = boolPair :=
  signLoop_fixes_boolPair_aux w rfl

/-- Every `SignPropFamily p` satisfies `LocalLoopPairs` constructively in `S0_lean_core_host`. -/
theorem signPropFamily_localLoopPairs (p : Prop) :
    LocalLoopPairs (SignPropFamily p) :=
  ⟨fun _ => boolPair, fun _ w => signLoop_fixes_boolPair w⟩

/-- Guard A witness: on `SignPropFamily p`, the loop-movement `ObstructionWitness` of
`gaugeHolonomyInstance` is always uninhabited, so unrouted completeness cannot hold without `WLEM`. -/
theorem signPropFamily_loopObstruction_empty (p : Prop) :
    ¬ Nonempty (gaugeHolonomyInstance (SignPropFamily p)).ObstructionWitness := by
  rintro ⟨⟨a, hmove⟩⟩
  exact (hmove boolPair).property (signLoop_fixes_boolPair (hmove boolPair).val)

/-- Exact logical price of `OWE-28` (`holonomy_root_choice_terms` -> `PRICED` by `WLEM` / `DER-14502`):
unrouted natural-section gluing on `SignPropFamily` holds for all `p : Prop` if and only if weak
excluded middle `∀ p : Prop, ¬ p ∨ ¬¬ p` holds. -/
theorem unrestrictedGluing_on_signFamilies_iff_wlem :
    (∀ p : Prop, LocalLoopPairs (SignPropFamily p) →
      ∃ s : HSec (SignPropFamily p), HIsNatural (SignPropFamily p) s) ↔
    (∀ p : Prop, ¬ p ∨ ¬¬ p) := by
  constructor
  · intro hglue p
    obtain ⟨s, hs⟩ := hglue p (signPropFamily_localLoopPairs p)
    by_cases heq : (s false).val.1 = (s true).val.1
    · right
      intro hnp
      have he := congrArg (fun v : NonZeroPair boolEqObs => v.val.1)
        (hs false true (SignWitness.disagree hnp))
      change (!(s false).val.1) = (s true).val.1 at he
      rw [← heq] at he
      exact (show ∀ b : Bool, (!b) ≠ b from by decide) (s false).val.1 he
    · left
      intro hp
      have he := congrArg (fun v : NonZeroPair boolEqObs => v.val.1)
        (hs false true (SignWitness.agree hp))
      exact heq he
  · intro hwlem p _
    rcases hwlem p with hnp | hnnp
    · refine ⟨fun b => cond b (negIso.mapPair boolPair) boolPair, ?_⟩
      intro a b g
      cases a <;> cases b
      · exact g.elim
      · cases g with
        | agree hp => exact (hnp hp).elim
        | disagree _ => rfl
      · exact g.elim
      · exact g.elim
    · refine ⟨fun _ => boolPair, ?_⟩
      intro a b g
      cases a <;> cases b
      · exact g.elim
      · cases g with
        | agree _ => exact mapPair_refl boolEqObs boolPair
        | disagree hnp => exact (hnnp hnp).elim
      · exact g.elim
      · exact g.elim

/-- Unrestricted gluing across all `HFamily` instances entails `WLEM` (`DER-361` + `SignPropFamily`). -/
theorem owe28_unrestrictedGluing_implies_wlem (h : UnrestrictedGluing) :
    ∀ p : Prop, ¬ p ∨ ¬¬ p :=
  unrestricted_gluing_implies_weak_excluded_middle h

/-! ## 7. Finite Heyting truth-value separation (`Fork5` vs `<= 4` controls) -/

/-- Five upsets of the 3-world Kripke fork `r <= l`, `r <= t`:
`0 = ∅`, `1 = {l}`, `2 = {t}`, `3 = {l, t}`, `4 = {r, l, t}` (top). -/
def fork5Meet (a b : Fin 5) : Fin 5 :=
  match a.val, b.val with
  | 0, _ | _, 0 => 0
  | 4, _ => b
  | _, 4 => a
  | 1, 1 | 1, 3 | 3, 1 => 1
  | 2, 2 | 2, 3 | 3, 2 => 2
  | 3, 3 => 3
  | _, _ => 0

def fork5Join (a b : Fin 5) : Fin 5 :=
  match a.val, b.val with
  | 4, _ | _, 4 => 4
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 1
  | 2, 2 => 2
  | _, _ => 3

/-- Heyting pseudocomplement `¬u := u => 0` in `Fork5`. -/
def fork5Neg (a : Fin 5) : Fin 5 :=
  match a.val with
  | 0 => 4
  | 1 => 2
  | 2 => 1
  | _ => 0

def fork5Wlem (a : Fin 5) : Fin 5 :=
  fork5Join (fork5Neg a) (fork5Neg (fork5Neg a))

/-- Heyting pseudocomplement `¬u` in the 3-element chain `{0 < 1 < 2}`. -/
def chain3Neg (a : Fin 3) : Fin 3 :=
  if a.val = 0 then 2 else 0

def chain3Join (a b : Fin 3) : Fin 3 :=
  if a.val ≤ b.val then b else a

/-- Sharp finite Heyting witness: on the 3-chain `{0 < 1 < 2}`, `¬a ∨ ¬¬a = 2` (top) for all `a`,
whereas in the 5-element Kripke fork algebra `Fork5`, at `p = {l}` (`1 : Fin 5`), `¬p = {t}` (`2`),
`¬¬p = {l}` (`1`), and `¬p ∨ ¬¬p = {l, t}` (`3 ≠ 4`), failing to reach top `4`. -/
theorem fork5_heyting_wlem_separation :
    (finAllZ2 3 (fun a => chain3Join (chain3Neg a) (chain3Neg (chain3Neg a)) == 2) = true) ∧
    fork5Neg 1 = 2 ∧
    fork5Neg (fork5Neg 1) = 1 ∧
    fork5Wlem 1 = 3 ∧
    fork5Wlem 1 ≠ 4 := by
  exact ⟨rfl, rfl, rfl, rfl, by decide⟩

end WitnessedDifference.LocalGlobalObstructionSchema

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean`
- sha256: `805cf5d593b48856b21d3bd91adcd58298e0f8d2cdfc6658fe1b6e215257539e`
- words: 9140

```lean
import WitnessedDifference.FiniteHermitianization
import WitnessedDifference.CayleyMengerSchlafli
import WitnessedDifference.FiniteGravityObstructions
import WitnessedDifference.NonabelianCurvatureShadow

/-!
# MetricInducedReggeHolonomy: Metric-Induced Regge Connection & Interferometer Holonomy (`SD-08D`)

Constructive Lean 4.33.0 core module over `WitnessedDifference.FiniteHermitianization.Q`
(zero Mathlib, zero `Classical.choice`, axioms strictly within `{propext, Quot.sound}`).

Narrows open bridge `SD-08D` while keeping `SD-08C` (`OWE-10706`) open:
instead of stipulating an `S3` connection `conn` and recombination phase `recombPhase`,
`MetricSimplexArmLoop` induces exact `SO(4, Q)` parallel transport links directly from
Euclidean 4-simplex squared edge lengths (`SqTable 4` via `CayleyMengerSchlafli.gramMat`
and Schur normal projection) and induces `PhaseMu4` from `properTimeDiff * clockRate`.

Main components:
1. `HingePlane` and `So4Q` (`4 x 4` special orthogonal matrices over `Q` via `Mat 4`),
   `planeRot` for any rational Pythagorean `(c, s)` with `c * c + s * s = 1`, trace
   conjugation invariance under all `VertexFrameGauge`, and `<e_2 | R | e_2>` invariance
   under `e_2`-stabilizing gauges.
2. `MetricHingeSector`: 4-simplex `SqTable 4`, Schur normal Gram entries `(aa, bb, ab)` from
   `gramMat T`, and certified rational Pythagorean `(cosTheta, sinTheta)` with `sinTheta > 0`,
   `cosTheta^2 * (aa * bb) = ab^2`, `cosTheta^2 + sinTheta^2 = 1`.
3. `MetricHingeStar`: closed cycle of `MetricHingeSector`s on a `HingePlane`, inducing
   `inducedStarHolonomy : So4Q`.
4. `MetricSimplexArmLoop`: two closing timelike `LorentzArm`s, a multi-hinge star array
   (supporting non-commuting planes `plane12` and `plane23`), `clockRate : Int`,
   `inducedHolonomy`, `inducedPPlusNum4 : Q`, `bianchiResidual : Int`, and quotient
   `eraseMetricHinges : MetricSimplexArmLoop -> CoarseMetricView`.
5. Concrete witnesses `flatMetricLoop` and `curvedMetricLoop`, theorem
   `metric_induced_loop_sep`, and hostile-mimic negative theorems for dropping
   Pythagorean normal rotation, clock phase calibration, and hinge orientation gluing.

Terms used: `S0_lean_core_host`, `simplicial_metric_edge_terms`,
`lorentzian_interval_terms`, `pythagorean_normal_rotation_terms`,
`hinge_orientation_gluing_terms`, `clock_phase_calibration_terms`.
-/

set_option autoImplicit false

namespace WitnessedDifference.MetricInducedReggeHolonomy

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.CayleyMengerSchlafli

/-! ## 1. `HingePlane` and `So4Q` (`SO(4, Q)`) -/

inductive HingePlane where
  | plane01
  | plane12
  | plane23
  | plane02
  | plane03
  | plane13
  deriving DecidableEq, Repr

private def row4Of (a b c d : Q) (j : Fin 4) : Q :=
  if j = 0 then a else if j = 1 then b else if j = 2 then c else d

private def mat4OfRows
    (r00 r01 r02 r03
     r10 r11 r12 r13
     r20 r21 r22 r23
     r30 r31 r32 r33 : Q) : Mat 4 :=
  fun i j =>
    if i = 0 then row4Of r00 r01 r02 r03 j
    else if i = 1 then row4Of r10 r11 r12 r13 j
    else if i = 2 then row4Of r20 r21 r22 r23 j
    else row4Of r30 r31 r32 r33 j

private def det3Expr (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Q) : Q :=
  a00 * (a11 * a22 - a21 * a12) -
  a10 * (a01 * a22 - a21 * a02) +
  a20 * (a01 * a12 - a11 * a02)

theorem det_mat4 (M : Mat 4) :
    det M =
      M 0 0 * det3Expr (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
      M 1 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) +
      M 2 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 3 1) (M 3 2) (M 3 3) -
      M 3 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) := by
  rw [det_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
  rw [det_mat3, det_mat3, det_mat3, det_mat3]
  change 1 * M 0 0 * det3Expr (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) +
    ((-1) * M 1 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) +
     (1 * M 2 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 3 1) (M 3 2) (M 3 3) +
      (-1) * M 3 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3))) = _
  have hcomb : ∀ m0 d0 m1 d1 m2 d2 m3 d3 : Q,
      1 * m0 * d0 + ((-1) * m1 * d1 + (1 * m2 * d2 + (-1) * m3 * d3)) =
        m0 * d0 - m1 * d1 + m2 * d2 - m3 * d3 := by
    intro m0 d0 m1 d1 m2 d2 m3 d3
    rat_ring
  exact hcomb _ _ _ _ _ _ _ _

private theorem fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨_ + 4, hv⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right hv))

private theorem sumFin4_expand (f : Fin 4 → Q) :
    sumFin 4 f = f 0 + f 1 + f 2 + f 3 := by
  simp only [sumFin_succ, sumFin_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 1 + f 2 + f 3
  rat_ring

private theorem matId4_eq :
    matId 4 = mat4OfRows 1 0 0 0  0 1 0 0  0 0 1 0  0 0 0 1 := by
  funext i j
  revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matId, mat4OfRows, row4Of, Fin.isValue, Fin.reduceEq, ↓reduceIte]

def mat4DecEq (A B : Mat 4) : Decidable (A = B) :=
  if h : (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 0 3 = B 0 3) ∧
         (A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧ A 1 3 = B 1 3) ∧
         (A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 ∧ A 2 3 = B 2 3) ∧
         (A 3 0 = B 3 0 ∧ A 3 1 = B 3 1 ∧ A 3 2 = B 3 2 ∧ A 3 3 = B 3 3)
  then isTrue (by
    funext i j
    rcases h with ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
    revert j
    refine fin4_all (P := fun i => ∀ j : Fin 4, A i j = B i j) ?_ ?_ ?_ ?_ i
    · exact fin4_all h00 h01 h02 h03
    · exact fin4_all h10 h11 h12 h13
    · exact fin4_all h20 h21 h22 h23
    · exact fin4_all h30 h31 h32 h33)
  else isFalse (fun heq => h (by
    subst heq
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩))

theorem matTrans_trans {n : Nat} (A : Mat n) : matTrans (matTrans A) = A :=
  rfl

theorem matTrans_mul {n : Nat} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  dsimp [matTrans, matMul]
  apply sumFin_congr
  intro k
  exact Q.mul_comm (A j k) (B k i)

theorem matTrans_id (n : Nat) : matTrans (matId n) = matId n := by
  funext i j
  dsimp [matTrans, matId]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

def trace4 (M : Mat 4) : Q :=
  sumFin 4 (fun i => M i i)

theorem trace4_mul_comm (A B : Mat 4) : trace4 (matMul A B) = trace4 (matMul B A) := by
  dsimp [trace4, matMul]
  rw [sumFin_comm]
  apply sumFin_congr
  intro k
  apply sumFin_congr
  intro i
  exact Q.mul_comm (A i k) (B k i)

structure So4Q where
  m : Mat 4
  orthogLeft : matMul (matTrans m) m = matId 4
  orthogRight : matMul m (matTrans m) = matId 4
  det1 : det m = 1

theorem So4Q.ext {A B : So4Q} (h : A.m = B.m) : A = B := by
  cases A; cases B; simp only [So4Q.mk.injEq]; exact h

instance : DecidableEq So4Q := fun A B =>
  match mat4DecEq A.m B.m with
  | isTrue h => isTrue (So4Q.ext h)
  | isFalse h => isFalse (fun heq => h (congrArg So4Q.m heq))

def So4Q.id : So4Q where
  m := matId 4
  orthogLeft := by rw [matTrans_id, matMul_id_left]
  orthogRight := by rw [matTrans_id, matMul_id_left]
  det1 := by rw [det_mat4]; decide

def So4Q.mul (A B : So4Q) : So4Q where
  m := matMul A.m B.m
  orthogLeft := by
    rw [matTrans_mul, matMul_assoc, ← matMul_assoc (matTrans A.m) A.m B.m,
        A.orthogLeft, matMul_id_left, B.orthogLeft]
  orthogRight := by
    rw [matTrans_mul, matMul_assoc, ← matMul_assoc B.m (matTrans B.m) (matTrans A.m),
        B.orthogRight, matMul_id_left, A.orthogRight]
  det1 := by rw [det_mul, A.det1, B.det1, Q.one_mul]

def So4Q.transpose (A : So4Q) : So4Q where
  m := matTrans A.m
  orthogLeft := by rw [matTrans_trans, A.orthogRight]
  orthogRight := by rw [matTrans_trans, A.orthogLeft]
  det1 := by
    have hmul : det (matTrans A.m) * det A.m = 1 := by
      rw [← det_mul, A.orthogLeft]
      exact So4Q.id.det1
    rw [A.det1, Q.mul_one] at hmul
    exact hmul

def So4Q.comm (A B : So4Q) : So4Q :=
  So4Q.mul (So4Q.mul A B) (So4Q.mul A.transpose B.transpose)

def So4Q.conj (G R : So4Q) : So4Q :=
  So4Q.mul (So4Q.mul G R) G.transpose

theorem So4Q.mul_assoc (A B C : So4Q) :
    So4Q.mul (So4Q.mul A B) C = So4Q.mul A (So4Q.mul B C) :=
  So4Q.ext (matMul_assoc A.m B.m C.m)

theorem So4Q.id_mul (A : So4Q) : So4Q.mul So4Q.id A = A :=
  So4Q.ext (matMul_id_left A.m)

theorem So4Q.mul_id (A : So4Q) : So4Q.mul A So4Q.id = A :=
  So4Q.ext (matMul_id_right A.m)

theorem So4Q.trace_conj (G R : So4Q) :
    trace4 (So4Q.conj G R).m = trace4 R.m := by
  change trace4 (matMul (matMul G.m R.m) (matTrans G.m)) = trace4 R.m
  rw [trace4_mul_comm, ← matMul_assoc, G.orthogLeft, matMul_id_left]

theorem So4Q.conj_ne_id_of_ne_id (G R : So4Q) (hR : R ≠ So4Q.id) :
    So4Q.conj G R ≠ So4Q.id := by
  intro hEq
  apply hR
  apply So4Q.ext
  have hm := congrArg So4Q.m hEq
  change matMul (matMul G.m R.m) (matTrans G.m) = matId 4 at hm
  calc R.m
    _ = matMul (matId 4) (matMul R.m (matId 4)) := by rw [matMul_id_left, matMul_id_right]
    _ = matMul (matMul (matTrans G.m) G.m) (matMul R.m (matMul (matTrans G.m) G.m)) := by
          rw [G.orthogLeft]
    _ = matMul (matTrans G.m) (matMul (matMul (matMul G.m R.m) (matTrans G.m)) G.m) := by
          simp only [matMul_assoc]
    _ = matMul (matTrans G.m) (matMul (matId 4) G.m) := by rw [hm]
    _ = matId 4 := by rw [matMul_id_left, G.orthogLeft]

def stabilizesE2 (G : So4Q) : Prop :=
  G.m 2 0 = 0 ∧ G.m 2 1 = 0 ∧ G.m 2 2 = 1 ∧ G.m 2 3 = 0

theorem So4Q.e22_conj_of_stabilizesE2 (G R : So4Q) (hG : stabilizesE2 G) :
    (So4Q.conj G R).m 2 2 = R.m 2 2 := by
  rcases hG with ⟨h20, h21, h22, h23⟩
  change sumFin 4 (fun k => sumFin 4 (fun l => G.m 2 l * R.m l k) * G.m 2 k) = R.m 2 2
  simp only [sumFin4_expand, h20, h21, h22, h23]
  rat_ring

def planeRotMat (p : HingePlane) (c s : Q) : Mat 4 :=
  match p with
  | .plane01 => mat4OfRows c (-s) 0 0   s c 0 0   0 0 1 0   0 0 0 1
  | .plane12 => mat4OfRows 1 0 0 0   0 c (-s) 0   0 s c 0   0 0 0 1
  | .plane23 => mat4OfRows 1 0 0 0   0 1 0 0   0 0 c (-s)   0 0 s c
  | .plane02 => mat4OfRows c 0 (-s) 0   0 1 0 0   s 0 c 0   0 0 0 1
  | .plane03 => mat4OfRows c 0 0 (-s)   0 1 0 0   0 0 1 0   s 0 0 c
  | .plane13 => mat4OfRows 1 0 0 0   0 c 0 (-s)   0 0 1 0   0 s 0 c

private theorem q_zero_add (a : Q) : 0 + a = a := Q.zero_add a
private theorem q_add_zero (a : Q) : a + 0 = a := Q.add_zero a
private theorem q_zero_mul (a : Q) : 0 * a = 0 := Q.zero_mul a
private theorem q_mul_zero (a : Q) : a * 0 = 0 := Q.mul_zero a
private theorem q_one_mul (a : Q) : 1 * a = a := Q.one_mul a
private theorem q_mul_one (a : Q) : a * 1 = a := Q.mul_one a

private theorem q_cs_sq {c s : Q} (h : c * c + s * s = 1) : s * s + c * c = 1 := by
  rw [Q.add_comm]; exact h

private theorem q_neg_sq {c s : Q} (h : c * c + s * s = 1) : (-s) * (-s) + c * c = 1 := by
  have heq : (-s) * (-s) + c * c = c * c + s * s := by rat_ring
  rw [heq, h]

private theorem q_sq_neg {c s : Q} (h : c * c + s * s = 1) : c * c + (-s) * (-s) = 1 := by
  have heq : c * c + (-s) * (-s) = c * c + s * s := by rat_ring
  rw [heq, h]

private theorem q_cross_neg_r {c s : Q} : c * (-s) + s * c = 0 := by rat_ring
private theorem q_cross_neg_l {c s : Q} : (-s) * c + c * s = 0 := by rat_ring

local macro "q_simp_cell" : tactic =>
  `(tactic| (
    simp only [q_zero_mul, q_mul_zero, q_one_mul, q_mul_one, q_zero_add, q_add_zero]
    all_goals first
      | rfl
      | exact q_cross_neg_r
      | exact q_cross_neg_l
      | assumption
      | exact q_cs_sq (by assumption)
      | exact q_neg_sq (by assumption)
      | exact q_sq_neg (by assumption)
      | rat_ring))

private theorem planeRotMat_orthogLeft_01 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane01 c s)) (planeRotMat .plane01 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_12 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane12 c s)) (planeRotMat .plane12 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_23 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane23 c s)) (planeRotMat .plane23 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_02 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane02 c s)) (planeRotMat .plane02 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_03 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane03 c s)) (planeRotMat .plane03 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_13 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane13 c s)) (planeRotMat .plane13 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft (p : HingePlane) (c s : Q)
    (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat p c s)) (planeRotMat p c s) = matId 4 := by
  cases p with
  | plane01 => exact planeRotMat_orthogLeft_01 c s hcs
  | plane12 => exact planeRotMat_orthogLeft_12 c s hcs
  | plane23 => exact planeRotMat_orthogLeft_23 c s hcs
  | plane02 => exact planeRotMat_orthogLeft_02 c s hcs
  | plane03 => exact planeRotMat_orthogLeft_03 c s hcs
  | plane13 => exact planeRotMat_orthogLeft_13 c s hcs

private theorem planeRotMat_orthogRight_01 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane01 c s) (matTrans (planeRotMat .plane01 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_12 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane12 c s) (matTrans (planeRotMat .plane12 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_23 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane23 c s) (matTrans (planeRotMat .plane23 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_02 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane02 c s) (matTrans (planeRotMat .plane02 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_03 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane03 c s) (matTrans (planeRotMat .plane03 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_13 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane13 c s) (matTrans (planeRotMat .plane13 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight (p : HingePlane) (c s : Q)
    (hcs : c * c + s * s = 1) :
    matMul (planeRotMat p c s) (matTrans (planeRotMat p c s)) = matId 4 := by
  cases p with
  | plane01 => exact planeRotMat_orthogRight_01 c s hcs
  | plane12 => exact planeRotMat_orthogRight_12 c s hcs
  | plane23 => exact planeRotMat_orthogRight_23 c s hcs
  | plane02 => exact planeRotMat_orthogRight_02 c s hcs
  | plane03 => exact planeRotMat_orthogRight_03 c s hcs
  | plane13 => exact planeRotMat_orthogRight_13 c s hcs

private theorem planeRotMat_det1 (p : HingePlane) (c s : Q)
    (hcs : c * c + s * s = 1) :
    det (planeRotMat p c s) = 1 := by
  rw [det_mat4]
  apply Q.eq_of_sub_eq_zero
  rw [← hcs]
  cases p <;>
    simp only [planeRotMat, mat4OfRows, row4Of, det3Expr, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    rat_ring

def planeRot (p : HingePlane) (c s : Q) (hcs : c * c + s * s = 1) : So4Q where
  m := planeRotMat p c s
  orthogLeft := planeRotMat_orthogLeft p c s hcs
  orthogRight := planeRotMat_orthogRight p c s hcs
  det1 := planeRotMat_det1 p c s hcs

private theorem pyth_mul {c1 s1 c2 s2 : Q}
    (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    (c1 * c2 - s1 * s2) * (c1 * c2 - s1 * s2) +
      (s1 * c2 + c1 * s2) * (s1 * c2 + c1 * s2) = 1 := by
  have hid : (c1 * c2 - s1 * s2) * (c1 * c2 - s1 * s2) +
      (s1 * c2 + c1 * s2) * (s1 * c2 + c1 * s2) =
      (c1 * c1 + s1 * s1) * (c2 * c2 + s2 * s2) := by rat_ring
  rw [hid, h1, h2, Q.one_mul]

local macro "q_simp_mul_cell" : tactic =>
  `(tactic| (
    simp only [q_zero_mul, q_mul_zero, q_one_mul, q_mul_one, q_zero_add, q_add_zero]
    all_goals first
      | rfl
      | rat_ring))

private theorem planeRot_mul_01 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane01 c1 s1 h1) (planeRot .plane01 c2 s2 h2) =
      planeRot .plane01 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_12 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane12 c1 s1 h1) (planeRot .plane12 c2 s2 h2) =
      planeRot .plane12 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_23 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane23 c1 s1 h1) (planeRot .plane23 c2 s2 h2) =
      planeRot .plane23 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_02 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane02 c1 s1 h1) (planeRot .plane02 c2 s2 h2) =
      planeRot .plane02 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_03 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane03 c1 s1 h1) (planeRot .plane03 c2 s2 h2) =
      planeRot .plane03 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_13 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane13 c1 s1 h1) (planeRot .plane13 c2 s2 h2) =
      planeRot .plane13 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

theorem planeRot_mul (p : HingePlane) (c1 s1 c2 s2 : Q)
    (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot p c1 s1 h1) (planeRot p c2 s2 h2) =
      planeRot p (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  cases p with
  | plane01 => exact planeRot_mul_01 c1 s1 c2 s2 h1 h2
  | plane12 => exact planeRot_mul_12 c1 s1 c2 s2 h1 h2
  | plane23 => exact planeRot_mul_23 c1 s1 c2 s2 h1 h2
  | plane02 => exact planeRot_mul_02 c1 s1 c2 s2 h1 h2
  | plane03 => exact planeRot_mul_03 c1 s1 c2 s2 h1 h2
  | plane13 => exact planeRot_mul_13 c1 s1 c2 s2 h1 h2

theorem planeRot_1_0 (p : HingePlane) (h : (1 : Q) * 1 + 0 * 0 = 1) :
    planeRot p 1 0 h = So4Q.id := by
  apply So4Q.ext
  change planeRotMat p 1 0 = matId 4
  rw [matId4_eq]
  funext i j
  cases p <;> revert i j <;>
    refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
      dsimp [planeRotMat, mat4OfRows, row4Of] <;> decide

/-! ## 2. `MetricHingeSector` from 4-Simplex Squared Edge Lengths (`SqTable 4`) -/

/-- Schur-complement normal `2 x 2` Gram entry at `(i, j)` across tangent hinge `[0, 1, 2]`. -/
def schurNormalEntry (T : SqTable 4) (i j : Fin 2) : Q :=
  let G := gramMat T
  let g00 := G 0 0
  let g01 := G 0 1
  let g11 := G 1 1
  let detT := g00 * g11 - g01 * g01
  let r : Fin 4 := if i = 0 then 2 else 3
  let c : Fin 4 := if j = 0 then 2 else 3
  let ur := G 0 r
  let vr := G 1 r
  let uc := G 0 c
  let vc := G 1 c
  G r c - (ur * (uc * g11 - vc * g01) + vr * (g00 * vc - g01 * uc)) / detT

/-- Validated 4-simplex hinge sector with Schur normal Gram `(aa, bb, ab)` and certified
rational Pythagorean rotation `(cosTheta, sinTheta)`. -/
structure MetricHingeSector where
  sqTable : SqTable 4
  cosTheta : Q
  sinTheta : Q
  g00Pos : 0 < gramMat sqTable 0 0
  tangentPos : 0 < gramMat sqTable 0 0 * gramMat sqTable 1 1 -
                   gramMat sqTable 0 1 * gramMat sqTable 0 1
  gramDetPos : 0 < det (gramMat sqTable)
  aaPos : 0 < schurNormalEntry sqTable 0 0
  bbPos : 0 < schurNormalEntry sqTable 1 1
  normalDiscPos : 0 < schurNormalEntry sqTable 0 0 * schurNormalEntry sqTable 1 1 -
                      schurNormalEntry sqTable 0 1 * schurNormalEntry sqTable 0 1
  sinPos : 0 < sinTheta
  cosSqMatch : cosTheta * cosTheta * (schurNormalEntry sqTable 0 0 * schurNormalEntry sqTable 1 1) =
               schurNormalEntry sqTable 0 1 * schurNormalEntry sqTable 0 1
  cosSignMatch : 0 ≤ schurNormalEntry sqTable 0 1 * cosTheta
  pyth : cosTheta * cosTheta + sinTheta * sinTheta = 1

private theorem pyth_neg_sin {c s : Q} (h : c * c + s * s = 1) :
    c * c + (-s) * (-s) = 1 := by
  calc c * c + (-s) * (-s)
    _ = c * c + s * s := by rat_ring
    _ = 1 := h

def MetricHingeSector.linkSo4 (sec : MetricHingeSector) (plane : HingePlane) : So4Q :=
  planeRot plane sec.cosTheta (-sec.sinTheta) (pyth_neg_sin sec.pyth)

private def orderedNormalEdge (l03 l04 l34 : Q) : Nat → Nat → Q
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => l03
  | 0, 4 => l04
  | 1, 2 => 2
  | 1, 3 => 1 + l03
  | 1, 4 => 1 + l04
  | 2, 3 => 1 + l03
  | 2, 4 => 1 + l04
  | 3, 4 => l34
  | _, _ => 0

/-- Constructive 4-simplex `SqTable 4` with orthonormal tangent hinge `(0, e_0, e_1)` and
normal vertices `(v_3, v_4)` in the orthogonal 2-plane (`|v_3|^2 = l03, |v_4|^2 = l04, |v_3 - v_4|^2 = l34`). -/
def normalSectorSqTable (l03 l04 l34 : Q) : SqTable 4 where
  s i j :=
    if i = j then 0
    else if i.val < j.val then orderedNormalEdge l03 l04 l34 i.val j.val
    else orderedNormalEdge l03 l04 l34 j.val i.val
  symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases h : i.val < j.val
      · have hnot : ¬ j.val < i.val := by omega
        simp [hij, hji, h, hnot]
      · have hj : j.val < i.val := by omega
        simp [hij, hji, h, hj]
  diag i := by simp

def flatSectorSqTable : SqTable 4 := normalSectorSqTable 1 1 2

/-- Symmetric gluable `(3/5, 4/5)` Euclidean 4-simplex sector (`l03 = 1, l04 = 1, l34 = 4/5`):
both incoming and outgoing shared tetrahedral faces have identical squared edge lengths `(1, 1, 2, 1, 2, 2)`. -/
def curved345SectorSqTable : SqTable 4 := normalSectorSqTable 1 1 (4 / 5)

/-- Asymmetric `(3/5, 4/5)` sector (`(1, 25)`): short incoming face `(1,1,2,1,2,2)`,
long outgoing face `(1,1,2,25,26,26)`. Requires alternating pairing to glue cleanly. -/
def asym345InOutSqTable : SqTable 4 := normalSectorSqTable 1 25 20

def asym345OutInSqTable : SqTable 4 := normalSectorSqTable 25 1 20

def uncertifiedSectorSqTable : SqTable 4 := normalSectorSqTable 1 1 1

def nonEuclideanSectorSqTable : SqTable 4 := normalSectorSqTable 1 1 5

def flatRightSector : MetricHingeSector where
  sqTable := flatSectorSqTable
  cosTheta := 0
  sinTheta := 1
  g00Pos := by decide
  tangentPos := by decide
  gramDetPos := by rw [det_mat4]; decide
  aaPos := by decide
  bbPos := by decide
  normalDiscPos := by decide
  sinPos := by decide
  cosSqMatch := by decide
  cosSignMatch := by decide
  pyth := by decide

def curved345Sector : MetricHingeSector where
  sqTable := curved345SectorSqTable
  cosTheta := 3 / 5
  sinTheta := 4 / 5
  g00Pos := by decide
  tangentPos := by decide
  gramDetPos := by rw [det_mat4]; decide
  aaPos := by decide
  bbPos := by decide
  normalDiscPos := by decide
  sinPos := by decide
  cosSqMatch := by decide
  cosSignMatch := by decide
  pyth := by decide

def asym345SectorInOut : MetricHingeSector where
  sqTable := asym345InOutSqTable
  cosTheta := 3 / 5
  sinTheta := 4 / 5
  g00Pos := by decide
  tangentPos := by decide
  gramDetPos := by rw [det_mat4]; decide
  aaPos := by decide
  bbPos := by decide
  normalDiscPos := by decide
  sinPos := by decide
  cosSqMatch := by decide
  cosSignMatch := by decide
  pyth := by decide

def asym345SectorOutIn : MetricHingeSector where
  sqTable := asym345OutInSqTable
  cosTheta := 3 / 5
  sinTheta := 4 / 5
  g00Pos := by decide
  tangentPos := by decide
  gramDetPos := by rw [det_mat4]; decide
  aaPos := by decide
  bbPos := by decide
  normalDiscPos := by decide
  sinPos := by decide
  cosSqMatch := by decide
  cosSignMatch := by decide
  pyth := by decide

theorem concrete_sectors_schur_values :
    schurNormalEntry flatSectorSqTable 0 0 = 1 ∧
    schurNormalEntry flatSectorSqTable 1 1 = 1 ∧
    schurNormalEntry flatSectorSqTable 0 1 = 0 ∧
    schurNormalEntry curved345SectorSqTable 0 0 = 1 ∧
    schurNormalEntry curved345SectorSqTable 1 1 = 1 ∧
    schurNormalEntry curved345SectorSqTable 0 1 = 3 / 5 ∧
    schurNormalEntry asym345InOutSqTable 0 0 = 1 ∧
    schurNormalEntry asym345InOutSqTable 1 1 = 25 ∧
    schurNormalEntry asym345InOutSqTable 0 1 = 3 := by
  decide

/-! ## 3. Shared-Face Metric Compatibility & `MetricHingeStar` -/

/-- Squared edge-length tuple of the incoming shared tetrahedron `(0, 1, 2, 3)`. -/
def inTetMetric (T : SqTable 4) : Q × Q × Q × Q × Q × Q :=
  (T.s 0 1, T.s 0 2, T.s 1 2, T.s 0 3, T.s 1 3, T.s 2 3)

/-- Squared edge-length tuple of the outgoing shared tetrahedron `(0, 1, 2, 4)`. -/
def outTetMetric (T : SqTable 4) : Q × Q × Q × Q × Q × Q :=
  (T.s 0 1, T.s 0 2, T.s 1 2, T.s 0 4, T.s 1 4, T.s 2 4)

private def adjGluedAux (firstIn : Q × Q × Q × Q × Q × Q) : List MetricHingeSector → Bool
  | [] => false
  | [last] => decide (outTetMetric last.sqTable = firstIn)
  | s1 :: s2 :: rest =>
      decide (outTetMetric s1.sqTable = inTetMetric s2.sqTable) &&
      adjGluedAux firstIn (s2 :: rest)

/-- Cyclic shared-face tetrahedral metric compatibility around a hinge star (`≥ 3` sectors
with adjacent `(0,1,2,4)` / `(0,1,2,3)` shared-face squared edge tuples matching). -/
def sectorsMetricCompatibleB (secs : List MetricHingeSector) : Bool :=
  decide (3 ≤ secs.length) &&
  match secs with
  | [] => false
  | first :: _ => adjGluedAux (inTetMetric first.sqTable) secs

private def adjMismatchCount (firstIn : Q × Q × Q × Q × Q × Q) : List MetricHingeSector → Nat
  | [] => 1
  | [last] => if decide (outTetMetric last.sqTable = firstIn) then 0 else 1
  | s1 :: s2 :: rest =>
      (if decide (outTetMetric s1.sqTable = inTetMetric s2.sqTable) then 0 else 1) +
      adjMismatchCount firstIn (s2 :: rest)

def sectorListFaceResidual (secs : List MetricHingeSector) : Int :=
  if secs.length < 3 then 1
  else
    match secs with
    | [] => 1
    | first :: _ => Int.ofNat (adjMismatchCount (inTetMetric first.sqTable) secs)

structure MetricHingeStar where
  plane : HingePlane
  sectors : List MetricHingeSector
  minThree : 3 ≤ sectors.length
  glued : sectorsMetricCompatibleB sectors = true

def inducedStarHolonomy (star : MetricHingeStar) : So4Q :=
  star.sectors.foldl (fun acc sec => So4Q.mul (sec.linkSo4 star.plane) acc) So4Q.id

def MetricHingeStar.sectorCycleResidual (star : MetricHingeStar) : Int :=
  sectorListFaceResidual star.sectors

def flatFourSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [flatRightSector, flatRightSector, flatRightSector, flatRightSector]
  minThree := by decide
  glued := by decide

def flatThreeSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [flatRightSector, flatRightSector, flatRightSector]
  minThree := by decide
  glued := by decide

def curvedFourSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [curved345Sector, curved345Sector, curved345Sector, curved345Sector]
  minThree := by decide
  glued := by decide

def curvedFiveSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [curved345Sector, curved345Sector, curved345Sector, curved345Sector, curved345Sector]
  minThree := by decide
  glued := by decide

def curvedAlternatingFourSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [asym345SectorInOut, asym345SectorOutIn, asym345SectorInOut, asym345SectorOutIn]
  minThree := by decide
  glued := by decide

def ungluableFiveAsymSectors : List MetricHingeSector :=
  [asym345SectorInOut, asym345SectorInOut, asym345SectorInOut, asym345SectorInOut, asym345SectorInOut]

/-- Five copies of the asymmetric `(1, 25, 20)` sector have unequal short/long tetrahedral faces
and fail `sectorsMetricCompatibleB` across all `32 = 2^5` cyclic orientation assignments, whereas
the four-sector alternating ring `(1, 25)`–`(25, 1)` glues compatibly. -/
theorem ungluable_five_asymmetric_sectors_rejected :
    sectorsMetricCompatibleB ungluableFiveAsymSectors = false ∧
    0 < sectorListFaceResidual ungluableFiveAsymSectors ∧
    sectorsMetricCompatibleB (curvedAlternatingFourSectorStar .plane12).sectors = true ∧
    ((List.range 32).filter fun mask =>
      let pick := fun k => if ((mask >>> k) &&& 1) == 1 then asym345SectorOutIn else asym345SectorInOut
      sectorsMetricCompatibleB [pick 0, pick 1, pick 2, pick 3, pick 4]).length = 0 := by
  decide

private theorem planeRot_congr {p : HingePlane} {c1 s1 c2 s2 : Q}
    (hc : c1 = c2) (hs : s1 = s2)
    (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    planeRot p c1 s1 h1 = planeRot p c2 s2 h2 := by
  subst hc; subst hs; rfl

theorem flatFourSectorStar_holonomy (p : HingePlane) :
    inducedStarHolonomy (flatFourSectorStar p) = So4Q.id := by
  dsimp [inducedStarHolonomy, flatFourSectorStar, List.foldl]
  rw [So4Q.mul_id]
  dsimp [MetricHingeSector.linkSo4, flatRightSector]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : (0 : Q) * 0 - (-1) * (-1) = -1)
                     (by decide : (-1 : Q) * 0 + 0 * (-1) = 0) _ (by decide)]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : (0 : Q) * (-1) - (-1) * 0 = 0)
                     (by decide : (-1 : Q) * (-1) + 0 * 0 = 1) _ (by decide)]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : (0 : Q) * 0 - (-1) * 1 = 1)
                     (by decide : (-1 : Q) * 0 + 0 * 1 = 0) _ (by decide)]
  exact planeRot_1_0 p _

theorem flatThreeSectorStar_holonomy (p : HingePlane) :
    inducedStarHolonomy (flatThreeSectorStar p) =
      planeRot p 0 1 (by decide) := by
  dsimp [inducedStarHolonomy, flatThreeSectorStar, List.foldl]
  rw [So4Q.mul_id]
  dsimp [MetricHingeSector.linkSo4, flatRightSector]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : (0 : Q) * 0 - (-1) * (-1) = -1)
                     (by decide : (-1 : Q) * 0 + 0 * (-1) = 0) _ (by decide)]
  rw [planeRot_mul]
  exact planeRot_congr (by decide : (0 : Q) * (-1) - (-1) * 0 = 0)
                       (by decide : (-1 : Q) * (-1) + 0 * 0 = 1) _ _

theorem curvedFourSectorStar_holonomy (p : HingePlane) :
    inducedStarHolonomy (curvedFourSectorStar p) =
      planeRot p (-527 / 625) (336 / 625) (by decide) := by
  dsimp [inducedStarHolonomy, curvedFourSectorStar, List.foldl]
  rw [So4Q.mul_id]
  dsimp [MetricHingeSector.linkSo4, curved345Sector]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : ((3 : Q) / 5) * (3 / 5) - (-(4 / 5)) * (-(4 / 5)) = -7 / 25)
                     (by decide : (-(4 / 5 : Q)) * (3 / 5) + (3 / 5) * (-(4 / 5)) = -24 / 25) _ (by decide)]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : ((3 : Q) / 5) * (-7 / 25) - (-(4 / 5)) * (-24 / 25) = -117 / 125)
                     (by decide : (-(4 / 5 : Q)) * (-7 / 25) + (3 / 5) * (-24 / 25) = -44 / 125) _ (by decide)]
  rw [planeRot_mul]
  exact planeRot_congr (by decide : ((3 : Q) / 5) * (-117 / 125) - (-(4 / 5)) * (-44 / 125) = -527 / 625)
                       (by decide : (-(4 / 5 : Q)) * (-117 / 125) + (3 / 5) * (-44 / 125) = 336 / 625) _ _

theorem curvedFiveSectorStar_holonomy (p : HingePlane) :
    inducedStarHolonomy (curvedFiveSectorStar p) =
      planeRot p (-237 / 3125) (3116 / 3125) (by decide) := by
  have h4 : inducedStarHolonomy (curvedFourSectorStar p) =
      planeRot p (-527 / 625) (336 / 625) (by decide) := curvedFourSectorStar_holonomy p
  change So4Q.mul (curved345Sector.linkSo4 p) (inducedStarHolonomy (curvedFourSectorStar p)) = _
  rw [h4]
  dsimp [MetricHingeSector.linkSo4, curved345Sector]
  rw [planeRot_mul]
  exact planeRot_congr
    (by decide : ((3 : Q) / 5) * (-527 / 625) - (-(4 / 5)) * (336 / 625) = -237 / 3125)
    (by decide : (-(4 / 5 : Q)) * (-527 / 625) + (3 / 5) * (336 / 625) = 3116 / 3125) _ _

private theorem planeRot_ne_id_of_c_ne_one (p : HingePlane) (c s : Q)
    (hcs : c * c + s * s = 1) (hc : c ≠ 1) :
    planeRot p c s hcs ≠ So4Q.id := by
  intro hEq
  apply hc
  cases p
  · exact congrArg (fun X => X.m 0 0) hEq
  · exact congrArg (fun X => X.m 1 1) hEq
  · exact congrArg (fun X => X.m 2 2) hEq
  · exact congrArg (fun X => X.m 0 0) hEq
  · exact congrArg (fun X => X.m 0 0) hEq
  · exact congrArg (fun X => X.m 1 1) hEq

private theorem curved_comm_13_entry (c s : Q) (h1 : c * c + s * s = 1) :
    (So4Q.comm (planeRot .plane12 c s h1) (planeRot .plane23 c s h1)).m 1 3 =
      s * s * (2 * c - c * c) := by
  let A := planeRot .plane12 c s h1
  let B := planeRot .plane23 c s h1
  have hab10 : (So4Q.mul A B).m 1 0 = 0 := by
    simp only [A, B, So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hab11 : (So4Q.mul A B).m 1 1 = c := by
    simp only [A, B, So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hab12 : (So4Q.mul A B).m 1 2 = (-s) * c := by
    simp only [A, B, So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hab13 : (So4Q.mul A B).m 1 3 = s * s := by
    simp only [A, B, So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hbt03 : (So4Q.mul A.transpose B.transpose).m 0 3 = 0 := by
    simp only [A, B, So4Q.mul, So4Q.transpose, planeRot, planeRotMat, mat4OfRows, row4Of, matMul,
      matTrans, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hbt13 : (So4Q.mul A.transpose B.transpose).m 1 3 = s * s := by
    simp only [A, B, So4Q.mul, So4Q.transpose, planeRot, planeRotMat, mat4OfRows, row4Of, matMul,
      matTrans, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hbt23 : (So4Q.mul A.transpose B.transpose).m 2 3 = c * s := by
    simp only [A, B, So4Q.mul, So4Q.transpose, planeRot, planeRotMat, mat4OfRows, row4Of, matMul,
      matTrans, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hbt33 : (So4Q.mul A.transpose B.transpose).m 3 3 = c := by
    simp only [A, B, So4Q.mul, So4Q.transpose, planeRot, planeRotMat, mat4OfRows, row4Of, matMul,
      matTrans, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  change sumFin 4 (fun k => (So4Q.mul A B).m 1 k * (So4Q.mul A.transpose B.transpose).m k 3) =
    s * s * (2 * c - c * c)
  rw [sumFin4_expand, hab10, hab11, hab12, hab13, hbt03, hbt13, hbt23, hbt33]
  rat_ring

theorem star_holonomy_examples :
    inducedStarHolonomy (flatFourSectorStar .plane12) = So4Q.id ∧
    inducedStarHolonomy (flatFourSectorStar .plane23) = So4Q.id ∧
    inducedStarHolonomy (flatThreeSectorStar .plane23) ≠ So4Q.id ∧
    inducedStarHolonomy (curvedFourSectorStar .plane12) ≠ So4Q.id ∧
    inducedStarHolonomy (curvedFourSectorStar .plane23) ≠ So4Q.id ∧
    inducedStarHolonomy (curvedFiveSectorStar .plane23) ≠ So4Q.id ∧
    So4Q.comm (inducedStarHolonomy (curvedFourSectorStar .plane12))
              (inducedStarHolonomy (curvedFourSectorStar .plane23)) ≠ So4Q.id := by
  refine ⟨flatFourSectorStar_holonomy .plane12, flatFourSectorStar_holonomy .plane23, ?_, ?_, ?_, ?_, ?_⟩
  · rw [flatThreeSectorStar_holonomy]; exact planeRot_ne_id_of_c_ne_one .plane23 0 1 _ (by decide)
  · rw [curvedFourSectorStar_holonomy]; exact planeRot_ne_id_of_c_ne_one .plane12 (-527/625) (336/625) _ (by decide)
  · rw [curvedFourSectorStar_holonomy]; exact planeRot_ne_id_of_c_ne_one .plane23 (-527/625) (336/625) _ (by decide)
  · rw [curvedFiveSectorStar_holonomy]; exact planeRot_ne_id_of_c_ne_one .plane23 (-237/3125) (3116/3125) _ (by decide)
  · rw [curvedFourSectorStar_holonomy, curvedFourSectorStar_holonomy]
    intro hEq
    have h13 := congrArg (fun X => X.m 1 3) hEq
    rw [curved_comm_13_entry] at h13
    have hid13 : So4Q.id.m 1 3 = 0 := rfl
    rw [hid13] at h13
    exact (by decide : (336 / 625 : Q) * (336 / 625) * (2 * (-527 / 625) - (-527 / 625) * (-527 / 625)) ≠ 0) h13

/-! ## 4. `LorentzArm`, `PhaseMu4`, `MetricSimplexArmLoop`, and `CoarseMetricView` -/

structure LorentzArm where
  dt : Int
  dx : Int
  dtau : Int
  deriving DecidableEq, Repr

def LorentzArm.validTimelike (a : LorentzArm) : Bool :=
  (a.dtau * a.dtau + a.dx * a.dx == a.dt * a.dt) && decide (0 < a.dtau) && decide (0 < a.dt)

inductive PhaseMu4 where
  | one
  | posI
  | negOne
  | negI
  deriving DecidableEq, Repr

def PhaseMu4.ofQuarterTurns (q : Int) : PhaseMu4 :=
  match q % 4 with
  | 0 => .one
  | 1 => .posI
  | 2 => .negOne
  | _ => .negI

def PhaseMu4.reQ : PhaseMu4 → Q
  | .one => 1
  | .posI => 0
  | .negOne => -1
  | .negI => 0

structure VertexFrameGauge where
  baseFrame : So4Q
  deriving DecidableEq

def VertexFrameGauge.one : VertexFrameGauge := ⟨So4Q.id⟩

structure MetricSimplexArmLoop where
  splitLeg : LorentzArm
  upperTravelLeg : LorentzArm
  holdLeg : LorentzArm
  lowerRecombLeg : LorentzArm
  stars : List MetricHingeStar
  starOrientations : List Int
  clockRate : Int
  outerEdgeWords : List (Int × Int × Int)
  assignedOverride : Option So4Q

def MetricSimplexArmLoop.armsValidB (M : MetricSimplexArmLoop) : Bool :=
  M.splitLeg.validTimelike && M.upperTravelLeg.validTimelike &&
  M.holdLeg.validTimelike && M.lowerRecombLeg.validTimelike

def MetricSimplexArmLoop.closesB (M : MetricSimplexArmLoop) : Bool :=
  (M.splitLeg.dt + M.upperTravelLeg.dt == M.holdLeg.dt + M.lowerRecombLeg.dt) &&
  (M.splitLeg.dx + M.upperTravelLeg.dx == M.holdLeg.dx + M.lowerRecombLeg.dx)

def MetricSimplexArmLoop.starsConsistentB (M : MetricSimplexArmLoop) : Bool :=
  decide (2 ≤ M.stars.length) &&
  (M.starOrientations.length == M.stars.length) &&
  M.starOrientations.all (fun o => o == 1) &&
  M.stars.all (fun st => sectorsMetricCompatibleB st.sectors)

def MetricSimplexArmLoop.validPyth (M : MetricSimplexArmLoop) : Prop :=
  M.armsValidB = true ∧
  M.closesB = true ∧
  M.starsConsistentB = true ∧
  0 < M.clockRate ∧
  M.assignedOverride = none

def MetricSimplexArmLoop.properTimeDiff (M : MetricSimplexArmLoop) : Int :=
  (M.splitLeg.dtau + M.upperTravelLeg.dtau) - (M.holdLeg.dtau + M.lowerRecombLeg.dtau)

def MetricSimplexArmLoop.recombPhase (M : MetricSimplexArmLoop) : PhaseMu4 :=
  PhaseMu4.ofQuarterTurns (M.properTimeDiff * M.clockRate)

def starListHolonomy (stars : List MetricHingeStar) (orientations : List Int) : So4Q :=
  (stars.zip orientations).foldl
    (fun acc (st, ori) =>
      let h := if ori == 1 then inducedStarHolonomy st else (inducedStarHolonomy st).transpose
      So4Q.mul h acc)
    So4Q.id

def inducedHolonomy (M : MetricSimplexArmLoop) : So4Q :=
  match M.assignedOverride with
  | some R => R
  | none => starListHolonomy M.stars M.starOrientations

def inducedPPlusNum4 (M : MetricSimplexArmLoop) : Q :=
  2 + 2 * M.recombPhase.reQ * (inducedHolonomy M).m 2 2

def regaugeHolonomy (M : MetricSimplexArmLoop) (g : VertexFrameGauge) : So4Q :=
  So4Q.conj g.baseFrame (inducedHolonomy M)

def MetricSimplexArmLoop.regauge (M : MetricSimplexArmLoop) (g : VertexFrameGauge) :
    MetricSimplexArmLoop :=
  { M with assignedOverride := some (regaugeHolonomy M g) }

def MetricSimplexArmLoop.bianchiResidual (M : MetricSimplexArmLoop) : Int :=
  let outerWord := M.outerEdgeWords.foldl (fun acc (u, v, sgn) => acc + sgn * (v - u)) 0
  let starWord := M.stars.foldl (fun acc st => acc + st.sectorCycleResidual) 0
  let orientWord :=
    (M.stars.zip M.starOrientations).foldl
      (fun acc (_, ori) => acc + (if ori == 1 then 0 else 1)) 0
  outerWord + starWord + orientWord

structure CoarseMetricView where
  splitSpan : Int × Int
  upperTravelSpan : Int × Int
  holdSpan : Int × Int
  lowerRecombSpan : Int × Int
  starPlanes : List HingePlane
  starSectorCounts : List Nat
  deriving DecidableEq, Repr

def eraseMetricHinges (M : MetricSimplexArmLoop) : CoarseMetricView where
  splitSpan := (M.splitLeg.dt, M.splitLeg.dx)
  upperTravelSpan := (M.upperTravelLeg.dt, M.upperTravelLeg.dx)
  holdSpan := (M.holdLeg.dt, M.holdLeg.dx)
  lowerRecombSpan := (M.lowerRecombLeg.dt, M.lowerRecombLeg.dx)
  starPlanes := M.stars.map (fun s => s.plane)
  starSectorCounts := M.stars.map (fun s => s.sectors.length)

/-! ## 5. Concrete `flatMetricLoop` and `curvedMetricLoop` Witnesses -/

private def canonicalOuterWords : List (Int × Int × Int) :=
  [(0, 1, 1), (1, 2, 1), (3, 2, -1), (0, 3, -1)]

def flatMetricLoop : MetricSimplexArmLoop where
  splitLeg := ⟨13, 5, 12⟩
  upperTravelLeg := ⟨13, -5, 12⟩
  holdLeg := ⟨13, 0, 13⟩
  lowerRecombLeg := ⟨13, 0, 13⟩
  stars := [flatFourSectorStar .plane12, flatFourSectorStar .plane23]
  starOrientations := [1, 1]
  clockRate := 2
  outerEdgeWords := canonicalOuterWords
  assignedOverride := none

def curvedMetricLoop : MetricSimplexArmLoop where
  splitLeg := ⟨13, 5, 12⟩
  upperTravelLeg := ⟨13, -5, 12⟩
  holdLeg := ⟨13, 0, 13⟩
  lowerRecombLeg := ⟨13, 0, 13⟩
  stars := [curvedFourSectorStar .plane12, curvedFourSectorStar .plane23]
  starOrientations := [1, 1]
  clockRate := 2
  outerEdgeWords := canonicalOuterWords
  assignedOverride := none

private theorem flatMetricLoop_holonomy :
    inducedHolonomy flatMetricLoop = So4Q.id := by
  dsimp [inducedHolonomy, flatMetricLoop, starListHolonomy, List.zip, List.foldl]
  rw [flatFourSectorStar_holonomy, flatFourSectorStar_holonomy, So4Q.mul_id, So4Q.id_mul]

private theorem curvedMetricLoop_holonomy_eq :
    inducedHolonomy curvedMetricLoop =
      So4Q.mul (planeRot .plane23 (-527 / 625) (336 / 625) (by decide))
               (planeRot .plane12 (-527 / 625) (336 / 625) (by decide)) := by
  dsimp [inducedHolonomy, curvedMetricLoop, starListHolonomy, List.zip, List.foldl]
  rw [curvedFourSectorStar_holonomy, curvedFourSectorStar_holonomy, So4Q.mul_id]

private theorem curvedMetricLoop_m22 :
    (inducedHolonomy curvedMetricLoop).m 2 2 = 277729 / 390625 := by
  rw [curvedMetricLoop_holonomy_eq]
  dsimp [So4Q.mul, planeRot, planeRotMat, mat4OfRows, matMul]
  simp only [sumFin4_expand]
  decide

private theorem curvedMetricLoop_holonomy_ne_id :
    inducedHolonomy curvedMetricLoop ≠ So4Q.id := by
  intro hEq
  have h22 := congrArg (fun X => X.m 2 2) hEq
  rw [curvedMetricLoop_m22] at h22
  have hid22 : So4Q.id.m 2 2 = 1 := rfl
  rw [hid22] at h22
  exact (by decide : (277729 / 390625 : Q) ≠ 1) h22

private theorem curvedMetricLoop_pPlus :
    inducedPPlusNum4 curvedMetricLoop = 1336708 / 390625 := by
  unfold inducedPPlusNum4
  have hRecomb : curvedMetricLoop.recombPhase = .one := by decide
  rw [hRecomb, curvedMetricLoop_m22]
  decide

/-! ## 6. Mainline Separation Theorem (`metric_induced_loop_sep`) & Hostile Mimics -/

theorem metric_induced_loop_sep_of (Mf Mc : MetricSimplexArmLoop)
    (_hF : Mf.validPyth) (_hC : Mc.validPyth)
    (hEq : eraseMetricHinges Mf = eraseMetricHinges Mc)
    (hFid : inducedHolonomy Mf = So4Q.id)
    (hCne : inducedHolonomy Mc ≠ So4Q.id)
    (hFPPlus : inducedPPlusNum4 Mf = 4)
    (hCPPlus : inducedPPlusNum4 Mc ≠ 4)
    (hBianchi : Mc.bianchiResidual = 0) :
    inducedHolonomy Mf = So4Q.id ∧
    inducedHolonomy Mc ≠ So4Q.id ∧
    (∀ g : VertexFrameGauge,
      trace4 (regaugeHolonomy Mc g).m = trace4 (inducedHolonomy Mc).m ∧
      regaugeHolonomy Mc g ≠ So4Q.id) ∧
    (∀ g : VertexFrameGauge, stabilizesE2 g.baseFrame →
      inducedPPlusNum4 (Mc.regauge g) = inducedPPlusNum4 Mc) ∧
    Mc.bianchiResidual = 0 ∧
    (¬ ∃ f : CoarseMetricView → So4Q,
      f (eraseMetricHinges Mf) = So4Q.id ∧
      f (eraseMetricHinges Mc) = inducedHolonomy Mc) ∧
    (¬ ∃ f : CoarseMetricView → Q,
      f (eraseMetricHinges Mf) = inducedPPlusNum4 Mf ∧
      f (eraseMetricHinges Mc) = inducedPPlusNum4 Mc) := by
  refine ⟨hFid, hCne, ?_, ?_, hBianchi, ?_, ?_⟩
  · intro g
    exact ⟨So4Q.trace_conj g.baseFrame (inducedHolonomy Mc),
           So4Q.conj_ne_id_of_ne_id g.baseFrame (inducedHolonomy Mc) hCne⟩
  · intro g hStab
    unfold inducedPPlusNum4
    have hRecomb : (Mc.regauge g).recombPhase = Mc.recombPhase := rfl
    have hHol : inducedHolonomy (Mc.regauge g) = So4Q.conj g.baseFrame (inducedHolonomy Mc) := rfl
    rw [hRecomb, hHol, So4Q.e22_conj_of_stabilizesE2 g.baseFrame (inducedHolonomy Mc) hStab]
  · rintro ⟨f, h1, h2⟩
    rw [hEq] at h1
    rw [h1] at h2
    exact hCne h2.symm
  · rintro ⟨f, h1, h2⟩
    rw [hEq] at h1
    rw [h1] at h2
    rw [hFPPlus] at h2
    exact hCPPlus h2.symm

theorem metric_induced_loop_sep :
    flatMetricLoop.validPyth ∧
    curvedMetricLoop.validPyth ∧
    eraseMetricHinges flatMetricLoop = eraseMetricHinges curvedMetricLoop ∧
    inducedHolonomy flatMetricLoop = So4Q.id ∧
    inducedHolonomy curvedMetricLoop ≠ So4Q.id ∧
    So4Q.comm (inducedStarHolonomy (curvedFourSectorStar .plane12))
              (inducedStarHolonomy (curvedFourSectorStar .plane23)) ≠ So4Q.id ∧
    inducedPPlusNum4 flatMetricLoop = 4 ∧
    inducedPPlusNum4 curvedMetricLoop ≠ 4 ∧
    (∀ g : VertexFrameGauge,
      trace4 (regaugeHolonomy curvedMetricLoop g).m = trace4 (inducedHolonomy curvedMetricLoop).m ∧
      regaugeHolonomy curvedMetricLoop g ≠ So4Q.id) ∧
    (∀ g : VertexFrameGauge, stabilizesE2 g.baseFrame →
      inducedPPlusNum4 (curvedMetricLoop.regauge g) = inducedPPlusNum4 curvedMetricLoop) ∧
    flatMetricLoop.bianchiResidual = 0 ∧
    curvedMetricLoop.bianchiResidual = 0 ∧
    (¬ ∃ f : CoarseMetricView → So4Q,
      f (eraseMetricHinges flatMetricLoop) = So4Q.id ∧
      f (eraseMetricHinges curvedMetricLoop) = inducedHolonomy curvedMetricLoop) ∧
    (¬ ∃ f : CoarseMetricView → Q,
      f (eraseMetricHinges flatMetricLoop) = inducedPPlusNum4 flatMetricLoop ∧
      f (eraseMetricHinges curvedMetricLoop) = inducedPPlusNum4 curvedMetricLoop) := by
  have hF : flatMetricLoop.validPyth := ⟨by decide, by decide, by decide, by decide, rfl⟩
  have hC : curvedMetricLoop.validPyth := ⟨by decide, by decide, by decide, by decide, rfl⟩
  have hEq : eraseMetricHinges flatMetricLoop = eraseMetricHinges curvedMetricLoop := by decide
  have hFid : inducedHolonomy flatMetricLoop = So4Q.id := flatMetricLoop_holonomy
  have hCne : inducedHolonomy curvedMetricLoop ≠ So4Q.id := curvedMetricLoop_holonomy_ne_id
  have hComm : So4Q.comm (inducedStarHolonomy (curvedFourSectorStar .plane12))
      (inducedStarHolonomy (curvedFourSectorStar .plane23)) ≠ So4Q.id :=
    star_holonomy_examples.2.2.2.2.2.2
  have hFPPlus : inducedPPlusNum4 flatMetricLoop = 4 := by
    unfold inducedPPlusNum4
    have hRecomb : flatMetricLoop.recombPhase = .one := by decide
    have hid22 : So4Q.id.m 2 2 = 1 := rfl
    rw [hRecomb, hFid, hid22]
    decide
  have hCPPlus : inducedPPlusNum4 curvedMetricLoop ≠ 4 := by
    rw [curvedMetricLoop_pPlus]
    decide
  have hFBianchi : flatMetricLoop.bianchiResidual = 0 := by decide
  have hCBianchi : curvedMetricLoop.bianchiResidual = 0 := by decide
  have hSep := metric_induced_loop_sep_of flatMetricLoop curvedMetricLoop
    hF hC hEq hFid hCne hFPPlus hCPPlus hCBianchi
  exact ⟨hF, hC, hEq, hFid, hCne, hComm, hFPPlus, hCPPlus,
         hSep.2.2.1, hSep.2.2.2.1, hFBianchi, hCBianchi, hSep.2.2.2.2.2.1, hSep.2.2.2.2.2.2⟩

/-! ### Hostile-Mimic Negative Theorems -/

/-- Mimic 1 (dropping `pythagorean_normal_rotation_terms`):
(a) an uncertified pair `(1/2, 1/2)` fails the Pythagorean identity and `SO(4)` orthogonality,
and (b) a flat-metric loop overridden by a disconnected curved connection violates `validPyth`
while mimicking curved `4 * p_+ ≠ 4`. -/
def hostileDisconnectedConnLoop : MetricSimplexArmLoop :=
  { flatMetricLoop with assignedOverride := some (inducedHolonomy curvedMetricLoop) }

theorem hostile_drop_pythagorean_normal_rotation :
    ((1 / 2 : Q) * (1 / 2 : Q) + (1 / 2 : Q) * (1 / 2 : Q) ≠ 1) ∧
    (matMul (matTrans (planeRotMat .plane23 (1 / 2) (1 / 2)))
            (planeRotMat .plane23 (1 / 2) (1 / 2)) ≠ matId 4) ∧
    (schurNormalEntry nonEuclideanSectorSqTable 0 0 * schurNormalEntry nonEuclideanSectorSqTable 1 1 -
     schurNormalEntry nonEuclideanSectorSqTable 0 1 * schurNormalEntry nonEuclideanSectorSqTable 0 1 ≤ 0) ∧
    (¬ hostileDisconnectedConnLoop.validPyth) ∧
    inducedPPlusNum4 hostileDisconnectedConnLoop ≠ 4 := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro hEq
    have h22 := congrArg (fun M => M 2 2) hEq
    dsimp [matMul, matTrans, planeRotMat, mat4OfRows, matId] at h22
    rw [sumFin4_expand] at h22
    revert h22
    decide
  · intro hV
    have hNone : hostileDisconnectedConnLoop.assignedOverride = none := hV.2.2.2.2
    revert hNone
    decide
  · unfold inducedPPlusNum4
    have hRecomb : hostileDisconnectedConnLoop.recombPhase = .one := by decide
    have hHol : inducedHolonomy hostileDisconnectedConnLoop = inducedHolonomy curvedMetricLoop := rfl
    rw [hRecomb, hHol, curvedMetricLoop_m22]
    decide

/-- Mimic 2 (dropping `clock_phase_calibration_terms`):
a flat loop with `clockRate = 1` instead of `2` retains `inducedHolonomy = So4Q.id` yet shifts
`recombPhase` to `negOne` and collapses `inducedPPlusNum4` to `0 ≠ 4`. -/
def flatMisCalibratedClockLoop : MetricSimplexArmLoop :=
  { flatMetricLoop with clockRate := 1 }

theorem hostile_drop_clock_phase_calibration :
    flatMisCalibratedClockLoop.validPyth ∧
    inducedHolonomy flatMisCalibratedClockLoop = So4Q.id ∧
    flatMisCalibratedClockLoop.recombPhase = .negOne ∧
    inducedPPlusNum4 flatMisCalibratedClockLoop = 0 := by
  have hValid : flatMisCalibratedClockLoop.validPyth :=
    ⟨by decide, by decide, by decide, by decide, rfl⟩
  have hHol : inducedHolonomy flatMisCalibratedClockLoop = So4Q.id := by
    exact flatMetricLoop_holonomy
  have hPhase : flatMisCalibratedClockLoop.recombPhase = .negOne := by decide
  have hPPlus : inducedPPlusNum4 flatMisCalibratedClockLoop = 0 := by
    unfold inducedPPlusNum4
    have hid22 : So4Q.id.m 2 2 = 1 := rfl
    rw [hPhase, hHol, hid22]
    decide
  exact ⟨hValid, hHol, hPhase, hPPlus⟩

/-- Mimic 3 (dropping `hinge_orientation_gluing_terms`):
flipping star orientation collapses `starsConsistentB` and breaks `bianchiResidual = 0`,
while projecting `So4Q` holonomy to `det` collapses curved loops (`det = 1`) to flat (`det = 1`). -/
def curvedFlippedOrientLoop : MetricSimplexArmLoop :=
  { curvedMetricLoop with starOrientations := [1, -1] }

theorem hostile_drop_hinge_orientation_gluing :
    curvedFlippedOrientLoop.starsConsistentB = false ∧
    curvedFlippedOrientLoop.bianchiResidual ≠ 0 ∧
    (¬ curvedFlippedOrientLoop.validPyth) ∧
    det (inducedHolonomy flatMetricLoop).m = det (inducedHolonomy curvedMetricLoop).m := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro hV
    have hS : curvedFlippedOrientLoop.starsConsistentB = true := hV.2.2.1
    revert hS
    decide
  · rw [(inducedHolonomy flatMetricLoop).det1, (inducedHolonomy curvedMetricLoop).det1]

#print axioms det_mat4
#print axioms concrete_sectors_schur_values
#print axioms ungluable_five_asymmetric_sectors_rejected
#print axioms flatFourSectorStar_holonomy
#print axioms flatThreeSectorStar_holonomy
#print axioms curvedFourSectorStar_holonomy
#print axioms curvedFiveSectorStar_holonomy
#print axioms star_holonomy_examples
#print axioms metric_induced_loop_sep_of
#print axioms metric_induced_loop_sep
#print axioms hostile_drop_pythagorean_normal_rotation
#print axioms hostile_drop_clock_phase_calibration
#print axioms hostile_drop_hinge_orientation_gluing

end WitnessedDifference.MetricInducedReggeHolonomy

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/QuadraticPathHolonomy.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/QuadraticPathHolonomy.lean`
- sha256: `fc0d2ce2eff159ba42a8601f4b24a3abcefa46e60abee6f4e3285c605c27a1a1`
- words: 2713

```lean
import WitnessedDifference.QuadraticPathSum
import WitnessedDifference.GraphTallyCohomology

/-!
# QuadraticPathHolonomy: Multiplicative walk-phase transport, degree-1 H1Class interference holonomy, and time-sliced quadratic middle sums (DER-14602)

Layer: formal distinction and algebraic bridge between turn-periodic phase sums and integer graph
cohomology. Nothing here stakes any generic sign-problem statement, any continuum path integral, or
any numerical or physical value of a turn unit.

Context (`B-PHYS`, Stage 6 Problem 3):
1. **Walk-phase transport and Stage 5 `H1Class` holonomy:**
   - `walkPhase C z turnLen G γ := iph C z turnLen (Walk.tally γ)` maps formal graph walks to
     elements of any `PhaseCarrier A`.
   - When `0 < turnLen` and `C.pow z turnLen = C.one`, `walkPhase_append` is a monoid homomorphism
     on walk concatenation, `walkPhase_exact_indep` shows zero `H1Class` (`classOf G G.w = zeroClass G`)
     makes `walkPhase` depend solely on endpoints `(u, v)`, and `relative_phase_eq_loop_tally`
     expresses the relative phase between `γ1, γ2 : Walk G u v` via the closed-loop tally
     `Walk.tally (Walk.append γ1 (Walk.reverse γ2))`.
2. **Explicit 2-step quadratic diamond step graph (`quadDiamondGraph a`):**
   - `4` places `(t = 0, x = 0)`, `(t = 1, x = 0)`, `(t = 1, x = 1)`, `(t = 2, x = 0)` and `4`
     directed links (`0, 0` along `x = 0` vs `a, a` through `x = 1`), equipped with constructive
     `SpanningForestData (quadDiamondGraph a) 1 1` (`n = 4, m = 4, c = 1, k = 1`);
   - Its Stage 5 `H1Class` chord coordinate equals `2 * a` (`quadDiamond_h1_coord`), certifying
     `quadDiamond_h1_nonzero` whenever `a ≠ 0` and `quadDiamond_exact_iff_a_zero`.
3. **Time-sliced `m`-branch middle-sum bridge to `QuadraticPathSum`:**
   - `quadMiddleGraph m a x0 x2` (`m + 2` places, `2 * m` links) encodes all `m` two-step branches
     `(t = 0, x0) → (t = 1, x) → (t = 2, x2)` (`x < m`), and summing `walkPhase` across those `m`
     walks reproduces `QuadraticPathSum.quadratic_middle_sum_general` (and its odd-turn and
     2-unit specializations).

Terms used: `S0_lean_core_host`, `path_amplitude_carrier`.
-/

set_option autoImplicit false

namespace WitnessedDifference.QuadraticPathHolonomy

open OmegaCodex.Reasoning
open WitnessedDifference.PathAction
open WitnessedDifference.PathSum
open WitnessedDifference.QuadraticPathSum
open WitnessedDifference.GraphTallyCohomology
open WitnessedDifference.FamilyClosureNaturality (Bij)

universe g

/-! ## 1. Multiplicative walk-phase transport and closed-loop holonomy -/

/-- Multiplicative phase transport along a formal walk `γ : Walk G u v`, reading `Walk.tally γ`
modulo `turnLen` in `PhaseCarrier A`. -/
def walkPhase {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (G : WalkHolonomy.Graph V E) {u v : Fin V} (γ : WalkHolonomy.Walk G u v) : A :=
  iph C z turnLen (WalkHolonomy.Walk.tally γ)

theorem walkPhase_nil {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (G : WalkHolonomy.Graph V E) (u : Fin V) :
    walkPhase C z turnLen G (WalkHolonomy.Walk.nil u) = C.one := by
  unfold walkPhase WalkHolonomy.Walk.tally iph
  have hz : ((0 : Int) % (turnLen : Int)).toNat = 0 := by simp
  rw [hz]
  rfl

/-- Walk concatenation maps to carrier multiplication when `0 < turnLen` and `pow z turnLen = one`. -/
theorem walkPhase_append {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (pos : 0 < turnLen) (turn : C.pow z turnLen = C.one)
    (G : WalkHolonomy.Graph V E) {u v x : Fin V}
    (γ1 : WalkHolonomy.Walk G u v) (γ2 : WalkHolonomy.Walk G v x) :
    walkPhase C z turnLen G (WalkHolonomy.Walk.append γ1 γ2) =
      C.mul (walkPhase C z turnLen G γ1) (walkPhase C z turnLen G γ2) := by
  unfold walkPhase
  rw [WalkHolonomy.Walk.tally_append, iph_add C z turnLen pos turn]

/-- When `[G.w] = 0` in `H1Class G`, `walkPhase` depends solely on the endpoints `u, v`. -/
theorem walkPhase_exact_indep {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (G : WalkHolonomy.Graph V E) (hcls : classOf G G.w = zeroClass G)
    {u v : Fin V} (γ1 γ2 : WalkHolonomy.Walk G u v) :
    walkPhase C z turnLen G γ1 = walkPhase C z turnLen G γ2 := by
  obtain ⟨φ, hφ⟩ := (exact_iff_class_zero G).mpr hcls
  unfold walkPhase
  rw [WalkHolonomy.exact_tally G φ hφ γ1, WalkHolonomy.exact_tally G φ hφ γ2]

/-- Relative walk phase equals the closed-loop holonomy phase of `append γ1 (reverse γ2)`. -/
theorem relative_phase_eq_loop_tally {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A)
    (turnLen : Nat) (pos : 0 < turnLen) (turn : C.pow z turnLen = C.one)
    (G : WalkHolonomy.Graph V E) {u v : Fin V}
    (γ1 γ2 : WalkHolonomy.Walk G u v) :
    walkPhase C z turnLen G γ1 =
      C.mul
        (iph C z turnLen
          (WalkHolonomy.Walk.tally (WalkHolonomy.Walk.append γ1 (WalkHolonomy.Walk.reverse γ2))))
        (walkPhase C z turnLen G γ2) := by
  unfold walkPhase
  rw [← iph_add C z turnLen pos turn, WalkHolonomy.Walk.tally_append, WalkHolonomy.Walk.tally_reverse]
  have hid : WalkHolonomy.Walk.tally γ1 + -WalkHolonomy.Walk.tally γ2 + WalkHolonomy.Walk.tally γ2 =
      WalkHolonomy.Walk.tally γ1 := by omega
  rw [hid]

/-- Cohomologous 1-cochains on `G` assign identical phases to every closed loop `γ : Walk G u u`. -/
theorem loop_phase_cohomologous_eq {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A)
    (turnLen : Nat) (G : WalkHolonomy.Graph V E) (w1 w2 : Cochain1 E)
    (hcoh : Cohomologous G w1 w2) {u : Fin V} (γ : WalkHolonomy.Walk G u u) :
    iph C z turnLen (tallyWith w1 γ) = iph C z turnLen (tallyWith w2 γ) := by
  obtain ⟨φ, hφ⟩ := hcoh
  have hdiff : subCochain1 w1 w2 = coboundary0 G φ := funext hφ
  have hsub := tallyWith_sub w1 w2 γ
  rw [hdiff, tallyWith_coboundary0] at hsub
  have heq : tallyWith w1 γ = tallyWith w2 γ := by omega
  rw [heq]

/-! ## 2. Explicit 2-step quadratic diamond step graph `quadDiamondGraph` (`n = 4, m = 4`) -/

/-- Two-step quadratic diamond graph on `4` places:
`0 = (t=0, x=0)`, `1 = (t=1, x=0)`, `2 = (t=1, x=1)`, `3 = (t=2, x=0)`;
links `0 : 0 → 1` (`0`), `1 : 1 → 3` (`0`), `2 : 0 → 2` (`a`), `3 : 2 → 3` (`a`). -/
def quadDiamondGraph (a : Int) : WalkHolonomy.Graph 4 4 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 2
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  tgt
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  w
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => a
    | ⟨3, _⟩ => a
    | ⟨q + 4, hlt⟩ => False.elim (by omega)

theorem quadDiamond_compCount (a : Int) : compCount (quadDiamondGraph a) = 1 := rfl

/-- Constructive spanning tree of `quadDiamondGraph a` (`n = 4, m = 4, c = 1, k = 1`):
forest links `0, 1, 2` and single chord link `3` (`2 → 3`). -/
def quadDiamondForest (a : Int) : SpanningForestData (quadDiamondGraph a) 1 1 where
  comp_eq := (quadDiamond_compCount a).symm
  rank_eq := rfl
  rootOf := fun _ => 0
  sameRoot := fun _ => rfl
  treeRoute
    | ⟨0, _⟩ => WalkHolonomy.Walk.nil (G := quadDiamondGraph a) 0
    | ⟨1, _⟩ => WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 0 (WalkHolonomy.Walk.nil 1)
    | ⟨2, _⟩ => WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 2 (WalkHolonomy.Walk.nil 2)
    | ⟨3, _⟩ =>
        WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 0
          (WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 1 (WalkHolonomy.Walk.nil 3))
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  chordLink := fun _ => 3
  chordLookup := fun e => if e.val = 3 then some ⟨0, Nat.zero_lt_one⟩ else none
  chordLookup_chordLink := by decide
  chordLink_of_some := by decide
  treeRoute_forest := fun v =>
    match v with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  forest_tree_step := fun e hnone =>
    match e with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inl rfl
    | ⟨2, _⟩ => Or.inl rfl
    | ⟨3, _⟩ => False.elim (by simp only [↓reduceIte] at hnone; nomatch hnone)
    | ⟨q + 4, hlt⟩ => False.elim (by omega)

def quadDiamond_h1_bij (a : Int) : Bij (H1Class (quadDiamondGraph a)) (Fin 1 → Int) :=
  h1_chord_basis_bij (quadDiamondForest a)

/-- Direct (`x = 0`) and displaced (`x = 1`) two-step paths across `quadDiamondGraph a`. -/
def quadDiamondLowerWalk (a : Int) : WalkHolonomy.Walk (quadDiamondGraph a) 0 3 :=
  WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 0
    (WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 1 (WalkHolonomy.Walk.nil 3))

def quadDiamondUpperWalk (a : Int) : WalkHolonomy.Walk (quadDiamondGraph a) 0 3 :=
  WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 2
    (WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 3 (WalkHolonomy.Walk.nil 3))

/-- The Stage 5 `H1Class` chord coordinate of `quadDiamondGraph a` equals `2 * a`, matching the
relative tally `tally upperWalk - tally lowerWalk`. -/
theorem quadDiamond_h1_coord (a : Int) :
    chordTallies (quadDiamondForest a)
      (classOf (quadDiamondGraph a) (quadDiamondGraph a).w) ⟨0, Nat.zero_lt_one⟩ = 2 * a ∧
    WalkHolonomy.Walk.tally
      (WalkHolonomy.Walk.append (quadDiamondUpperWalk a)
        (WalkHolonomy.Walk.reverse (quadDiamondLowerWalk a))) = 2 * a := by
  refine ⟨?_, ?_⟩
  · change tallyWith (quadDiamondGraph a).w
      (basisCycle (quadDiamondForest a) ⟨0, Nat.zero_lt_one⟩) = 2 * a
    rw [tallyWith_basisCycle]
    dsimp [quadDiamondForest, quadDiamondGraph, tallyWith]
    omega
  · rw [WalkHolonomy.Walk.tally_append, WalkHolonomy.Walk.tally_reverse]
    dsimp [quadDiamondUpperWalk, quadDiamondLowerWalk, quadDiamondGraph, WalkHolonomy.Walk.tally]
    omega

/-- Whenever `a ≠ 0`, `quadDiamondGraph a` carries a nonzero Stage 5 cohomology class in `H1Class`. -/
theorem quadDiamond_h1_nonzero (a : Int) (ha : a ≠ 0) :
    classOf (quadDiamondGraph a) (quadDiamondGraph a).w ≠ zeroClass (quadDiamondGraph a) := by
  intro heq
  have h := congrArg (fun cls => chordTallies (quadDiamondForest a) cls ⟨0, Nat.zero_lt_one⟩) heq
  rw [(quadDiamond_h1_coord a).1, chordTallies_zeroClass] at h
  omega

/-- Exactness characterization on `quadDiamondGraph a`: `[w] = 0` iff `a = 0`. -/
theorem quadDiamond_exact_iff_a_zero (a : Int) :
    classOf (quadDiamondGraph a) (quadDiamondGraph a).w = zeroClass (quadDiamondGraph a) ↔
      a = 0 := by
  constructor
  · intro heq
    have h := congrArg (fun cls => chordTallies (quadDiamondForest a) cls ⟨0, Nat.zero_lt_one⟩) heq
    rw [(quadDiamond_h1_coord a).1, chordTallies_zeroClass] at h
    omega
  · intro ha0
    subst ha0
    let hbij := quadDiamond_h1_bij 0
    have hcoords :
        hbij.fwd (classOf (quadDiamondGraph 0) (quadDiamondGraph 0).w) =
        hbij.fwd (zeroClass (quadDiamondGraph 0)) := by
      funext idx
      have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := by
        cases idx with
        | mk v hv =>
            cases v with
            | zero => rfl
            | succ q => exact False.elim (by omega)
      rw [hidx]
      change chordTallies (quadDiamondForest 0)
          (classOf (quadDiamondGraph 0) (quadDiamondGraph 0).w) ⟨0, Nat.zero_lt_one⟩ =
        chordTallies (quadDiamondForest 0) (zeroClass (quadDiamondGraph 0)) ⟨0, Nat.zero_lt_one⟩
      rw [(quadDiamond_h1_coord 0).1, chordTallies_zeroClass]
      omega
    exact (hbij.bwd_fwd _).symm.trans
      ((congrArg hbij.bwd hcoords).trans (hbij.bwd_fwd _))

/-! ## 3. Time-sliced `m`-branch middle step graph bridged to `QuadraticPathSum` -/

/-- Start place `(t = 0, x0)` in `quadMiddleGraph m a x0 x2`. -/
def midStartPlace (m : Nat) : Fin (m + 2) := ⟨0, by omega⟩

/-- End place `(t = 2, x2)` in `quadMiddleGraph m a x0 x2`. -/
def midEndPlace (m : Nat) : Fin (m + 2) := ⟨1, by omega⟩

/-- Middle-slice place `(t = 1, x)` (`x < m`) in `quadMiddleGraph m a x0 x2`. -/
def midSlicePlace {m : Nat} (x : Nat) (hx : x < m) : Fin (m + 2) := ⟨x + 2, by omega⟩

/-- Time-sliced 2-step quadratic step graph with `m` middle configurations:
links `0 .. m-1` step `start → mid x` with cost `a * (x - x0)^2`;
links `m .. 2m-1` step `mid x → end` with cost `a * (x2 - x)^2`. -/
def quadMiddleGraph (m : Nat) (a x0 x2 : Int) : WalkHolonomy.Graph (m + 2) (2 * m) where
  src := fun e =>
    if h : e.val < m then midStartPlace m
    else midSlicePlace (e.val - m) (by have := e.isLt; omega)
  tgt := fun e =>
    if h : e.val < m then midSlicePlace e.val h
    else midEndPlace m
  w := fun e =>
    if e.val < m then
      a * (((e.val : Int) - x0) * ((e.val : Int) - x0))
    else
      let x : Nat := e.val - m
      a * ((x2 - (x : Int)) * (x2 - (x : Int)))

/-- Two-step formal walk through middle configuration `x < m` on `quadMiddleGraph m a x0 x2`. -/
def midBranchWalk (m : Nat) (a x0 x2 : Int) (x : Nat) (hx : x < m) :
    WalkHolonomy.Walk (quadMiddleGraph m a x0 x2) (midStartPlace m) (midEndPlace m) :=
  let e1 : Fin (2 * m) := ⟨x, by omega⟩
  let e2 : Fin (2 * m) := ⟨x + m, by omega⟩
  have hsrc1 : (quadMiddleGraph m a x0 x2).src e1 = midStartPlace m := by
    dsimp [quadMiddleGraph, e1]; rw [dif_pos hx]
  have htgt1 : (quadMiddleGraph m a x0 x2).tgt e1 = midSlicePlace x hx := by
    dsimp [quadMiddleGraph, e1]; rw [dif_pos hx]
  have hsrc2 : (quadMiddleGraph m a x0 x2).src e2 = midSlicePlace x hx := by
    dsimp [quadMiddleGraph, e2, midSlicePlace]
    have hnot : ¬ (x + m < m) := by omega
    rw [dif_neg hnot]
    apply Fin.ext
    dsimp
    omega
  have htgt2 : (quadMiddleGraph m a x0 x2).tgt e2 = midEndPlace m := by
    dsimp [quadMiddleGraph, e2]
    have hnot : ¬ (x + m < m) := by omega
    rw [dif_neg hnot]
  hsrc1 ▸ WalkHolonomy.Walk.fwd e1
    (htgt1.symm ▸ hsrc2 ▸ WalkHolonomy.Walk.fwd e2
      (htgt2.symm ▸ WalkHolonomy.Walk.nil (midEndPlace m)))

private theorem tally_eq_rec_left {n k : Nat} {G : WalkHolonomy.Graph n k}
    {u1 u2 v : Fin n} (h : u1 = u2) (p : WalkHolonomy.Walk G u1 v) :
    WalkHolonomy.Walk.tally (h ▸ p) = WalkHolonomy.Walk.tally p := by
  cases h
  rfl

/-- `midBranchWalk` has tally equal to the two-step quadratic action `a * ((x - x0)^2 + (x2 - x)^2)`. -/
theorem midBranchWalk_tally (m : Nat) (a x0 x2 : Int) (x : Nat) (hx : x < m) :
    WalkHolonomy.Walk.tally (midBranchWalk m a x0 x2 x hx) =
      a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))) := by
  unfold midBranchWalk
  dsimp only
  rw [tally_eq_rec_left]
  simp only [WalkHolonomy.Walk.tally]
  rw [tally_eq_rec_left, tally_eq_rec_left]
  simp only [WalkHolonomy.Walk.tally]
  rw [tally_eq_rec_left]
  simp only [WalkHolonomy.Walk.tally]
  have hw1 : (quadMiddleGraph m a x0 x2).w ⟨x, by omega⟩ =
      a * (((x : Int) - x0) * ((x : Int) - x0)) := by
    dsimp [quadMiddleGraph]
    rw [if_pos hx]
  have hw2 : (quadMiddleGraph m a x0 x2).w ⟨x + m, by omega⟩ =
      a * ((x2 - (x : Int)) * (x2 - (x : Int))) := by
    dsimp [quadMiddleGraph]
    have hnot : ¬ (x + m < m) := by omega
    rw [if_neg hnot]
    have hsub : x + m - m = x := by omega
    rw [hsub]
  rw [hw1, hw2, Int.mul_add]
  omega

/-- Summing `walkPhase` across the `m` branches of `quadMiddleGraph m a x0 x2` equals the factored
quadratic middle sum of `QuadraticPathSum.quadratic_middle_sum_general`. -/
theorem quadMiddleGraph_sum_eq_quadratic_middle_sum_general {A : Type g}
    (C : AmpCarrier A) (z : A) (m : Nat) (pos : 0 < m)
    (turn : C.pow z m = C.one) (a x0 x2 v t : Int)
    (hv : a * ((v + v - 1) + (v + v - 1)) = (m : Int) * t) :
    sum C (List.range m) (fun x =>
      if hx : x < m then
        walkPhase C.toPhaseCarrier z m (quadMiddleGraph m a x0 x2)
          (midBranchWalk m a x0 x2 x hx)
      else C.zero) =
    C.mul (iph C.toPhaseCarrier z m
        (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0)))))
      (sum C (List.range m) (fun y =>
        iph C.toPhaseCarrier z m (a * ((y : Int) * (y : Int) + (y : Int) * (y : Int))))) := by
  have hcongr :
      sum C (List.range m) (fun x =>
        if hx : x < m then
          walkPhase C.toPhaseCarrier z m (quadMiddleGraph m a x0 x2)
            (midBranchWalk m a x0 x2 x hx)
        else C.zero) =
      sum C (List.range m) (fun x =>
        iph C.toPhaseCarrier z m
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) := by
    apply sum_congr_mem
    intro x hmem
    have hx : x < m := List.mem_range.mp hmem
    rw [dif_pos hx]
    unfold walkPhase
    rw [midBranchWalk_tally]
  rw [hcongr]
  exact quadratic_middle_sum_general C z m pos turn a x0 x2 v t hv

end WitnessedDifference.QuadraticPathHolonomy

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/ReggeRenormalizationGate.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/ReggeRenormalizationGate.lean`
- sha256: `8fb239406006d1688f4199ac95aafd7569ed2f353584f2535f038d702e4d3bd2`
- words: 1377

```lean
import Reasoning.ReportDescent
import WitnessedDifference.FiniteCorrespondenceGate
import WitnessedDifference.CurvatureRefinement
import WitnessedDifference.BoxSubdivision
import WitnessedDifference.LocalGlobalObstructionSchema
import WitnessedDifference.ChalmersCoreBridge

/-!
# ReggeRenormalizationGate: Mainline `M6` Graduation & Renormalization-Step Correspondence Gate (`OWE-10706`)

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, dependencies strictly within `{propext, Quot.sound}`).

Narrows `OWE-10706` (`SD-08C`) and consolidates Milestone `M6` graduation across
`WitnessedDifference.FiniteCorrespondenceGate` (`DER-15009`), `WitnessedDifference.CurvatureRefinement`
(`DER-15012`), `WitnessedDifference.BoxSubdivision`, and `WitnessedDifference.ChalmersCoreBridge`,
while keeping continuum `SD-08C` and `OWE-46` explicitly open:
1. **`16 < 18` sub-triangulation obstruction & UV `RegulatorTerms` (`m6_renorm_uv_regulator`):**
   `refinementRA` (`[8,8,8,8]`, defects `(2,2,2,2)`, `E_bare = 16`) vs `refinementRB`
   (`[4,8,12,8]`, defects `(3,1,2,2)`, `E_bare = 18`) share `coarseProject` (`loopDefect = 8`,
   `turnClass32 = 8`, identical `W_6` cut skeleton, `linearAreaSum = 32`) and `RefinementBianchi`.
   Bare energy `E_bare` fails `FactorsThrough` and `ReportDescent.Descends`; `E_reg terms` matches
   iff `terms R_A = 2 + terms R_B` (`regulatorWitness`), while every coarse function `f ∘ coarseProject`
   collides (`AB-SD-08`), alongside the `ChalmersCoreBridge` Gate 0 obstruction witness.
2. **Shape-regularity refinement dichotomy (`hostile_drop_shape_regularity_refinement_dichotomy`):**
   Invokes `CurvatureRefinement` directly to contrast torus-cap curvature blowup `(4 N^4 / 3)` at
   zero global deficit, extrinsic Schwarz-lantern area divergence (`>= N / 4`) at zero interior
   deficit (`N >= 64`), and shape-regular hemisphere boundary convergence (`[1/(4N), 6/N]` for `N >= 12`).
3. **`TriSqLinks`, `BoxSubdivision`, and `F-02` shadow gating (`hostile_drop_triSqLinks_and_f02_shadow_gate`):**
   Invokes `FiniteCorrespondenceGate` (`regge_to_cut_hex_star_collision_refutes_descent`,
   `sq_area_subdivision_defect_pos`), `BoxSubdivision.volume_conservation`, and
   `ChalmersCoreBridge.core_bare_shadow_terms_zero_leak`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ReggeRenormalizationGate

open OmegaCodex.Reasoning.ReportDescent
  (Descends FibreConstant)
open WitnessedDifference.FiniteCorrespondenceGate
  (TranslationMap FactorsThrough TranslationCollision
   GraphCutPresentation ReggeSqLinkPres
   reggeToCutTranslation flatHexStarRegge curvedRightHexStarRegge
   sqAreaSubdivisionDefect sq_area_subdivision_defect_pos
   regge_to_cut_hex_star_collision_refutes_descent
   collision_refutes_factorsThrough finite_translation_factors_iff_descends
   translationCompleteSystem)
open WitnessedDifference.CayleyMengerSchlafli (natToQ)
open WitnessedDifference.CurvatureRefinement
  (FullTurn torusFaceAreaSq schwarzLanternTriangleCount
   torus_cap_global_deficit_zero torus_cap_apex_curvature_blowup
   schwarzLantern_area_ge_quarter_N regular_schwarzLantern_interior_deficit_zero
   hemisphere_two_sided_discrepancy)
open WitnessedDifference.BoxSubdivision
  (volumeDenominator volume_conservation)
open WitnessedDifference.FiniteHermitianization (Q)
open WitnessedDifference.ChalmersCoreBridge
  (PhaseMu4 PlaquetteConnection VertexGauge piStarFlat bareShadowTerms
   projectQM projectSR projectGR projectMind
   coreObstructionFin2 coreTraceFin2 coreReadoutFin2
   core_bare_shadow_terms_zero_leak chalmers_core_bridge_obstruction_witness)

-- ============================================================================
-- 1. Sub-Triangulation Refinement States, Coarse Projection, & Regulator Terms
-- ============================================================================

structure GridPoint2 where
  x : Int
  y : Int
  deriving DecidableEq, Repr

structure QuadDefects4 where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  deriving DecidableEq, Repr

def QuadDefects4.total (q : QuadDefects4) : Int :=
  q.q0 + q.q1 + q.q2 + q.q3

def sqV0 : GridPoint2 := ⟨0, 0⟩
def sqV1 : GridPoint2 := ⟨4, 0⟩
def sqV2 : GridPoint2 := ⟨4, 4⟩
def sqV3 : GridPoint2 := ⟨0, 4⟩

structure PlaquetteRefinement where
  center : GridPoint2
  inside : 0 < center.x ∧ center.x < 4 ∧ 0 < center.y ∧ center.y < 4
  spoke : QuadDefects4
  deriving DecidableEq

def refinementRA : PlaquetteRefinement := ⟨⟨2, 2⟩, by decide, ⟨0, 0, 0, 0⟩⟩
def refinementRB : PlaquetteRefinement := ⟨⟨2, 1⟩, by decide, ⟨1, 0, 1, 1⟩⟩

def hingeTriangles (r : PlaquetteRefinement) : List (GridPoint2 × GridPoint2 × GridPoint2) :=
  [(r.center, sqV0, sqV1), (r.center, sqV1, sqV2),
   (r.center, sqV2, sqV3), (r.center, sqV3, sqV0)]

def twiceTriangleArea (t : GridPoint2 × GridPoint2 × GridPoint2) : Int :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

def coarseRim : QuadDefects4 := ⟨2, 2, 2, 2⟩

def faceDefects (r : PlaquetteRefinement) : QuadDefects4 :=
  let s := r.spoke
  ⟨s.q0 + coarseRim.q0 - s.q1, s.q1 + coarseRim.q1 - s.q2,
   s.q2 + coarseRim.q2 - s.q3, s.q3 + coarseRim.q3 - s.q0⟩

def turnClass32 (ticks : Int) : Int := ticks % 32

def linearTwiceAreaSum (r : PlaquetteRefinement) : Int :=
  ((hingeTriangles r).map twiceTriangleArea).sum

structure ReggeRefinementState where
  refine : PlaquetteRefinement
  conn : PlaquetteConnection
  recombPhase : PhaseMu4
  sqLinks : ReggeSqLinkPres
  deriving DecidableEq

def stateRA : ReggeRefinementState where
  refine := refinementRA
  conn := piStarFlat.conn
  recombPhase := piStarFlat.recombPhase
  sqLinks := flatHexStarRegge

def stateRB : ReggeRefinementState where
  refine := refinementRB
  conn := piStarFlat.conn
  recombPhase := piStarFlat.recombPhase
  sqLinks := flatHexStarRegge

structure CoarseState where
  loopHolonomy : Int
  loopDefect : Int
  linearArea2 : Int
  cutSkeleton : GraphCutPresentation
  deriving DecidableEq

def coarseProject (R : ReggeRefinementState) : CoarseState :=
  let d := (faceDefects R.refine).total
  ⟨turnClass32 d, d, linearTwiceAreaSum R.refine, reggeToCutTranslation.map R.sqLinks⟩

def capDefect : Int := -coarseRim.total

def bianchiResidual (R : ReggeRefinementState) : Int :=
  (coarseProject R).loopDefect + capDefect

def RefinementBianchi (R : ReggeRefinementState) : Prop :=
  bianchiResidual R = 0 ∧ turnClass32 (bianchiResidual R) = 0

def E_bare (R : ReggeRefinementState) : Int :=
  let q := faceDefects R.refine
  q.q0 * q.q0 + q.q1 * q.q1 + q.q2 * q.q2 + q.q3 * q.q3

abbrev RegulatorTerms := ReggeRefinementState → Int

def E_reg (terms : RegulatorTerms) (R : ReggeRefinementState) : Int :=
  E_bare R + terms R

def regulatorWitness : RegulatorTerms :=
  fun R => if R.refine.center.y = 1 then -2 else 0

def renormFin2Map : TranslationMap (Fin 2) CoarseState where
  map
    | ⟨0, _⟩ => coarseProject stateRA
    | ⟨1, _⟩ => coarseProject stateRB

def renormFin2Bare : Fin 2 → Int
  | ⟨0, _⟩ => E_bare stateRA
  | ⟨1, _⟩ => E_bare stateRB

-- ============================================================================
-- 2. Headline `M6` Renormalization Gate Theorem (`16 < 18`)
-- ============================================================================

theorem m6_renorm_uv_regulator :
    (hingeTriangles stateRA.refine).map twiceTriangleArea = [8, 8, 8, 8] ∧
    (hingeTriangles stateRB.refine).map twiceTriangleArea = [4, 8, 12, 8] ∧
    coarseProject stateRA = coarseProject stateRB ∧
    RefinementBianchi stateRA ∧
    RefinementBianchi stateRB ∧
    E_bare stateRA = 16 ∧
    E_bare stateRB = 18 ∧
    ¬ FactorsThrough ⟨coarseProject⟩ E_bare ∧
    ¬ Descends renormFin2Map.map renormFin2Bare ∧
    (∀ terms : RegulatorTerms, E_reg terms stateRA = E_reg terms stateRB ↔ terms stateRA = 2 + terms stateRB) ∧
    E_reg regulatorWitness stateRA = E_reg regulatorWitness stateRB ∧
    (∀ f : CoarseState → Int,
      E_reg (fun r => f (coarseProject r)) stateRA ≠
        E_reg (fun r => f (coarseProject r)) stateRB) ∧
    Nonempty (translationCompleteSystem (TranslationMap.mk coreTraceFin2) coreReadoutFin2).ObstructionWitness := by
  have ha : E_bare stateRA = 16 := by decide
  have hb : E_bare stateRB = 18 := by decide
  have hc : coarseProject stateRA = coarseProject stateRB := by decide
  have hCol : TranslationCollision ⟨coarseProject⟩ E_bare := ⟨stateRA, stateRB, hc, by decide⟩
  have hColFin2 : TranslationCollision renormFin2Map renormFin2Bare :=
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, by decide⟩
  have peel : ∀ z : Int, (-16 : Int) + (16 + z) = z := fun z => by omega
  refine ⟨by decide, by decide, hc, ?_, ?_, ha, hb,
    collision_refutes_factorsThrough _ _ hCol, ?_, ?_, by decide, ?_,
    chalmers_core_bridge_obstruction_witness.2.2.1⟩
  · unfold RefinementBianchi; decide
  · unfold RefinementBianchi; decide
  · intro hd
    exact (collision_refutes_factorsThrough _ _ hColFin2)
      ((finite_translation_factors_iff_descends renormFin2Map renormFin2Bare).mpr hd)
  · intro terms
    dsimp [E_reg]
    rw [ha, hb]
    constructor
    · intro h
      have hs : 16 + terms stateRA = 16 + (2 + terms stateRB) := by omega
      omega
    · intro h
      omega
  · intro f hEq
    dsimp [E_reg] at hEq
    rw [ha, hb, hc] at hEq
    omega

-- ============================================================================
-- 3. Shape Regularity Dichotomy, `TriSqLinks`, & `F-02` Shadow Gate
-- ============================================================================

theorem hostile_drop_shape_regularity_refinement_dichotomy
    (N_tc N_sl N_hem : Nat)
    (hTc : 3 ≤ N_tc) (hSl : 64 ≤ N_sl) (hHem : 12 ≤ N_hem)
    (A_lat D_pos D_neg D_eq : Q)
    (hSum : natToQ (schwarzLanternTriangleCount N_sl) * (1 / (16 * (natToQ N_sl * natToQ N_sl * natToQ N_sl))) ≤ A_lat)
    (hsym : D_pos = D_neg) (hgb : D_pos + D_neg + D_eq = 2)
    (hzLo : 1 / (4 * natToQ N_hem) ≤ D_eq / 2)
    (hzHi : D_eq / 2 ≤ 6 / natToQ N_hem) :
    ((1 / 2 : Q) * (1 / 2)) / ((3 * (1 / 3)) * (3 * (1 / 3)) * torusFaceAreaSq N_tc) =
      4 * (natToQ N_tc * natToQ N_tc * natToQ N_tc * natToQ N_tc) / 3 ∧
    ((1 : FullTurn) - 3 * (1 / 6)) + 3 * (1 - 7 * (1 / 6)) = 0 ∧
    natToQ N_sl / 4 ≤ A_lat ∧
    1 / (4 * natToQ N_hem) ≤ (D_pos + D_eq) - 1 ∧
    (D_pos + D_eq) - 1 ≤ 6 / natToQ N_hem := by
  refine ⟨torus_cap_apex_curvature_blowup N_tc hTc,
    torus_cap_global_deficit_zero.2.2.2,
    (schwarzLantern_area_ge_quarter_N N_sl (by omega) A_lat hSum).2,
    (hemisphere_two_sided_discrepancy N_hem hHem D_pos D_neg D_eq hsym hgb hzLo hzHi).1,
    (hemisphere_two_sided_discrepancy N_hem hHem D_pos D_neg D_eq hsym hgb hzLo hzHi).2⟩

theorem hostile_drop_triSqLinks_and_f02_shadow_gate (nBox : Nat) :
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.totalAreaSq ∧
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn ∧
    0 < sqAreaSubdivisionDefect (1 / 2) 4 ∧
    8 * volumeDenominator nBox = volumeDenominator (nBox + 1) ∧
    (projectSR bareShadowTerms piStarFlat).properTimeDiff = none ∧
    (projectGR bareShadowTerms piStarFlat).erasedLoop = none ∧
    (projectGR bareShadowTerms piStarFlat).assignedHolonomy = none ∧
    (projectGR bareShadowTerms piStarFlat).detectorPPlusNum4 = none :=
  ⟨regge_to_cut_hex_star_collision_refutes_descent.2.1,
   regge_to_cut_hex_star_collision_refutes_descent.2.2.2.2.2,
   (sq_area_subdivision_defect_pos (1 / 2) 4 (by decide) (by decide)).1,
   volume_conservation nBox,
   (core_bare_shadow_terms_zero_leak piStarFlat).2.2.1,
   (core_bare_shadow_terms_zero_leak piStarFlat).2.2.2.1,
   (core_bare_shadow_terms_zero_leak piStarFlat).2.2.2.2.1,
   (core_bare_shadow_terms_zero_leak piStarFlat).2.2.2.2.2.1⟩

#print axioms m6_renorm_uv_regulator
#print axioms hostile_drop_shape_regularity_refinement_dichotomy
#print axioms hostile_drop_triSqLinks_and_f02_shadow_gate

end WitnessedDifference.ReggeRenormalizationGate

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/ScalarWalkStepCohomology.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/ScalarWalkStepCohomology.lean`
- sha256: `16d5e42768bb25ba989cefe83246efa201ba5969b33f6f1bba3e000a4c4e9fb9`
- words: 8882

```lean
import WitnessedDifference.ScalarWalkNoMixing
import WitnessedDifference.GraphTallyCohomology

/-!
# ScalarWalkStepCohomology: Scalar vs two-component walk step-graph cohomology (DER-14702)

Layer: formal step-graph cycle-rank obstruction and two-component Gaussian-rational walk
construction. Nothing here stakes physical relativistic spinor dynamics, Dirac continuum limits, or
empirical probabilities.

Context (`B-PHYS`, Stage 7 Problem 3, retiring `OWE-10601` `declared_scalar_walk_terms` as
`NEEDED DER-14702`):
1. **Single-branch step graph of any 1-component norm-preserving walk (`b1 = 0`):**
   - By `ScalarWalkNoMixing.no_mixing` (`DER-12602`), every 1-component translation-invariant
     nearest-neighbour walk on `Z/p` (`p ≥ 5`) keeping point-mass norm reduces to a single unit-norm
     tap (`scalar_unitary_walk_single_branch`).
   - For any `p ≥ 1`, horizon `T : Nat`, and spatial shift `d : Int`, the active `T`-step shift
     graph `detShiftGraph p hp T d : Graph ((T + 1) * p) (T * p)` decomposes into `c = p` isolated
     spatial trajectories (`detShiftGraph_compCount`), admitting a constructive `SpanningForestData`
     with `k = 0` chords (`detShiftForest`), a bijection `H1Class ↔ (Fin 0 → Int)` (`detShift_h1_bij`),
     and vanishing cohomology class `[w] = zeroClass` for EVERY link tally `w`
     (`detShiftGraph_all_h1_zero`, `detShiftGraph_every_tally_exact`).
2. **Unitary two-component coined/spinor walk with diamond interference loops (`b1 = 1`):**
   - Over `TwoCompState := Int → G × G` (`G = GaussianRat`), `spinorWalk` combines the exact
     rational Pythagorean coin `[[3/5, 4/5], [-4/5, 3/5]]` with opposite spatial shifts
     `(x - 1, x + 1)`.
   - `spinorWalk` preserves `p`-periodicity (`spinorWalk_periodic`), satisfies two-sided operator
     unitarity `adjSpinorWalk (spinorWalk ψ) y = ψ y` and `spinorWalk (adjSpinorWalk φ) y = φ y`
     for EVERY state (`spinorWalk_left_unitary`, `spinorWalk_right_unitary`), preserves local coin
     norm (`pythCoin_preserves_norm`), and mixes a localized state at `x = 0` onto two distinct
     sites `x = 1` and `x = -1` on `Z/p` (`p ≥ 5`) (`spinorWalk_nontrivial_mixing`), recombining at
     `x = 0` at step `2` (`spinorWalk_two_step_recombines`).
   - Its 2-step active transition diamond `spinorDiamondGraph : Graph 4 4` has `c = 1` component,
     cycle rank `k = 1` (`spinorDiamondForest`), and admits a link tally with nonzero `H1Class`
     (`spinorDiamond_nonzero_h1`), pricing the 1-component `declared_scalar_walk_terms`
     architecture as `NEEDED DER-14702`.

Terms used: `S0_lean_core_host`, `declared_scalar_walk_terms` (`OWE-10601`).
-/

set_option autoImplicit false

namespace WitnessedDifference.ScalarWalkStepCohomology

open OmegaCodex.Reasoning.WalkHolonomy (Graph Walk Exact)
open WitnessedDifference.FamilyClosureNaturality (Bij)
open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ScalarWalkNoMixing
open WitnessedDifference.GraphTallyCohomology

/-! ## 1. Single-branch reduction of 1-component unitary walks (`DER-12602` bridge) -/

/-- By `ScalarWalkNoMixing.no_mixing` and `surviving_norm`, any 1-component nearest-neighbour walk
on `Z/p` (`p ≥ 5`) unitary on `delta p` acts on every state `f` as a single spatial shift
`x ↦ f (x - d)` (`d ∈ {-1, 0, 1}`) multiplied by one unit-norm Gaussian-rational scalar. -/
theorem scalar_unitary_walk_single_branch {a b c : G} {p : Int} (hp : 5 ≤ p)
    (hU : ∀ y, adjWalk a b c (walk a b c (delta p)) y = delta p y) :
    ∃ d : Int, (-1 ≤ d ∧ d ≤ 1) ∧ ∃ coeff : G, gnorm coeff = 1 ∧
      ∀ (f : Int → G) (x : Int), walk a b c f x = gmul coeff (f (x - d)) := by
  have hnorm := surviving_norm hp hU
  have hz0 : gnorm gzero = 0 := rfl
  rcases no_mixing hp hU with ⟨hb, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hb⟩
  · subst hb; subst hc
    refine ⟨1, ⟨by omega, by omega⟩, a, ?_, fun f x => ?_⟩
    · rw [hz0, Q.add_zero, Q.add_zero] at hnorm
      exact hnorm
    · simp only [walk]
      have hid : gmul gzero (f x) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hid2 : gmul gzero (f (x + 1)) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      rw [hid, hid2, gadd_gzero, gadd_gzero]
  · subst ha; subst hc
    refine ⟨0, ⟨by omega, by omega⟩, b, ?_, fun f x => ?_⟩
    · rw [hz0, Q.zero_add, Q.add_zero] at hnorm
      exact hnorm
    · simp only [walk]
      have hid1 : gmul gzero (f (x - 1)) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hid2 : gmul gzero (f (x + 1)) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hx0 : x - 0 = x := by omega
      rw [hid1, hid2, gzero_gadd, gadd_gzero, hx0]
  · subst ha; subst hb
    refine ⟨-1, ⟨by omega, by omega⟩, c, ?_, fun f x => ?_⟩
    · rw [hz0, Q.zero_add, Q.zero_add] at hnorm
      exact hnorm
    · simp only [walk]
      have hid1 : gmul gzero (f (x - 1)) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hid2 : gmul gzero (f x) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hxm1 : x - -1 = x + 1 := by omega
      rw [hid1, hid2, gzero_gadd, gzero_gadd, hxm1]

/-! ## 2. Deterministic 1-branch shift graph `detShiftGraph` has `b1 = 0` and trivial `H1Class` -/

/-- Modular shift `x ↦ (x + step) mod p` on `Fin p` (`0 < p`). -/
def modShift (p : Nat) (hp : 0 < p) (x : Fin p) (step : Int) : Fin p :=
  have hp_int : (0 : Int) < (p : Int) := by omega
  have hnonneg : 0 ≤ ((x.val : Int) + step) % (p : Int) :=
    Int.emod_nonneg _ (by omega)
  have hlt : ((x.val : Int) + step) % (p : Int) < (p : Int) :=
    Int.emod_lt_of_pos _ hp_int
  ⟨(((x.val : Int) + step) % (p : Int)).toNat, by omega⟩

private theorem modShift_val_int (p : Nat) (hp : 0 < p) (x : Fin p) (step : Int) :
    (((modShift p hp x step).val : Nat) : Int) = ((x.val : Int) + step) % (p : Int) := by
  unfold modShift
  dsimp only
  have hnonneg : 0 ≤ ((x.val : Int) + step) % (p : Int) :=
    Int.emod_nonneg _ (by omega)
  exact Int.toNat_of_nonneg hnonneg

private theorem modShift_zero (p : Nat) (hp : 0 < p) (x : Fin p) :
    modShift p hp x 0 = x := by
  apply Fin.ext
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [modShift_val_int]
  have hxlt : (x.val : Int) < (p : Int) := by have := x.isLt; omega
  rw [Int.add_zero, Int.emod_eq_of_lt (by omega) hxlt]

private theorem modShift_add (p : Nat) (hp : 0 < p) (x : Fin p) (s1 s2 : Int) :
    modShift p hp (modShift p hp x s1) s2 = modShift p hp x (s1 + s2) := by
  apply Fin.ext
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [modShift_val_int, modShift_val_int, modShift_val_int]
  rw [Int.add_emod (((x.val : Int) + s1) % (p : Int)) s2 (p : Int), Int.emod_emod,
    ← Int.add_emod, Int.add_assoc]

/-- Trajectory position `(x0 + t * d) mod p` at time `t`. -/
def shiftPos (p : Nat) (hp : 0 < p) (x0 : Fin p) (t : Nat) (d : Int) : Fin p :=
  modShift p hp x0 ((t : Int) * d)

/-- Initial residue `(x - t * d) mod p` of site `x` at time `t`. -/
def initSiteAt (p : Nat) (hp : 0 < p) (x : Fin p) (t : Nat) (d : Int) : Fin p :=
  modShift p hp x (- ((t : Int) * d))

private theorem initSiteAt_shiftPos (p : Nat) (hp : 0 < p) (x0 : Fin p) (t : Nat) (d : Int) :
    initSiteAt p hp (shiftPos p hp x0 t d) t d = x0 := by
  unfold initSiteAt shiftPos
  rw [modShift_add]
  have hz : (t : Int) * d + -((t : Int) * d) = 0 := by omega
  rw [hz, modShift_zero]

private theorem shiftPos_initSiteAt (p : Nat) (hp : 0 < p) (x : Fin p) (t : Nat) (d : Int) :
    shiftPos p hp (initSiteAt p hp x t d) t d = x := by
  unfold initSiteAt shiftPos
  rw [modShift_add]
  have hz : -((t : Int) * d) + (t : Int) * d = 0 := by omega
  rw [hz, modShift_zero]

private theorem shiftPos_succ (p : Nat) (hp : 0 < p) (x0 : Fin p) (t : Nat) (d : Int) :
    modShift p hp (shiftPos p hp x0 t d) d = shiftPos p hp x0 (t + 1) d := by
  unfold shiftPos
  rw [modShift_add]
  have hid : (t : Int) * d + d = ((t + 1 : Nat) : Int) * d := by
    have hc : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
    rw [hc, Int.add_mul, Int.one_mul]
  rw [hid]

private theorem vert_lt {p T t : Nat} (ht : t ≤ T) (x : Fin p) :
    t * p + x.val < (T + 1) * p := by
  have h1 : t * p + x.val < t * p + p := Nat.add_lt_add_left x.isLt (t * p)
  have h2 : t * p + p = (t + 1) * p := by rw [Nat.succ_mul]
  have h3 : (t + 1) * p ≤ (T + 1) * p := Nat.mul_le_mul_right p (Nat.succ_le_succ ht)
  omega

private theorem link_lt {p T s : Nat} (hs : s < T) (x : Fin p) :
    s * p + x.val < T * p := by
  have h1 : s * p + x.val < s * p + p := Nat.add_lt_add_left x.isLt (s * p)
  have h2 : s * p + p = (s + 1) * p := by rw [Nat.succ_mul]
  have h3 : (s + 1) * p ≤ T * p := Nat.mul_le_mul_right p hs
  omega

private theorem div_lt_of_lt_mul {a k p : Nat} (_hp : 0 < p) (hlt : a < k * p) :
    a / p < k := by
  if hge : k ≤ a / p then
    have hmul : k * p ≤ (a / p) * p := Nat.mul_le_mul_right p hge
    have hdiv : (a / p) * p + a % p = a := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod a p
    omega
  else
    omega

/-- Time-sliced deterministic shift graph on `Fin p` over `T` steps: `(T + 1) * p` vertices and
`T * p` links carrying `(s, x) → (s + 1, (x + d) mod p)`. -/
def detShiftGraph (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :
    Graph ((T + 1) * p) (T * p) where
  src e :=
    let s := e.val / p
    let x : Fin p := ⟨e.val % p, Nat.mod_lt e.val hp⟩
    have hs : s < T := div_lt_of_lt_mul hp e.isLt
    ⟨s * p + x.val, vert_lt (Nat.le_of_lt hs) x⟩
  tgt e :=
    let s := e.val / p
    let x : Fin p := ⟨e.val % p, Nat.mod_lt e.val hp⟩
    have hs : s < T := div_lt_of_lt_mul hp e.isLt
    ⟨(s + 1) * p + (modShift p hp x d).val, vert_lt hs (modShift p hp x d)⟩
  w := fun _ => 0

/-- Trajectory invariant `x0(v) : Fin p` assigning every vertex `v` its time-`0` ancestor. -/
def detRootFin (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) : Fin p :=
  initSiteAt p hp ⟨v.val % p, Nat.mod_lt v.val hp⟩ (v.val / p) d

/-- Time-`0` root vertex `0 * p + x0(v) < p` in `Fin ((T + 1) * p)`. -/
def detRootOf (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) : Fin ((T + 1) * p) :=
  let x0 := detRootFin p hp T d v
  ⟨x0.val, by
    have h0 : 0 * p + x0.val < (T + 1) * p := vert_lt (Nat.zero_le T) x0
    simpa using h0⟩

private theorem add_mul_div_right_local (t p r : Nat) (hp : 0 < p) (hr : r < p) :
    (t * p + r) / p = t := by
  have h1 : (r + t * p) / p = r / p + t := Nat.add_mul_div_right r t hp
  have hr0 : r / p = 0 := Nat.div_eq_of_lt hr
  rw [Nat.add_comm] at h1
  omega

private theorem add_mul_mod_right_local (t p r : Nat) (hr : r < p) :
    (t * p + r) % p = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hr

private theorem detRootFin_mk (p : Nat) (hp : 0 < p) (T t : Nat) (ht : t ≤ T)
    (d : Int) (x : Fin p) :
    detRootFin p hp T d ⟨t * p + x.val, vert_lt ht x⟩ = initSiteAt p hp x t d := by
  unfold detRootFin
  dsimp only
  have hdiv : (t * p + x.val) / p = t := add_mul_div_right_local t p x.val hp x.isLt
  have hmod : (⟨(t * p + x.val) % p, Nat.mod_lt _ hp⟩ : Fin p) = x := by
    apply Fin.ext
    exact add_mul_mod_right_local t p x.val x.isLt
  rw [hdiv, hmod]

theorem detRootOf_same_link (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (e : Fin (T * p)) :
    detRootOf p hp T d ((detShiftGraph p hp T d).src e) =
      detRootOf p hp T d ((detShiftGraph p hp T d).tgt e) := by
  let s := e.val / p
  let x : Fin p := ⟨e.val % p, Nat.mod_lt e.val hp⟩
  have hs : s < T := div_lt_of_lt_mul hp e.isLt
  unfold detRootOf
  apply Fin.ext
  dsimp only [detShiftGraph]
  rw [detRootFin_mk p hp T s (Nat.le_of_lt hs) d x,
      detRootFin_mk p hp T (s + 1) hs d (modShift p hp x d)]
  have hx : x = shiftPos p hp (initSiteAt p hp x s d) s d :=
    (shiftPos_initSiteAt p hp x s d).symm
  have hstep : modShift p hp x d = shiftPos p hp (initSiteAt p hp x s d) (s + 1) d := by
    conv => lhs; rw [hx]
    exact shiftPos_succ p hp (initSiteAt p hp x s d) s d
  rw [hstep, initSiteAt_shiftPos]

theorem detRootOf_walk_invariant (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    {u v : Fin ((T + 1) * p)} (wlk : Walk (detShiftGraph p hp T d) u v) :
    detRootOf p hp T d u = detRootOf p hp T d v := by
  induction wlk with
  | nil _ => rfl
  | fwd e _ ih => exact (detRootOf_same_link p hp T d e).trans ih
  | bwd e _ ih => exact (detRootOf_same_link p hp T d e).symm.trans ih

/-- Single step of `trajWalk` from slice `t` to slice `t + 1` (`t < T`). -/
def trajStepWalk (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) (x0 : Fin p)
    (t : Nat) (ht : t < T) :
    Walk (detShiftGraph p hp T d)
      ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt (Nat.le_of_lt ht) (shiftPos p hp x0 t d)⟩
      ⟨(t + 1) * p + (shiftPos p hp x0 (t + 1) d).val,
        vert_lt ht (shiftPos p hp x0 (t + 1) d)⟩ :=
  let xt := shiftPos p hp x0 t d
  let e : Fin (T * p) := ⟨t * p + xt.val, link_lt ht xt⟩
  have hsrc : (detShiftGraph p hp T d).src e =
      ⟨t * p + xt.val, vert_lt (Nat.le_of_lt ht) xt⟩ := by
    apply Fin.ext
    dsimp only [detShiftGraph, e]
    have hdiv : (t * p + xt.val) / p = t := add_mul_div_right_local t p xt.val hp xt.isLt
    have hmod : (t * p + xt.val) % p = xt.val := add_mul_mod_right_local t p xt.val xt.isLt
    rw [hdiv, hmod]
  have htgt : (detShiftGraph p hp T d).tgt e =
      ⟨(t + 1) * p + (shiftPos p hp x0 (t + 1) d).val,
        vert_lt ht (shiftPos p hp x0 (t + 1) d)⟩ := by
    apply Fin.ext
    dsimp only [detShiftGraph, e]
    have hdiv : (t * p + xt.val) / p = t := add_mul_div_right_local t p xt.val hp xt.isLt
    have hmod : (⟨(t * p + xt.val) % p, Nat.mod_lt _ hp⟩ : Fin p) = xt := by
      apply Fin.ext
      exact add_mul_mod_right_local t p xt.val xt.isLt
    rw [hdiv, hmod, shiftPos_succ p hp x0 t d]
  hsrc ▸ (htgt ▸ Walk.fwd (G := detShiftGraph p hp T d) e (Walk.nil _))

/-- Constructive trajectory walk from `(0, x0)` to `(t, shiftPos x0 t d)` in `detShiftGraph`. -/
def trajWalk (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) (x0 : Fin p) :
    (t : Nat) → (ht : t ≤ T) →
      Walk (detShiftGraph p hp T d)
        ⟨x0.val, by have h0 := vert_lt (T := T) (Nat.zero_le T) x0; simpa using h0⟩
        ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩
  | 0, ht => by
      have hz : shiftPos p hp x0 0 d = x0 := by
        unfold shiftPos
        simpa using modShift_zero p hp x0
      have hv : (⟨0 * p + (shiftPos p hp x0 0 d).val, vert_lt ht (shiftPos p hp x0 0 d)⟩ :
          Fin ((T + 1) * p)) =
          ⟨x0.val, by have h0 := vert_lt (T := T) (Nat.zero_le T) x0; simpa using h0⟩ := by
        apply Fin.ext
        dsimp only
        rw [hz]
        omega
      exact hv ▸ Walk.nil _
  | t + 1, ht =>
      Walk.append (trajWalk p hp T d x0 t (Nat.le_of_lt ht)) (trajStepWalk p hp T d x0 t ht)

private theorem vert_eq_traj (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) :
    (⟨(v.val / p) * p + (shiftPos p hp (detRootFin p hp T d v) (v.val / p) d).val,
      vert_lt (Nat.le_of_lt_succ (div_lt_of_lt_mul hp v.isLt))
        (shiftPos p hp (detRootFin p hp T d v) (v.val / p) d)⟩ :
        Fin ((T + 1) * p)) = v := by
  apply Fin.ext
  dsimp only [detRootFin]
  rw [shiftPos_initSiteAt p hp ⟨v.val % p, Nat.mod_lt v.val hp⟩ (v.val / p) d]
  dsimp only
  rw [Nat.mul_comm (v.val / p) p]
  exact Nat.div_add_mod v.val p

/-- Transport the target endpoint of a walk along an equality of places. -/
def castWalkTgt {n m : Nat} {G : Graph n m} {r v1 v2 : Fin n}
    (h : v1 = v2) (wlk : Walk G r v1) : Walk G r v2 :=
  h ▸ wlk

/-- Forest route from `detRootOf v` to `v` in `detShiftGraph`. -/
def detTreeRoute (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) :
    Walk (detShiftGraph p hp T d) (detRootOf p hp T d v) v :=
  castWalkTgt (vert_eq_traj p hp T d v)
    (trajWalk p hp T d (detRootFin p hp T d v) (v.val / p)
      (Nat.le_of_lt_succ (div_lt_of_lt_mul hp v.isLt)))

private theorem usesOnlyForest_none {n m k : Nat} {G : Graph n m}
    {u v : Fin n} (wlk : Walk G u v) :
    usesOnlyForest (fun _ : Fin m => (none : Option (Fin k))) wlk = true := by
  induction wlk with
  | nil _ => rfl
  | fwd _ _ ih => simp [usesOnlyForest, ih]
  | bwd _ _ ih => simp [usesOnlyForest, ih]

private theorem isCompMin_detShiftGraph (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) :
    isCompMin (detShiftGraph p hp T d) v = decide (v.val < p) := by
  by_cases hv : v.val < p
  · rw [decide_eq_true hv]
    refine (isCompMin_iff _ v).mpr fun u ⟨wlk⟩ => ?_
    by_cases hu : u.val < p
    · have hroot := detRootOf_walk_invariant p hp T d wlk
      have hrv : (detRootOf p hp T d v).val = v.val := by
        unfold detRootOf detRootFin initSiteAt
        dsimp only
        have hdiv : v.val / p = 0 := Nat.div_eq_of_lt hv
        have hmod : v.val % p = v.val := Nat.mod_eq_of_lt hv
        simp only [hdiv, hmod]
        have hz : -(((0 : Nat) : Int) * d) = 0 := by omega
        rw [hz, modShift_zero]
      have hru : (detRootOf p hp T d u).val = u.val := by
        unfold detRootOf detRootFin initSiteAt
        dsimp only
        have hdiv : u.val / p = 0 := Nat.div_eq_of_lt hu
        have hmod : u.val % p = u.val := Nat.mod_eq_of_lt hu
        simp only [hdiv, hmod]
        have hz : -(((0 : Nat) : Int) * d) = 0 := by omega
        rw [hz, modShift_zero]
      have hval := congrArg Fin.val hroot
      omega
    · omega
  · rw [decide_eq_false hv]
    cases hb : isCompMin (detShiftGraph p hp T d) v
    · rfl
    · have hmin := (isCompMin_iff _ v).mp hb
      have hw : Nonempty (Walk (detShiftGraph p hp T d) v (detRootOf p hp T d v)) :=
        ⟨Walk.reverse (detTreeRoute p hp T d v)⟩
      have hle := hmin (detRootOf p hp T d v) hw
      have hlt : (detRootOf p hp T d v).val < p := by
        unfold detRootOf
        exact (detRootFin p hp T d v).isLt
      omega

private theorem finCount_lt_prefix :
    ∀ (k off p : Nat),
      finCount k (fun i : Fin k => decide (off + i.val < p)) =
        (if k ≤ p - off then k else p - off)
  | 0, off, p => by simp [finCount]
  | k + 1, off, p => by
      simp only [finCount]
      have hshift :
          (fun i : Fin k => decide (off + (i.val + 1) < p)) =
            (fun i : Fin k => decide ((off + 1) + i.val < p)) := by
        funext i
        have heq : off + (i.val + 1) = (off + 1) + i.val := by omega
        rw [heq]
      rw [hshift, finCount_lt_prefix k (off + 1) p]
      change (if decide (off + 0 < p) = true then 1 else 0) +
          (if k ≤ p - (off + 1) then k else p - (off + 1)) =
          (if k + 1 ≤ p - off then k + 1 else p - off)
      by_cases hoff : off < p
      · rw [decide_eq_true (by omega : off + 0 < p), if_pos rfl]
        by_cases hk : k ≤ p - (off + 1) <;> by_cases hk1 : k + 1 ≤ p - off
        · rw [if_pos hk, if_pos hk1]; omega
        · rw [if_pos hk, if_neg hk1]; omega
        · rw [if_neg hk, if_pos hk1]; omega
        · rw [if_neg hk, if_neg hk1]; omega
      · rw [decide_eq_false (by omega : ¬ (off + 0 < p)), if_neg Bool.false_ne_true]
        have hz1 : p - (off + 1) = 0 := by omega
        have hz2 : p - off = 0 := by omega
        rw [hz1, hz2, if_neg (by omega : ¬ (k + 1 ≤ 0))]
        by_cases hk0 : k ≤ 0
        · rw [if_pos hk0]; omega
        · rw [if_neg hk0]

/-- Connected-component count of `detShiftGraph p hp T d` equals `p` (one isolated chain per
initial residue in `Fin p`). -/
theorem detShiftGraph_compCount (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :
    compCount (detShiftGraph p hp T d) = p := by
  unfold compCount
  have hpred : isCompMin (detShiftGraph p hp T d) =
      (fun v : Fin ((T + 1) * p) => decide (0 + v.val < p)) := by
    funext v
    rw [isCompMin_detShiftGraph, Nat.zero_add]
  rw [hpred, finCount_lt_prefix ((T + 1) * p) 0 p, Nat.sub_zero]
  have hle : p ≤ (T + 1) * p := by
    have h1 : 1 * p ≤ (T + 1) * p := Nat.mul_le_mul_right p (Nat.succ_le_succ (Nat.zero_le T))
    omega
  by_cases hcond : (T + 1) * p ≤ p
  · rw [if_pos hcond]; omega
  · rw [if_neg hcond]

private theorem walk_fwd_heq {n m : Nat} {G : Graph n m}
    {e1 e2 : Fin m} {u1 v1 u2 v2 : Fin n}
    {s1 : G.src e1 = u1} {t1 : G.tgt e1 = v1}
    {s2 : G.src e2 = u2} {t2 : G.tgt e2 = v2}
    (he : e1 = e2) (hu : u1 = u2) (hv : v1 = v2) :
    HEq (s1 ▸ (t1 ▸ Walk.fwd e1 (Walk.nil (G.tgt e1))) : Walk G u1 v1)
        (s2 ▸ (t2 ▸ Walk.fwd e2 (Walk.nil (G.tgt e2))) : Walk G u2 v2) := by
  cases he
  cases hu
  cases hv
  cases s1
  cases t1
  rfl

private theorem detTreeRoute_traj_heq (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (x0 : Fin p) (t : Nat) (ht : t ≤ T) :
    HEq (detTreeRoute p hp T d
          ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩)
        (trajWalk p hp T d x0 t ht) := by
  unfold detTreeRoute
  have hdiv : (t * p + (shiftPos p hp x0 t d).val) / p = t :=
    add_mul_div_right_local t p _ hp (shiftPos p hp x0 t d).isLt
  have hr : detRootFin p hp T d
      ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩ = x0 := by
    rw [detRootFin_mk p hp T t ht d (shiftPos p hp x0 t d), initSiteAt_shiftPos]
  let v : Fin ((T + 1) * p) := ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩
  have hlt_div : v.val / p ≤ T :=
    Nat.le_of_lt_succ (div_lt_of_lt_mul hp v.isLt)
  have hvt := vert_eq_traj p hp T d v
  change HEq (castWalkTgt hvt (trajWalk p hp T d (detRootFin p hp T d v) (v.val / p) hlt_div))
    (trajWalk p hp T d x0 t ht)
  revert hlt_div hvt
  change ∀ (hlt_div : (t * p + (shiftPos p hp x0 t d).val) / p ≤ T)
    (hvt : (⟨((t * p + (shiftPos p hp x0 t d).val) / p) * p +
      (shiftPos p hp
        (detRootFin p hp T d ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht _⟩)
        ((t * p + (shiftPos p hp x0 t d).val) / p) d).val,
      vert_lt hlt_div _⟩ : Fin ((T + 1) * p)) =
      ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩),
    HEq (castWalkTgt hvt
      (trajWalk p hp T d
        (detRootFin p hp T d ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht _⟩)
        ((t * p + (shiftPos p hp x0 t d).val) / p) hlt_div))
      (trajWalk p hp T d x0 t ht)
  generalize (t * p + (shiftPos p hp x0 t d).val) / p = q at hdiv
  generalize detRootFin p hp T d
    ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩ = r at hr
  subst hdiv
  subst hr
  intro hlt_div hvt
  have hht : hlt_div = ht := Subsingleton.elim _ _
  subst hht
  rw [Subsingleton.elim hvt rfl]
  exact HEq.rfl

private theorem castWalk_heq {n m : Nat} {G : Graph n m}
    {r1 r2 v : Fin n} (h : r1 = r2) (wlk : Walk G r2 v) :
    HEq (castWalk h wlk) wlk := by
  cases h
  exact HEq.rfl

private theorem walk_append_left_heq {n m : Nat} {G : Graph n m}
    {r1 r2 u v : Fin n} {w1 : Walk G r1 u} {w2 : Walk G r2 u}
    (hr : r1 = r2) (hw : HEq w1 w2) (step : Walk G u v) :
    HEq (Walk.append w1 step) (Walk.append w2 step) := by
  cases hr
  cases hw
  exact HEq.rfl

private theorem detTreeRoute_step_aux (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (e : Fin (T * p)) (u_src u_tgt : Fin ((T + 1) * p))
    (hs_src : (detShiftGraph p hp T d).src e = u_src)
    (hs_tgt : (detShiftGraph p hp T d).tgt e = u_tgt)
    (hsame : detRootOf p hp T d u_src = detRootOf p hp T d u_tgt) :
    detTreeRoute p hp T d u_tgt =
      Walk.append
        (castWalk hsame.symm (detTreeRoute p hp T d u_src))
        (hs_src ▸ (hs_tgt ▸ Walk.fwd e (Walk.nil ((detShiftGraph p hp T d).tgt e)))) := by
  let s := e.val / p
  let x : Fin p := ⟨e.val % p, Nat.mod_lt e.val hp⟩
  have hs' : s < T := div_lt_of_lt_mul hp e.isLt
  let x0 := initSiteAt p hp x s d
  have he_eq' : e = ⟨s * p + x.val, link_lt hs' x⟩ := by
    apply Fin.ext
    dsimp only [s, x]
    rw [Nat.mul_comm (e.val / p) p]
    exact (Nat.div_add_mod e.val p).symm
  have hx_eq' : x = shiftPos p hp x0 s d :=
    (shiftPos_initSiteAt p hp x s d).symm
  have hu_src_eq : u_src = ⟨s * p + (shiftPos p hp x0 s d).val,
      vert_lt (Nat.le_of_lt hs') (shiftPos p hp x0 s d)⟩ := by
    rw [← hs_src]
    apply Fin.ext
    change s * p + x.val = s * p + (shiftPos p hp x0 s d).val
    rw [hx_eq']
  have hu_tgt_eq : u_tgt = ⟨(s + 1) * p + (shiftPos p hp x0 (s + 1) d).val,
      vert_lt hs' (shiftPos p hp x0 (s + 1) d)⟩ := by
    rw [← hs_tgt]
    apply Fin.ext
    change (s + 1) * p + (modShift p hp x d).val = (s + 1) * p + (shiftPos p hp x0 (s + 1) d).val
    rw [hx_eq', shiftPos_succ p hp x0 s d]
  have he_traj : e = ⟨s * p + (shiftPos p hp x0 s d).val,
      link_lt hs' (shiftPos p hp x0 s d)⟩ := by
    apply Fin.ext
    rw [he_eq', ← hx_eq']
  subst hu_src_eq
  subst hu_tgt_eq
  revert hs_src hs_tgt hsame
  rw [he_traj]
  intro hs_src hs_tgt hsame
  apply eq_of_heq
  refine HEq.trans (detTreeRoute_traj_heq p hp T d x0 (s + 1) hs') ?_
  dsimp only [trajWalk]
  have hleft :
      HEq (castWalk hsame.symm
            (detTreeRoute p hp T d
              ⟨s * p + (shiftPos p hp x0 s d).val,
                vert_lt (Nat.le_of_lt hs') (shiftPos p hp x0 s d)⟩))
          (trajWalk p hp T d x0 s (Nat.le_of_lt hs')) :=
    HEq.trans (castWalk_heq hsame.symm _)
      (detTreeRoute_traj_heq p hp T d x0 s (Nat.le_of_lt hs'))
  have hstep_eq :
      (hs_src ▸ (hs_tgt ▸ Walk.fwd
        ⟨s * p + (shiftPos p hp x0 s d).val, link_lt hs' (shiftPos p hp x0 s d)⟩
        (Walk.nil _)) :
        Walk (detShiftGraph p hp T d)
          ⟨s * p + (shiftPos p hp x0 s d).val, vert_lt (Nat.le_of_lt hs') _⟩
          ⟨(s + 1) * p + (shiftPos p hp x0 (s + 1) d).val, vert_lt hs' _⟩) =
      trajStepWalk p hp T d x0 s hs' := by
    unfold trajStepWalk
    exact eq_of_heq (walk_fwd_heq rfl rfl rfl)
  rw [hstep_eq]
  have hr_eq :
      (⟨x0.val, by have h0 := vert_lt (T := T) (Nat.zero_le T) x0; simpa using h0⟩ :
        Fin ((T + 1) * p)) =
      detRootOf p hp T d
        ⟨(s + 1) * p + (shiftPos p hp x0 (s + 1) d).val,
          vert_lt hs' (shiftPos p hp x0 (s + 1) d)⟩ := by
    unfold detRootOf
    apply Fin.ext
    dsimp only
    rw [detRootFin_mk p hp T (s + 1) hs' d (shiftPos p hp x0 (s + 1) d), initSiteAt_shiftPos]
  exact walk_append_left_heq hr_eq hleft.symm (trajStepWalk p hp T d x0 s hs')

private theorem detTreeRoute_step (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (e : Fin (T * p)) :
    detTreeRoute p hp T d ((detShiftGraph p hp T d).tgt e) =
      Walk.append
        (castWalk (detRootOf_same_link p hp T d e).symm
          (detTreeRoute p hp T d ((detShiftGraph p hp T d).src e)))
        (Walk.fwd e (Walk.nil ((detShiftGraph p hp T d).tgt e))) :=
  detTreeRoute_step_aux p hp T d e _ _ rfl rfl (detRootOf_same_link p hp T d e)

/-- Constructive chord-free spanning forest (`c = p`, `k = 0`) on `detShiftGraph p hp T d`. -/
def detShiftForest (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :
    SpanningForestData (detShiftGraph p hp T d) p 0 where
  comp_eq := (detShiftGraph_compCount p hp T d).symm
  rank_eq := by rw [Nat.succ_mul]; omega
  rootOf := detRootOf p hp T d
  sameRoot := detRootOf_same_link p hp T d
  treeRoute := detTreeRoute p hp T d
  chordLink := fun i => Fin.elim0 i
  chordLookup := fun _ => none
  chordLookup_chordLink := fun i => Fin.elim0 i
  chordLink_of_some := fun _ i _ => Fin.elim0 i
  treeRoute_forest := fun v => usesOnlyForest_none (detTreeRoute p hp T d v)
  forest_tree_step := fun e _ => Or.inl (detTreeRoute_step p hp T d e)

/-- Explicit bijection `H1Class (detShiftGraph p hp T d) ↔ (Fin 0 → Int)` of cycle rank `0`. -/
def detShift_h1_bij (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :
    Bij (H1Class (detShiftGraph p hp T d)) (Fin 0 → Int) :=
  h1_chord_basis_bij (detShiftForest p hp T d)

/-- Every 1-cochain on `detShiftGraph p hp T d` represents `zeroClass` in `H1Class`. -/
theorem detShiftGraph_all_h1_zero (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (w : Cochain1 (T * p)) :
    classOf (detShiftGraph p hp T d) w = zeroClass (detShiftGraph p hp T d) := by
  let B := detShift_h1_bij p hp T d
  have hfun : B.fwd (classOf (detShiftGraph p hp T d) w) =
      B.fwd (zeroClass (detShiftGraph p hp T d)) := by
    funext i
    exact Fin.elim0 i
  calc classOf (detShiftGraph p hp T d) w
      = B.bwd (B.fwd (classOf (detShiftGraph p hp T d) w)) := (B.bwd_fwd _).symm
    _ = B.bwd (B.fwd (zeroClass (detShiftGraph p hp T d))) := by rw [hfun]
    _ = zeroClass (detShiftGraph p hp T d) := B.bwd_fwd _

/-- Every integer link tally on `detShiftGraph p hp T d` is exact (`w = d0 φ`). -/
theorem detShiftGraph_every_tally_exact (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (w : Cochain1 (T * p)) :
    Exact { (detShiftGraph p hp T d) with w := w } := by
  have hcls := detShiftGraph_all_h1_zero p hp T d w
  obtain ⟨φ, hφ⟩ := Quotient.exact hcls
  refine ⟨φ, fun e => ?_⟩
  have he := hφ e
  simp only [zeroCochain1, coboundary0, detShiftGraph] at he ⊢
  omega

/-! ## 3. Unitary two-component Pythagorean spinor/coin walk and diamond `H1Class ≠ 0` -/

/-- Two-component Gaussian-rational lattice state `Int → G × G`. -/
abbrev TwoCompState : Type := Int → G × G

def c35 : G := ⟨3 / 5, 0⟩
def s45 : G := ⟨4 / 5, 0⟩
def ms45 : G := ⟨-(4 / 5), 0⟩

/-- Exact Gaussian-rational Pythagorean coin `[[3/5, 4/5], [-4/5, 3/5]]`. -/
def pythCoin (uv : G × G) : G × G :=
  (gadd (gmul c35 uv.1) (gmul s45 uv.2),
   gadd (gmul ms45 uv.1) (gmul c35 uv.2))

/-- Adjoint coin `[[3/5, -4/5], [4/5, 3/5]]`. -/
def adjPythCoin (uv : G × G) : G × G :=
  (gadd (gmul c35 uv.1) (gmul ms45 uv.2),
   gadd (gmul s45 uv.1) (gmul c35 uv.2))

private theorem orth_pair_sq (c s a b : Q) (h1 : c * c + s * s = 1) :
    (c * a + s * b) * (c * a + s * b) + (-s * a + c * b) * (-s * a + c * b) =
      a * a + b * b := by
  calc (c * a + s * b) * (c * a + s * b) + (-s * a + c * b) * (-s * a + c * b)
      = (c * c + s * s) * (a * a + b * b) := by rat_ring
    _ = 1 * (a * a + b * b) := by rw [h1]
    _ = a * a + b * b := Q.one_mul _

private theorem add_four_rearrange (p1 q1 p2 q2 : Q) :
    (p1 + q1) + (p2 + q2) = (p1 + p2) + (q1 + q2) := by
  rat_ring

/-- Local norm conservation of `pythCoin`: `|u'|^2 + |v'|^2 = |u|^2 + |v|^2`. -/
theorem pythCoin_preserves_norm (uv : G × G) :
    gnorm (pythCoin uv).1 + gnorm (pythCoin uv).2 = gnorm uv.1 + gnorm uv.2 := by
  rcases uv with ⟨⟨ur, ui⟩, ⟨vr, vi⟩⟩
  have h9_16 : (3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5) = 1 := by decide +kernel
  unfold pythCoin gnorm gadd gmul c35 s45 ms45
  dsimp only
  simp only [Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  rw [add_four_rearrange, orth_pair_sq (3 / 5) (4 / 5) ur vr h9_16,
      orth_pair_sq (3 / 5) (4 / 5) ui vi h9_16, add_four_rearrange]

theorem adjPythCoin_pythCoin (uv : G × G) : adjPythCoin (pythCoin uv) = uv := by
  rcases uv with ⟨⟨ur, ui⟩, ⟨vr, vi⟩⟩
  have h9_16 : (3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5) = 1 := by decide +kernel
  have hcross : (3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5) = 0 := by decide +kernel
  unfold adjPythCoin pythCoin gadd gmul c35 s45 ms45
  dsimp only
  apply Prod.ext
  · apply gaussian_ext <;> dsimp only
    · calc 3 / 5 * (3 / 5 * ur - 0 * ui + (4 / 5 * vr - 0 * vi)) -
            0 * (3 / 5 * ui + 0 * ur + (4 / 5 * vi + 0 * vr)) +
            (-(4 / 5) * (-(4 / 5) * ur - 0 * ui + (3 / 5 * vr - 0 * vi)) -
            0 * (-(4 / 5) * ui + 0 * ur + (3 / 5 * vi + 0 * vr)))
          = ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * ur +
            ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * vr := by rat_ring
        _ = 1 * ur + 0 * vr := by rw [h9_16, hcross]
        _ = ur := by rat_ring
    · calc 3 / 5 * (3 / 5 * ui + 0 * ur + (4 / 5 * vi + 0 * vr)) +
            0 * (3 / 5 * ur - 0 * ui + (4 / 5 * vr - 0 * vi)) +
            (-(4 / 5) * (-(4 / 5) * ui + 0 * ur + (3 / 5 * vi + 0 * vr)) +
            0 * (-(4 / 5) * ur - 0 * ui + (3 / 5 * vr - 0 * vi)))
          = ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * ui +
            ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * vi := by rat_ring
        _ = 1 * ui + 0 * vi := by rw [h9_16, hcross]
        _ = ui := by rat_ring
  · apply gaussian_ext <;> dsimp only
    · calc 4 / 5 * (3 / 5 * ur - 0 * ui + (4 / 5 * vr - 0 * vi)) -
            0 * (3 / 5 * ui + 0 * ur + (4 / 5 * vi + 0 * vr)) +
            (3 / 5 * (-(4 / 5) * ur - 0 * ui + (3 / 5 * vr - 0 * vi)) -
            0 * (-(4 / 5) * ui + 0 * ur + (3 / 5 * vi + 0 * vr)))
          = ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * ur +
            ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * vr := by rat_ring
        _ = 0 * ur + 1 * vr := by rw [hcross, h9_16]
        _ = vr := by rat_ring
    · calc 4 / 5 * (3 / 5 * ui + 0 * ur + (4 / 5 * vi + 0 * vr)) +
            0 * (3 / 5 * ur - 0 * ui + (4 / 5 * vr - 0 * vi)) +
            (3 / 5 * (-(4 / 5) * ui + 0 * ur + (3 / 5 * vi + 0 * vr)) +
            0 * (-(4 / 5) * ur - 0 * ui + (3 / 5 * vr - 0 * vi)))
          = ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * ui +
            ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * vi := by rat_ring
        _ = 0 * ui + 1 * vi := by rw [hcross, h9_16]
        _ = vi := by rat_ring

theorem pythCoin_adjPythCoin (uv : G × G) : pythCoin (adjPythCoin uv) = uv := by
  rcases uv with ⟨⟨ur, ui⟩, ⟨vr, vi⟩⟩
  have h9_16 : (3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5) = 1 := by decide +kernel
  have hcross : (3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5) = 0 := by decide +kernel
  unfold pythCoin adjPythCoin gadd gmul c35 s45 ms45
  dsimp only
  apply Prod.ext
  · apply gaussian_ext <;> dsimp only
    · calc 3 / 5 * (3 / 5 * ur - 0 * ui + (-(4 / 5) * vr - 0 * vi)) -
            0 * (3 / 5 * ui + 0 * ur + (-(4 / 5) * vi + 0 * vr)) +
            (4 / 5 * (4 / 5 * ur - 0 * ui + (3 / 5 * vr - 0 * vi)) -
            0 * (4 / 5 * ui + 0 * ur + (3 / 5 * vi + 0 * vr)))
          = ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * ur +
            ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * vr := by rat_ring
        _ = 1 * ur + 0 * vr := by rw [h9_16, hcross]
        _ = ur := by rat_ring
    · calc 3 / 5 * (3 / 5 * ui + 0 * ur + (-(4 / 5) * vi + 0 * vr)) +
            0 * (3 / 5 * ur - 0 * ui + (-(4 / 5) * vr - 0 * vi)) +
            (4 / 5 * (4 / 5 * ui + 0 * ur + (3 / 5 * vi + 0 * vr)) +
            0 * (4 / 5 * ur - 0 * ui + (3 / 5 * vr - 0 * vi)))
          = ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * ui +
            ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * vi := by rat_ring
        _ = 1 * ui + 0 * vi := by rw [h9_16, hcross]
        _ = ui := by rat_ring
  · apply gaussian_ext <;> dsimp only
    · calc -(4 / 5) * (3 / 5 * ur - 0 * ui + (-(4 / 5) * vr - 0 * vi)) -
            0 * (3 / 5 * ui + 0 * ur + (-(4 / 5) * vi + 0 * vr)) +
            (3 / 5 * (4 / 5 * ur - 0 * ui + (3 / 5 * vr - 0 * vi)) -
            0 * (4 / 5 * ui + 0 * ur + (3 / 5 * vi + 0 * vr)))
          = ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * ur +
            ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * vr := by rat_ring
        _ = 0 * ur + 1 * vr := by rw [hcross, h9_16]
        _ = vr := by rat_ring
    · calc -(4 / 5) * (3 / 5 * ui + 0 * ur + (-(4 / 5) * vi + 0 * vr)) +
            0 * (3 / 5 * ur - 0 * ui + (-(4 / 5) * vr - 0 * vi)) +
            (3 / 5 * (4 / 5 * ui + 0 * ur + (3 / 5 * vi + 0 * vr)) +
            0 * (4 / 5 * ur - 0 * ui + (3 / 5 * vr - 0 * vi)))
          = ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * ui +
            ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * vi := by rat_ring
        _ = 0 * ui + 1 * vi := by rw [hcross, h9_16]
        _ = vi := by rat_ring

/-- Two-component coined walk: apply `pythCoin` at each site, then shift sector 1 right (`x - 1`)
and sector 2 left (`x + 1`). -/
def spinorWalk (ψ : TwoCompState) (x : Int) : G × G :=
  ((pythCoin (ψ (x - 1))).1, (pythCoin (ψ (x + 1))).2)

/-- Exact two-sided inverse / adjoint walk of `spinorWalk`. -/
def adjSpinorWalk (φ : TwoCompState) (y : Int) : G × G :=
  adjPythCoin ((φ (y + 1)).1, (φ (y - 1)).2)

theorem spinorWalk_periodic (p : Int) (ψ : TwoCompState)
    (hper : ∀ x : Int, ψ (x + p) = ψ x) (x : Int) :
    spinorWalk ψ (x + p) = spinorWalk ψ x := by
  unfold spinorWalk
  have e1 : x + p - 1 = (x - 1) + p := by omega
  have e2 : x + p + 1 = (x + 1) + p := by omega
  rw [e1, e2, hper (x - 1), hper (x + 1)]

/-- Left unitarity `U* U ψ = ψ` for EVERY two-component state `ψ` and site `y`. -/
theorem spinorWalk_left_unitary (ψ : TwoCompState) (y : Int) :
    adjSpinorWalk (spinorWalk ψ) y = ψ y := by
  unfold adjSpinorWalk spinorWalk
  have e1 : y + 1 - 1 = y := by omega
  have e2 : y - 1 + 1 = y := by omega
  rw [e1, e2]
  exact adjPythCoin_pythCoin (ψ y)

/-- Right unitarity `U U* φ = φ` for EVERY two-component state `φ` and site `x`. -/
theorem spinorWalk_right_unitary (φ : TwoCompState) (x : Int) :
    spinorWalk (adjSpinorWalk φ) x = φ x := by
  unfold spinorWalk adjSpinorWalk
  have e1 : x - 1 + 1 = x := by omega
  have e2 : x + 1 - 1 = x := by omega
  have h1 := congrArg Prod.fst (pythCoin_adjPythCoin ((φ x).1, (φ (x - 1 - 1)).2))
  have h2 := congrArg Prod.snd (pythCoin_adjPythCoin ((φ (x + 1 + 1)).1, (φ x).2))
  dsimp only at h1 h2
  apply Prod.ext
  · rw [e1]; exact h1
  · rw [e2]; exact h2

/-- Localized two-component point mass `(1, 0)` at residue `0` mod `p`. -/
def deltaSpinor (p : Int) (y : Int) : G × G :=
  if y % p = 0 then (gone, gzero) else (gzero, gzero)

/-- Unlike 1-component walks (`ScalarWalkNoMixing.no_mixing`), `spinorWalk` is unitary and splits
`deltaSpinor p` (`p ≥ 5`) across two distinct sites `x = 1` and `x = -1` in one step with
preserved total norm `9/25 + 16/25 = 1`. -/
theorem spinorWalk_nontrivial_mixing {p : Int} (hp : 5 ≤ p) :
    spinorWalk (deltaSpinor p) 1 = (c35, gzero) ∧
    spinorWalk (deltaSpinor p) (-1) = (gzero, ms45) ∧
    (spinorWalk (deltaSpinor p) 1).1 ≠ gzero ∧
    (spinorWalk (deltaSpinor p) (-1)).2 ≠ gzero ∧
    (gnorm (spinorWalk (deltaSpinor p) 1).1 + gnorm (spinorWalk (deltaSpinor p) 1).2) +
      (gnorm (spinorWalk (deltaSpinor p) (-1)).1 + gnorm (spinorWalk (deltaSpinor p) (-1)).2) = 1 := by
  have hd0 : deltaSpinor p 0 = (gone, gzero) := by simp [deltaSpinor]
  have hd2 : deltaSpinor p 2 = (gzero, gzero) := by
    simp only [deltaSpinor, if_neg (emod_ne_zero_of_pos (p := p) (k := 2) (by omega) (by omega))]
  have hdm2 : deltaSpinor p (-2) = (gzero, gzero) := by
    simp only [deltaSpinor, if_neg (emod_ne_zero_of_neg (p := p) (k := 2) (by omega) (by omega))]
  have hs1 : spinorWalk (deltaSpinor p) 1 = (c35, gzero) := by
    unfold spinorWalk
    have e1 : (1 : Int) - 1 = 0 := by omega
    have e2 : (1 : Int) + 1 = 2 := by omega
    rw [e1, e2, hd0, hd2]
    apply Prod.ext <;> (apply gaussian_ext <;> simp only [pythCoin, gadd, gmul, gone, gzero, c35, s45, ms45] <;> rat_ring)
  have hsm1 : spinorWalk (deltaSpinor p) (-1) = (gzero, ms45) := by
    unfold spinorWalk
    have e1 : (-1 : Int) - 1 = -2 := by omega
    have e2 : (-1 : Int) + 1 = 0 := by omega
    rw [e1, e2, hdm2, hd0]
    apply Prod.ext <;> (apply gaussian_ext <;> simp only [pythCoin, gadd, gmul, gone, gzero, c35, s45, ms45] <;> rat_ring)
  refine ⟨hs1, hsm1, ?_, ?_, ?_⟩
  · rw [hs1]; decide +kernel
  · rw [hsm1]; decide +kernel
  · rw [hs1, hsm1]; decide +kernel

/-- At step `2` (`p ≥ 5`), both active branches `(0 → +1 → 0)` and `(0 → -1 → 0)` recombine with
nonzero amplitudes `(-16/25, -12/25)` at `x = 0`, realizing a 4-vertex, 4-link diamond. -/
theorem spinorWalk_two_step_recombines {p : Int} (hp : 5 ≤ p) :
    spinorWalk (spinorWalk (deltaSpinor p)) 0 = (⟨-(16 / 25), 0⟩, ⟨-(12 / 25), 0⟩) := by
  obtain ⟨hs1, hsm1, _, _, _⟩ := spinorWalk_nontrivial_mixing hp
  change ((pythCoin (spinorWalk (deltaSpinor p) (0 - 1))).1,
          (pythCoin (spinorWalk (deltaSpinor p) (0 + 1))).2) = _
  have e1 : (0 : Int) - 1 = -1 := by omega
  have e2 : (0 : Int) + 1 = 1 := by omega
  rw [e1, e2, hsm1, hs1]
  apply Prod.ext <;>
    (apply gaussian_ext <;> simp only [pythCoin, gadd, gmul, gzero, c35, s45, ms45] <;> decide +kernel)

/-- Active 2-step diamond transition graph (`0 = (0,0)`, `1 = (1,-1)`, `2 = (1,+1)`, `3 = (2,0)`). -/
def spinorDiamondGraph : Graph 4 4 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
  tgt
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 3
  w := fun _ => 0

theorem spinorDiamond_compCount : compCount spinorDiamondGraph = 1 := by decide

/-- Constructive spanning tree of `spinorDiamondGraph` (`c = 1`, `k = 1` chord on link `3`). -/
def spinorDiamondForest : SpanningForestData spinorDiamondGraph 1 1 where
  comp_eq := spinorDiamond_compCount.symm
  rank_eq := rfl
  rootOf := fun _ => 0
  sameRoot := fun _ => rfl
  treeRoute
    | ⟨0, _⟩ => Walk.nil (G := spinorDiamondGraph) 0
    | ⟨1, _⟩ => Walk.fwd (G := spinorDiamondGraph) 0 (Walk.nil 1)
    | ⟨2, _⟩ => Walk.fwd (G := spinorDiamondGraph) 1 (Walk.nil 2)
    | ⟨3, _⟩ => Walk.fwd (G := spinorDiamondGraph) 0 (Walk.fwd (G := spinorDiamondGraph) 2 (Walk.nil 3))
  chordLink := fun _ => 3
  chordLookup := fun e => if e.val = 3 then some ⟨0, Nat.zero_lt_one⟩ else none
  chordLookup_chordLink := by decide
  chordLink_of_some := by decide
  treeRoute_forest := fun v =>
    match v with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  forest_tree_step := fun e hnone =>
    match e with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inl rfl
    | ⟨2, _⟩ => Or.inl rfl
    | ⟨3, _⟩ => False.elim (by simp only [↓reduceIte] at hnone; nomatch hnone)
    | ⟨q + 4, hlt⟩ => False.elim (by omega)

/-- Bijection `H1Class spinorDiamondGraph ↔ (Fin 1 → Int)` of cycle rank `1`. -/
def spinorDiamond_h1_bij : Bij (H1Class spinorDiamondGraph) (Fin 1 → Int) :=
  h1_chord_basis_bij spinorDiamondForest

/-- Non-exact link phase/tally cochain placing weight `1` on the recombining chord link `3`. -/
def spinorDiamondChordTally : Cochain1 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

/-- Unlike `detShiftGraph` (`H1Class = 0`), `spinorDiamondGraph` supports nonzero `H1Class`
interference holonomy (`chordTallies = 1 ≠ 0`), pricing `OWE-10601` as `NEEDED DER-14702`. -/
theorem spinorDiamond_nonzero_h1 :
    chordTallies spinorDiamondForest
      (classOf spinorDiamondGraph spinorDiamondChordTally) ⟨0, Nat.zero_lt_one⟩ = 1 ∧
    classOf spinorDiamondGraph spinorDiamondChordTally ≠ zeroClass spinorDiamondGraph := by
  have htally : chordTallies spinorDiamondForest
      (classOf spinorDiamondGraph spinorDiamondChordTally) ⟨0, Nat.zero_lt_one⟩ = 1 := by
    change tallyWith spinorDiamondChordTally (basisCycle spinorDiamondForest ⟨0, Nat.zero_lt_one⟩) = 1
    decide
  refine ⟨htally, ?_⟩
  intro heq
  have hz := congrArg (fun c => chordTallies spinorDiamondForest c ⟨0, Nat.zero_lt_one⟩) heq
  rw [htally, chordTallies_zeroClass] at hz
  omega

#print axioms scalar_unitary_walk_single_branch
#print axioms detRootOf_same_link
#print axioms detRootOf_walk_invariant
#print axioms detShiftGraph_compCount
#print axioms detShiftForest
#print axioms detShift_h1_bij
#print axioms detShiftGraph_all_h1_zero
#print axioms detShiftGraph_every_tally_exact
#print axioms pythCoin_preserves_norm
#print axioms adjPythCoin_pythCoin
#print axioms pythCoin_adjPythCoin
#print axioms spinorWalk_periodic
#print axioms spinorWalk_left_unitary
#print axioms spinorWalk_right_unitary
#print axioms spinorWalk_nontrivial_mixing
#print axioms spinorWalk_two_step_recombines
#print axioms spinorDiamond_compCount
#print axioms spinorDiamondForest
#print axioms spinorDiamond_h1_bij
#print axioms spinorDiamond_nonzero_h1

end WitnessedDifference.ScalarWalkStepCohomology

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/ValidTimelikeJunction.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/dag_review/sources/lean4/WitnessedDifference/ValidTimelikeJunction.lean`
- sha256: `7806055a884259a1da57205ce9ba231fec6925ba8085ec017516ee848dfedeac`
- words: 4806

```lean
import Reasoning.EncounterClocks

/-!
# ValidTimelikeJunction: Strictly `ValidTimelikePi` Worldline-Junction & `S3` Holonomy Obstruction

Layer: formal finite distinction and structural obstruction over Lean 4.33.0 core
(`S0_lean_core_host`, axioms strictly within `{propext, Quot.sound}`). Nothing here
claims continuum differential geometry or empirical trials.

Implements Path 2 (`experiments/chalmers/docs/five_omega_codex_unification_paths.md` §2):
1. Replaces the unvalidated `srWitnessB` (`holdLeg.validTimelike = false`) with three
   strictly timelike-certified closed 4-leg interferometer witnesses (`piFlatD`, `piFlatB`,
   `piTidalD`), all satisfying `ValidTimelikePi` (`legsValidB = true ∧ closesB = true`)
   from Pythagorean triples `(39, 52, 65)` and `(25, 60, 65)` (`39^2 + 52^2 = 65^2 = 25^2 + 60^2`).
2. Separates `piFlatD` (`properTimeDiff = -16`, `upperCrossUV = 5746`, `K = .e`, `4*p_+ = 4`),
   `piFlatB` (identical unordered leg multiset re-paired across arms, `properTimeDiff = 0`,
   `upperCrossUV = 3250`, `K = .e`, `4*p_+ = 4`), and `piTidalD` (identical legs to `piFlatD`,
   curved `S3` connection `K = .c021`, `4*p_+ = 2`) across both the order/sign-erasing quotient
   `q_bag_bare` and the SR shadow `projectSR fullShadowTerms` (`valid_timelike_junction_sep`).
3. Establishes `S3` plaquette regauging invariance across all `6^4 = 1,296` vertex gauges
   (`regauge_invariance_across_all_vertex_gauges`).
4. Connects `ValidTimelikePi` light-cone `(u, v)` coordinates and loop-closure integrability
   to `Reasoning.EncounterClocks` (`home`, `traveler`, `twiceMean`, `productLeg`, `Forward`,
   `ClockUnit`, `calibrated_iff_forward_elapsed`) in `encounter_clocks_uv_calibration_bridge`.

Terms used: `S0_lean_core_host`, `lorentzian_interval_terms`, `arm_junction_order_terms`,
`ClockUnit`, `grHolonomyTerms`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ValidTimelikeJunction

open OmegaCodex.Reasoning.WalkHolonomy
open Reasoning.EncounterClocks

-- ============================================================================
-- 1. Lorentzian Timelike Legs & Light-Cone `(u, v)` Junction Coordinates
-- ============================================================================

structure LorentzLeg where
  dt : Int
  dx : Int
  dtau : Int
  deriving DecidableEq, Repr

def LorentzLeg.validTimelike (l : LorentzLeg) : Bool :=
  (l.dtau * l.dtau + l.dx * l.dx == l.dt * l.dt) && decide (0 < l.dtau) && decide (0 < l.dt)

structure LegUV where
  u : Int
  v : Int
  deriving DecidableEq, Repr

def LorentzLeg.toUV (l : LorentzLeg) : LegUV :=
  ⟨l.dt + l.dx, l.dt - l.dx⟩

def LegUV.product (uv : LegUV) : Int :=
  uv.u * uv.v

def LorentzLeg.toUVNat (l : LorentzLeg) : Signals :=
  ((l.dt + l.dx).toNat, (l.dt - l.dx).toNat)

/-- Half of the symmetric light-cone cross-product `(u_a * v_b + u_b * v_a)`,
    equal to the Minkowski inner product `dt_a * dt_b - dx_a * dx_b`. -/
def junctionCrossUV (a b : LorentzLeg) : Int :=
  a.dt * b.dt - a.dx * b.dx

private theorem valid_timelike_sq_and_pos (l : LorentzLeg) (hl : l.validTimelike = true) :
    l.dtau * l.dtau + l.dx * l.dx = l.dt * l.dt ∧ 0 < l.dtau ∧ 0 < l.dt := by
  unfold LorentzLeg.validTimelike at hl
  have h12 := (Bool.and_eq_true _ _).mp hl
  have h1 := (Bool.and_eq_true _ _).mp h12.1
  exact ⟨eq_of_beq h1.1, of_decide_eq_true h1.2, of_decide_eq_true h12.2⟩

theorem leg_uv_product_eq_dtau_sq (l : LorentzLeg) (hl : l.validTimelike = true) :
    l.toUV.product = l.dtau * l.dtau := by
  have hsq := (valid_timelike_sq_and_pos l hl).1
  dsimp [LegUV.product, LorentzLeg.toUV]
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm l.dx l.dt]
  omega

theorem junctionCrossUV_twice_eq_uv (a b : LorentzLeg) :
    2 * junctionCrossUV a b = a.toUV.u * b.toUV.v + b.toUV.u * a.toUV.v := by
  dsimp [junctionCrossUV, LorentzLeg.toUV]
  simp only [Int.add_mul, Int.mul_sub]
  rw [Int.mul_comm b.dt a.dx, Int.mul_comm b.dx a.dt, Int.mul_comm b.dx a.dx, Int.mul_comm b.dt a.dt]
  omega

theorem arm_interval_eq_dtau_sq_plus_cross (a b : LorentzLeg)
    (ha : a.validTimelike = true) (hb : b.validTimelike = true) :
    (a.dt + b.dt) * (a.dt + b.dt) - (a.dx + b.dx) * (a.dx + b.dx) =
      a.dtau * a.dtau + b.dtau * b.dtau + 2 * junctionCrossUV a b := by
  have hsa := (valid_timelike_sq_and_pos a ha).1
  have hsb := (valid_timelike_sq_and_pos b hb).1
  dsimp [junctionCrossUV]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
    Int.mul_comm b.dt a.dt, Int.mul_comm b.dx a.dx]
  omega

-- ============================================================================
-- 2. Genuine 6-Element `S3` Frame Group, Vertex Gauges & `PhaseMu4`
-- ============================================================================

inductive Pt3 where
  | p0 | p1 | p2
  deriving DecidableEq, Repr

inductive S3 where
  | e | s01 | s12 | s02 | c012 | c021
  deriving DecidableEq, Repr

def evalS3 : S3 → Pt3 → Pt3
  | .e, p => p
  | .s01, .p0 => .p1
  | .s01, .p1 => .p0
  | .s01, .p2 => .p2
  | .s12, .p0 => .p0
  | .s12, .p1 => .p2
  | .s12, .p2 => .p1
  | .s02, .p0 => .p2
  | .s02, .p1 => .p1
  | .s02, .p2 => .p0
  | .c012, .p0 => .p1
  | .c012, .p1 => .p2
  | .c012, .p2 => .p0
  | .c021, .p0 => .p2
  | .c021, .p1 => .p0
  | .c021, .p2 => .p1

def ofTripleS3 : Pt3 → Pt3 → Pt3 → S3
  | .p0, .p1, .p2 => .e
  | .p1, .p0, .p2 => .s01
  | .p0, .p2, .p1 => .s12
  | .p2, .p1, .p0 => .s02
  | .p1, .p2, .p0 => .c012
  | .p2, .p0, .p1 => .c021
  | _, _, _ => .e

def mulS3 (g h : S3) : S3 :=
  ofTripleS3 (evalS3 g (evalS3 h .p0)) (evalS3 g (evalS3 h .p1)) (evalS3 g (evalS3 h .p2))

def invS3 : S3 → S3
  | .e => .e
  | .s01 => .s01
  | .s12 => .s12
  | .s02 => .s02
  | .c012 => .c021
  | .c021 => .c012

def commS3 (a b : S3) : S3 :=
  mulS3 (mulS3 (mulS3 a b) (invS3 a)) (invS3 b)

def signS3 : S3 → Bool
  | .e => false
  | .s01 => true
  | .s12 => true
  | .s02 => true
  | .c012 => false
  | .c021 => false

def e0OverlapS3 (k : S3) : Int :=
  if evalS3 k .p0 = .p0 then 1 else 0

def allS3 : List S3 := [.e, .s01, .s12, .s02, .c012, .c021]

structure VertexGauge where
  g0 : S3
  g1 : S3
  g2 : S3
  g3 : S3
  deriving DecidableEq, Repr

def VertexGauge.one : VertexGauge := ⟨.e, .e, .e, .e⟩

structure PlaquetteConnection where
  uSplit : S3
  uUpper : S3
  uHold : S3
  uLower : S3
  deriving DecidableEq, Repr

def PlaquetteConnection.idConn : PlaquetteConnection := ⟨.e, .e, .e, .e⟩

def PlaquetteConnection.regauge (A : PlaquetteConnection) (g : VertexGauge) : PlaquetteConnection :=
  ⟨mulS3 (mulS3 g.g1 A.uSplit) (invS3 g.g0),
   mulS3 (mulS3 g.g2 A.uUpper) (invS3 g.g1),
   mulS3 (mulS3 g.g3 A.uHold) (invS3 g.g2),
   mulS3 (mulS3 g.g0 A.uLower) (invS3 g.g3)⟩

def PlaquetteConnection.holonomy (A : PlaquetteConnection) : S3 :=
  mulS3 A.uLower (mulS3 A.uHold (mulS3 A.uUpper A.uSplit))

inductive PhaseMu4 where
  | one | posI | negOne | negI
  deriving DecidableEq, Repr

def phaseRealCos : PhaseMu4 → Int
  | .one => 1
  | .posI => 0
  | .negOne => -1
  | .negI => 0

private theorem mulS3_assoc (a b c : S3) : mulS3 (mulS3 a b) c = mulS3 a (mulS3 b c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem invS3_mul_cancel_left (a b : S3) : mulS3 (invS3 a) (mulS3 a b) = b := by
  cases a <;> cases b <;> decide

private theorem cancelMidS3 (x y z w : S3) :
    mulS3 (mulS3 (mulS3 x y) (invS3 z)) (mulS3 z w) = mulS3 x (mulS3 y w) := by
  rw [mulS3_assoc (mulS3 x y) (invS3 z) (mulS3 z w), invS3_mul_cancel_left z w, mulS3_assoc x y w]

private theorem cancelMid2S3 (x y z u v : S3) :
    mulS3 (mulS3 (mulS3 x y) (invS3 z)) (mulS3 (mulS3 z u) v) =
      mulS3 x (mulS3 y (mulS3 u v)) := by
  rw [mulS3_assoc z u v, cancelMidS3 x y z (mulS3 u v)]

private theorem hol_regauge_raw (g0 g1 g2 g3 a b c d : S3) :
    mulS3 (mulS3 (mulS3 g0 d) (invS3 g3))
      (mulS3 (mulS3 (mulS3 g3 c) (invS3 g2))
        (mulS3 (mulS3 (mulS3 g2 b) (invS3 g1)) (mulS3 (mulS3 g1 a) (invS3 g0)))) =
      mulS3 g0 (mulS3 (mulS3 d (mulS3 c (mulS3 b a))) (invS3 g0)) := by
  rw [cancelMid2S3 g2 b g1 a (invS3 g0),
      cancelMidS3 g3 c g2 (mulS3 b (mulS3 a (invS3 g0))),
      cancelMidS3 g0 d g3 (mulS3 c (mulS3 b (mulS3 a (invS3 g0)))),
      mulS3_assoc d (mulS3 c (mulS3 b a)) (invS3 g0),
      mulS3_assoc c (mulS3 b a) (invS3 g0),
      mulS3_assoc b a (invS3 g0)]

theorem plaquette_holonomy_regauge_conjugation (A : PlaquetteConnection) (g : VertexGauge) :
    (A.regauge g).holonomy = mulS3 g.g0 (mulS3 A.holonomy (invS3 g.g0)) := by
  cases g with
  | mk g0 g1 g2 g3 =>
    cases A with
    | mk a b c d =>
      exact hol_regauge_raw g0 g1 g2 g3 a b c d

private theorem conj_e_eq_e (g0 : S3) : mulS3 g0 (mulS3 .e (invS3 g0)) = .e := by
  cases g0 <;> decide

private theorem conj_c021_props (g0 : S3) :
    mulS3 g0 (mulS3 .c021 (invS3 g0)) ≠ .e ∧
    signS3 (mulS3 g0 (mulS3 .c021 (invS3 g0))) = false ∧
    e0OverlapS3 (mulS3 g0 (mulS3 .c021 (invS3 g0))) = 0 := by
  cases g0 <;> decide

-- ============================================================================
-- 3. `TimelikeInterferometerPi`, `ArmJunctionUV`, `UnorderedLegBag` & Shadows
-- ============================================================================

structure TimelikeInterferometerPi where
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  conn : PlaquetteConnection
  recombPhase : PhaseMu4
  encounterSignals : Nat × Nat
  deriving DecidableEq, Repr

def TimelikeInterferometerPi.legsValidB (p : TimelikeInterferometerPi) : Bool :=
  p.splitLeg.validTimelike && p.upperTravelLeg.validTimelike &&
  p.holdLeg.validTimelike && p.lowerRecombLeg.validTimelike

def TimelikeInterferometerPi.closesB (p : TimelikeInterferometerPi) : Bool :=
  (p.splitLeg.dt + p.upperTravelLeg.dt == p.holdLeg.dt + p.lowerRecombLeg.dt) &&
  (p.splitLeg.dx + p.upperTravelLeg.dx == p.holdLeg.dx + p.lowerRecombLeg.dx)

def ValidTimelikePi (p : TimelikeInterferometerPi) : Prop :=
  p.legsValidB = true ∧ p.closesB = true

def TimelikeInterferometerPi.regauge (p : TimelikeInterferometerPi) (g : VertexGauge) :
    TimelikeInterferometerPi :=
  { p with conn := p.conn.regauge g }

def TimelikeInterferometerPi.properTimeDiff (p : TimelikeInterferometerPi) : Int :=
  (p.splitLeg.dtau + p.upperTravelLeg.dtau) - (p.holdLeg.dtau + p.lowerRecombLeg.dtau)

def properTimeDiff (p : TimelikeInterferometerPi) : Int :=
  p.properTimeDiff

def TimelikeInterferometerPi.closedLoopPPlusNum4 (p : TimelikeInterferometerPi) : Int :=
  2 + 2 * phaseRealCos p.recombPhase * e0OverlapS3 p.conn.holonomy

def closedLoopPPlusNum4 (p : TimelikeInterferometerPi) : Int :=
  p.closedLoopPPlusNum4

structure ArmJunctionUV where
  upperFirst : LegUV
  upperSecond : LegUV
  lowerFirst : LegUV
  lowerSecond : LegUV
  upperCrossUV : Int
  lowerCrossUV : Int
  deriving DecidableEq, Repr

def armJunctionUV (p : TimelikeInterferometerPi) : ArmJunctionUV where
  upperFirst := p.splitLeg.toUV
  upperSecond := p.upperTravelLeg.toUV
  lowerFirst := p.holdLeg.toUV
  lowerSecond := p.lowerRecombLeg.toUV
  upperCrossUV := junctionCrossUV p.splitLeg p.upperTravelLeg
  lowerCrossUV := junctionCrossUV p.holdLeg p.lowerRecombLeg

structure BareLeg where
  dt : Int
  absDx : Nat
  dtau : Int
  deriving DecidableEq, Repr

def LorentzLeg.toBare (l : LorentzLeg) : BareLeg :=
  ⟨l.dt, Int.natAbs l.dx, l.dtau⟩

def BareLeg.leBool (a b : BareLeg) : Bool :=
  if a.dt < b.dt then true
  else if b.dt < a.dt then false
  else if a.absDx < b.absDx then true
  else if b.absDx < a.absDx then false
  else if a.dtau ≤ b.dtau then true else false

private theorem bareLeg_leBool_total (a b : BareLeg) :
    a.leBool b = true ∨ b.leBool a = true := by
  cases a with | mk dt1 ax1 tau1 =>
  cases b with | mk dt2 ax2 tau2 =>
  dsimp [BareLeg.leBool]
  by_cases h1 : dt1 < dt2
  · left; simp only [if_pos h1]
  · by_cases h2 : dt2 < dt1
    · right; simp only [if_pos h2]
    · simp only [if_neg h1, if_neg h2]
      by_cases h3 : ax1 < ax2
      · left; simp only [if_pos h3]
      · by_cases h4 : ax2 < ax1
        · right; simp only [if_pos h4]
        · simp only [if_neg h3, if_neg h4]
          by_cases h5 : tau1 ≤ tau2
          · left; simp only [if_pos h5]
          · right
            have h6 : tau2 ≤ tau1 := by omega
            simp only [if_pos h6]

private theorem bareLeg_leBool_antisymm (a b : BareLeg)
    (hab : a.leBool b = true) (hba : b.leBool a = true) : a = b := by
  cases a with | mk dt1 ax1 tau1 =>
  cases b with | mk dt2 ax2 tau2 =>
  dsimp [BareLeg.leBool] at hab hba
  by_cases h1 : dt1 < dt2
  · have h2 : ¬ dt2 < dt1 := by omega
    simp only [if_neg h2, if_pos h1] at hba
    cases hba
  · by_cases h2 : dt2 < dt1
    · simp only [if_neg h1, if_pos h2] at hab
      cases hab
    · simp only [if_neg h1, if_neg h2] at hab hba
      by_cases h3 : ax1 < ax2
      · have h4 : ¬ ax2 < ax1 := by omega
        simp only [if_neg h4, if_pos h3] at hba
        cases hba
      · by_cases h4 : ax2 < ax1
        · simp only [if_neg h3, if_pos h4] at hab
          cases hab
        · simp only [if_neg h3, if_neg h4] at hab hba
          by_cases h5 : tau1 ≤ tau2
          · by_cases h6 : tau2 ≤ tau1
            · have heq1 : dt1 = dt2 := by omega
              have heq2 : ax1 = ax2 := by omega
              have heq3 : tau1 = tau2 := by omega
              rw [heq1, heq2, heq3]
            · simp only [if_neg h6] at hba
              cases hba
          · simp only [if_neg h5] at hab
            cases hab

private theorem bareLeg_leBool_trans (a b c : BareLeg)
    (hab : a.leBool b = true) (hbc : b.leBool c = true) : a.leBool c = true := by
  cases a with | mk dt1 ax1 tau1 =>
  cases b with | mk dt2 ax2 tau2 =>
  cases c with | mk dt3 ax3 tau3 =>
  dsimp [BareLeg.leBool] at hab hbc ⊢
  by_cases h12 : dt1 < dt2
  · by_cases h23 : dt2 < dt3
    · have h13 : dt1 < dt3 := by omega
      simp only [if_pos h13]
    · by_cases h32 : dt3 < dt2
      · simp only [if_neg h23, if_pos h32] at hbc; cases hbc
      · have h13 : dt1 < dt3 := by omega
        simp only [if_pos h13]
  · by_cases h21 : dt2 < dt1
    · simp only [if_neg h12, if_pos h21] at hab; cases hab
    · simp only [if_neg h12, if_neg h21] at hab
      by_cases h23 : dt2 < dt3
      · have h13 : dt1 < dt3 := by omega
        simp only [if_pos h13]
      · by_cases h32 : dt3 < dt2
        · simp only [if_neg h23, if_pos h32] at hbc; cases hbc
        · simp only [if_neg h23, if_neg h32] at hbc
          have h13n : ¬ dt1 < dt3 := by omega
          have h31n : ¬ dt3 < dt1 := by omega
          simp only [if_neg h13n, if_neg h31n]
          by_cases g12 : ax1 < ax2
          · by_cases g23 : ax2 < ax3
            · have g13 : ax1 < ax3 := by omega
              simp only [if_pos g13]
            · by_cases g32 : ax3 < ax2
              · simp only [if_neg g23, if_pos g32] at hbc; cases hbc
              · have g13 : ax1 < ax3 := by omega
                simp only [if_pos g13]
          · by_cases g21 : ax2 < ax1
            · simp only [if_neg g12, if_pos g21] at hab; cases hab
            · simp only [if_neg g12, if_neg g21] at hab
              by_cases g23 : ax2 < ax3
              · have g13 : ax1 < ax3 := by omega
                simp only [if_pos g13]
              · by_cases g32 : ax3 < ax2
                · simp only [if_neg g23, if_pos g32] at hbc; cases hbc
                · simp only [if_neg g23, if_neg g32] at hbc
                  have g13n : ¬ ax1 < ax3 := by omega
                  have g31n : ¬ ax3 < ax1 := by omega
                  simp only [if_neg g13n, if_neg g31n]
                  by_cases t12 : tau1 ≤ tau2
                  · by_cases t23 : tau2 ≤ tau3
                    · have t13 : tau1 ≤ tau3 := by omega
                      simp only [if_pos t13]
                    · simp only [if_neg t23] at hbc; cases hbc
                  · simp only [if_neg t12] at hab; cases hab

def insertLeg (x : BareLeg) : List BareLeg → List BareLeg
  | [] => [x]
  | y :: ys => if x.leBool y then x :: y :: ys else y :: insertLeg x ys

private theorem insertLeg_comm (x y : BareLeg) (zs : List BareLeg) :
    insertLeg x (insertLeg y zs) = insertLeg y (insertLeg x zs) := by
  induction zs with
  | nil =>
    dsimp [insertLeg]
    by_cases hxy : x.leBool y = true
    · by_cases hyx : y.leBool x = true
      · have heq := bareLeg_leBool_antisymm x y hxy hyx
        rw [heq]
      · simp only [hxy, hyx, ↓reduceIte, Bool.false_eq_true]
    · have hyx : y.leBool x = true := by
        rcases bareLeg_leBool_total x y with h | h
        · exact absurd h hxy
        · exact h
      simp only [hxy, hyx, ↓reduceIte, Bool.false_eq_true]
  | cons z rest ih =>
    dsimp [insertLeg]
    by_cases hyz : y.leBool z = true
    · by_cases hxz : x.leBool z = true
      · simp only [insertLeg, hyz, hxz, ↓reduceIte]
        by_cases hxy : x.leBool y = true
        · by_cases hyx : y.leBool x = true
          · have heq := bareLeg_leBool_antisymm x y hxy hyx
            subst heq
            rfl
          · simp only [hxy, hyx, ↓reduceIte, Bool.false_eq_true]
        · have hyx : y.leBool x = true := by
            rcases bareLeg_leBool_total x y with h | h
            · exact absurd h hxy
            · exact h
          simp only [hxy, hyx, ↓reduceIte, Bool.false_eq_true]
      · have hzx : z.leBool x = true := by
          rcases bareLeg_leBool_total x z with h | h
          · exact absurd h hxz
          · exact h
        have hyx : y.leBool x = true := bareLeg_leBool_trans y z x hyz hzx
        have hxy : ¬ (x.leBool y = true) := fun h => hxz (bareLeg_leBool_trans x y z h hyz)
        simp only [insertLeg, hyz, hxz, hxy, ↓reduceIte, Bool.false_eq_true]
    · by_cases hxz : x.leBool z = true
      · have hzy : z.leBool y = true := by
          rcases bareLeg_leBool_total y z with h | h
          · exact absurd h hyz
          · exact h
        have hxy : x.leBool y = true := bareLeg_leBool_trans x z y hxz hzy
        have hyx : ¬ (y.leBool x = true) := fun h => hyz (bareLeg_leBool_trans y x z h hxz)
        simp only [insertLeg, hyz, hxz, hyx, ↓reduceIte, Bool.false_eq_true]
      · simp only [insertLeg, hyz, hxz, ↓reduceIte, Bool.false_eq_true]
        rw [ih]

def sortBareLegs (xs : List BareLeg) : List BareLeg :=
  xs.foldr insertLeg []

private theorem sortBareLegs_swap01 (a b : BareLeg) (rest : List BareLeg) :
    sortBareLegs (a :: b :: rest) = sortBareLegs (b :: a :: rest) :=
  insertLeg_comm a b (sortBareLegs rest)

private theorem sortBareLegs_swap12 (a b c : BareLeg) (rest : List BareLeg) :
    sortBareLegs (a :: b :: c :: rest) = sortBareLegs (a :: c :: b :: rest) :=
  congrArg (insertLeg a) (sortBareLegs_swap01 b c rest)

private theorem sortBareLegs_swap23 (a b c d : BareLeg) (rest : List BareLeg) :
    sortBareLegs (a :: b :: c :: d :: rest) = sortBareLegs (a :: b :: d :: c :: rest) :=
  congrArg (insertLeg a) (congrArg (insertLeg b) (sortBareLegs_swap01 c d rest))

structure UnorderedLegBag where
  sortedLegs : List BareLeg
  encounterSignals : Nat × Nat
  deriving DecidableEq, Repr

def q_bag_bare (p : TimelikeInterferometerPi) : UnorderedLegBag where
  sortedLegs := sortBareLegs
    [p.splitLeg.toBare, p.upperTravelLeg.toBare, p.holdLeg.toBare, p.lowerRecombLeg.toBare]
  encounterSignals := p.encounterSignals

def LorentzLeg.flipDx (l : LorentzLeg) : LorentzLeg :=
  { l with dx := -l.dx }

theorem lorentzLeg_flipDx_toBare (l : LorentzLeg) :
    l.flipDx.toBare = l.toBare := by
  dsimp [LorentzLeg.toBare, LorentzLeg.flipDx]
  rw [Int.natAbs_neg]

theorem q_bag_bare_invariances (p : TimelikeInterferometerPi)
    (c' : PlaquetteConnection) (ph' : PhaseMu4) :
    q_bag_bare { p with conn := c', recombPhase := ph' } = q_bag_bare p ∧
    q_bag_bare { p with
      splitLeg := p.splitLeg.flipDx
      upperTravelLeg := p.upperTravelLeg.flipDx
      holdLeg := p.holdLeg.flipDx
      lowerRecombLeg := p.lowerRecombLeg.flipDx } = q_bag_bare p ∧
    q_bag_bare { p with splitLeg := p.upperTravelLeg, upperTravelLeg := p.splitLeg } = q_bag_bare p ∧
    q_bag_bare { p with holdLeg := p.lowerRecombLeg, lowerRecombLeg := p.holdLeg } = q_bag_bare p ∧
    q_bag_bare { p with
      splitLeg := p.splitLeg
      upperTravelLeg := p.holdLeg
      holdLeg := p.upperTravelLeg
      lowerRecombLeg := p.lowerRecombLeg } = q_bag_bare p := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · dsimp [q_bag_bare]
    simp only [lorentzLeg_flipDx_toBare]
  · dsimp [q_bag_bare]
    exact congrArg (fun ls => UnorderedLegBag.mk ls p.encounterSignals)
      (sortBareLegs_swap01 _ _ _)
  · dsimp [q_bag_bare]
    exact congrArg (fun ls => UnorderedLegBag.mk ls p.encounterSignals)
      (sortBareLegs_swap23 _ _ _ _ _)
  · dsimp [q_bag_bare]
    exact congrArg (fun ls => UnorderedLegBag.mk ls p.encounterSignals)
      (sortBareLegs_swap12 _ _ _ _)

structure PiShadowTerms where
  srCausalTerms : Bool
  grHolonomyTerms : Bool
  deriving DecidableEq, Repr

def fullShadowTerms : PiShadowTerms := ⟨true, true⟩
def srOnlyTerms : PiShadowTerms := ⟨true, false⟩

structure SRShadowView where
  coordSpans : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
  properTimeDiff : Option Int
  armJunction : Option ArmJunctionUV
  encounterSignals : Nat × Nat
  deriving DecidableEq, Repr

def projectSR (terms : PiShadowTerms) (p : TimelikeInterferometerPi) : SRShadowView where
  coordSpans :=
    ((p.splitLeg.dt, p.splitLeg.dx),
     (p.upperTravelLeg.dt, p.upperTravelLeg.dx),
     (p.holdLeg.dt, p.holdLeg.dx),
     (p.lowerRecombLeg.dt, p.lowerRecombLeg.dx))
  properTimeDiff := if terms.srCausalTerms then some (properTimeDiff p) else none
  armJunction := if terms.srCausalTerms then some (armJunctionUV p) else none
  encounterSignals := p.encounterSignals

structure GRShadowView where
  assignedHolonomy : Option S3
  detectorPPlusNum4 : Option Int
  deriving DecidableEq, Repr

def projectGR (terms : PiShadowTerms) (p : TimelikeInterferometerPi) : GRShadowView where
  assignedHolonomy := if terms.grHolonomyTerms then some p.conn.holonomy else none
  detectorPPlusNum4 := if terms.grHolonomyTerms then some (closedLoopPPlusNum4 p) else none

-- ============================================================================
-- 4. Three Strictly `ValidTimelikePi` Witnesses (`piFlatD`, `piFlatB`, `piTidalD`)
-- ============================================================================

/-- Diamond closed timelike interferometer (`properTimeDiff = 104 - 120 = -16`,
    `upperCrossUV = 5746`, `conn = idConn` with holonomy `.e`, `4 * p_+ = 4`). -/
def piFlatD : TimelikeInterferometerPi where
  splitLeg := ⟨65, 39, 52⟩
  upperTravelLeg := ⟨65, -39, 52⟩
  holdLeg := ⟨65, -25, 60⟩
  lowerRecombLeg := ⟨65, 25, 60⟩
  conn := PlaquetteConnection.idConn
  recombPhase := .one
  encounterSignals := (10, 10)

/-- Same unordered 4-leg bag re-paired per arm `[(65, 39, 52), (65, 25, 60)]`
    (`dt = 130`, `dx = 64` on both arms, `closesB = true`, `properTimeDiff = 0`,
    `upperCrossUV = 3250`, `K = .e`, `4 * p_+ = 4`). -/
def piFlatB : TimelikeInterferometerPi where
  splitLeg := ⟨65, 39, 52⟩
  upperTravelLeg := ⟨65, 25, 60⟩
  holdLeg := ⟨65, 39, 52⟩
  lowerRecombLeg := ⟨65, 25, 60⟩
  conn := PlaquetteConnection.idConn
  recombPhase := .one
  encounterSignals := (10, 10)

/-- Identical 4 timelike legs to `piFlatD` equipped with the curved `S3` tidal
    plaquette connection (`commS3 .s01 .s12 = .c021`, `4 * p_+ = 2`). -/
def piTidalD : TimelikeInterferometerPi :=
  { piFlatD with conn := ⟨.s12, .s01, .s12, .s01⟩ }

-- ============================================================================
-- 5. Exported Separation, Regauging & `EncounterClocks` Bridge Theorems
-- ============================================================================

theorem valid_timelike_junction_sep :
    ValidTimelikePi piFlatD ∧ ValidTimelikePi piFlatB ∧ ValidTimelikePi piTidalD ∧
    q_bag_bare piFlatD = q_bag_bare piFlatB ∧ q_bag_bare piFlatD = q_bag_bare piTidalD ∧
    (¬ ∃ f : UnorderedLegBag → Int, f (q_bag_bare piFlatD) = -16 ∧ f (q_bag_bare piFlatB) = 0) ∧
    (¬ ∃ g : SRShadowView → S3,
      g (projectSR fullShadowTerms piFlatD) = .e ∧ g (projectSR fullShadowTerms piTidalD) = .c021) ∧
    (¬ ∃ h : SRShadowView → Int,
      h (projectSR fullShadowTerms piFlatD) = closedLoopPPlusNum4 piFlatD ∧
      h (projectSR fullShadowTerms piTidalD) = closedLoopPPlusNum4 piTidalD) ∧
    properTimeDiff piFlatD = -16 ∧ properTimeDiff piFlatB = 0 ∧
    (armJunctionUV piFlatD).upperCrossUV = 5746 ∧ (armJunctionUV piFlatB).upperCrossUV = 3250 ∧
    closedLoopPPlusNum4 piFlatD = 4 ∧ closedLoopPPlusNum4 piFlatB = 4 ∧
    closedLoopPPlusNum4 piTidalD = 2 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    rfl, rfl, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨f, h1, h2⟩
    have hBag : q_bag_bare piFlatD = q_bag_bare piFlatB := rfl
    have hEq : (-16 : Int) = 0 := h1.symm.trans ((congrArg f hBag).trans h2)
    exact (by decide : (-16 : Int) ≠ 0) hEq
  · rintro ⟨g, h1, h2⟩
    have hSR : projectSR fullShadowTerms piFlatD = projectSR fullShadowTerms piTidalD := rfl
    have hEq : S3.e = S3.c021 := h1.symm.trans ((congrArg g hSR).trans h2)
    exact S3.noConfusion hEq
  · rintro ⟨h, h1, h2⟩
    have hSR : projectSR fullShadowTerms piFlatD = projectSR fullShadowTerms piTidalD := rfl
    have hEq : closedLoopPPlusNum4 piFlatD = closedLoopPPlusNum4 piTidalD :=
      h1.symm.trans ((congrArg h hSR).trans h2)
    exact (by decide : (4 : Int) ≠ 2) hEq

theorem sr_only_terms_loses_gr_readout :
    projectGR srOnlyTerms piFlatD = projectGR srOnlyTerms piTidalD ∧
    ¬ ∃ f : GRShadowView → Int,
      f (projectGR srOnlyTerms piFlatD) = closedLoopPPlusNum4 piFlatD ∧
      f (projectGR srOnlyTerms piTidalD) = closedLoopPPlusNum4 piTidalD := by
  refine ⟨rfl, ?_⟩
  rintro ⟨f, h1, h2⟩
  have hGR : projectGR srOnlyTerms piFlatD = projectGR srOnlyTerms piTidalD := rfl
  have hEq : closedLoopPPlusNum4 piFlatD = closedLoopPPlusNum4 piTidalD :=
    h1.symm.trans ((congrArg f hGR).trans h2)
  exact (by decide : (4 : Int) ≠ 2) hEq

theorem regauge_invariance_across_all_vertex_gauges (g : VertexGauge) :
    ValidTimelikePi (piTidalD.regauge g) ∧
    ValidTimelikePi (piFlatD.regauge g) ∧
    (piTidalD.regauge g).closedLoopPPlusNum4 = 2 ∧
    (piTidalD.regauge g).conn.holonomy ≠ .e ∧
    signS3 (piTidalD.regauge g).conn.holonomy = false ∧
    (piFlatD.regauge g).closedLoopPPlusNum4 = 4 ∧
    (piFlatD.regauge g).conn.holonomy = .e ∧
    signS3 (piFlatD.regauge g).conn.holonomy = false ∧
    allS3.length ^ 4 = 1296 := by
  have hTidalHol : (piTidalD.regauge g).conn.holonomy = mulS3 g.g0 (mulS3 .c021 (invS3 g.g0)) := by
    dsimp [TimelikeInterferometerPi.regauge]
    rw [plaquette_holonomy_regauge_conjugation]
    have hBase : piTidalD.conn.holonomy = .c021 := by decide
    rw [hBase]
  have hFlatHol : (piFlatD.regauge g).conn.holonomy = .e := by
    dsimp [TimelikeInterferometerPi.regauge]
    rw [plaquette_holonomy_regauge_conjugation]
    have hBase : piFlatD.conn.holonomy = .e := by decide
    rw [hBase, conj_e_eq_e]
  have hProps := conj_c021_props g.g0
  refine ⟨⟨by change piTidalD.legsValidB = true; decide,
            by change piTidalD.closesB = true; decide⟩,
          ⟨by change piFlatD.legsValidB = true; decide,
            by change piFlatD.closesB = true; decide⟩,
          ?_, ?_, ?_, ?_, hFlatHol, ?_, by decide⟩
  · dsimp [TimelikeInterferometerPi.closedLoopPPlusNum4]
    rw [hTidalHol, hProps.2.2]
    change 2 + 2 * phaseRealCos piTidalD.recombPhase * 0 = 2
    decide
  · rw [hTidalHol]; exact hProps.1
  · rw [hTidalHol]; exact hProps.2.1
  · dsimp [TimelikeInterferometerPi.closedLoopPPlusNum4]
    rw [hFlatHol]
    change 2 + 2 * phaseRealCos piFlatD.recombPhase * e0OverlapS3 S3.e = 4
    decide
  · rw [hFlatHol]; decide

def ecHomeLeg : LorentzLeg := ⟨5, 0, 5⟩
def ecTravelerOutLeg : LorentzLeg := ⟨5, -3, 4⟩
def ecTravelerBackLeg : LorentzLeg := ⟨5, 3, 4⟩

def armGraph (p : TimelikeInterferometerPi) : Graph 4 4 where
  src := fun e => match e.val with | 0 => 0 | 1 => 1 | 2 => 0 | _ => 2
  tgt := fun e => match e.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 3
  w := fun e => match e.val with
    | 0 => p.splitLeg.dtau
    | 1 => p.upperTravelLeg.dtau
    | 2 => p.holdLeg.dtau
    | _ => p.lowerRecombLeg.dtau

def upperArmWalk (p : TimelikeInterferometerPi) : Walk (armGraph p) 0 3 :=
  Walk.fwd (G := armGraph p) 0 (Walk.fwd (G := armGraph p) 1 (Walk.nil 3))

def lowerArmWalk (p : TimelikeInterferometerPi) : Walk (armGraph p) 0 3 :=
  Walk.fwd (G := armGraph p) 2 (Walk.fwd (G := armGraph p) 3 (Walk.nil 3))

def piFlatBClockReading : Fin 4 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 52
  | ⟨2, _⟩ => 52
  | ⟨3, _⟩ => 112

def unitClock : ClockUnit := ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩

theorem encounter_clocks_uv_calibration_bridge :
    ecHomeLeg.validTimelike = true ∧
    ecTravelerOutLeg.validTimelike = true ∧
    ecTravelerBackLeg.validTimelike = true ∧
    [ecHomeLeg.toUVNat, ecHomeLeg.toUVNat] = home ∧
    [ecTravelerOutLeg.toUVNat, ecTravelerBackLeg.toUVNat] = traveler ∧
    (total Prod.fst home, total Prod.snd home) = piFlatD.encounterSignals ∧
    (total Prod.fst traveler, total Prod.snd traveler) = piFlatD.encounterSignals ∧
    total twiceMean home = 20 ∧
    total twiceMean traveler = 20 ∧
    home.zipWith productLeg [5, 5] = [true, true] ∧
    traveler.zipWith productLeg [4, 4] = [true, true] ∧
    ecHomeLeg.toUV.product = 25 ∧
    ecTravelerOutLeg.toUV.product = 16 ∧
    productLeg (5, 5) 5 = true ∧ productLeg (2, 8) 4 = true ∧
    productLeg (5, 5) 4 = false ∧ productLeg (2, 8) 5 = false ∧
    Forward (upperArmWalk piFlatD) ∧ Forward (lowerArmWalk piFlatD) ∧
    (¬ ∃ (reading : Fin 4 → Int) (unit : ClockUnit),
      ∀ e, 0 < (armGraph piFlatD).w e ∧
        reading ((armGraph piFlatD).src e) + (unit.partsPerTick : Int) * (armGraph piFlatD).w e =
          reading ((armGraph piFlatD).tgt e)) ∧
    ((∀ e, 0 < (armGraph piFlatB).w e) ∧
      ∀ {u v} (p : Walk (armGraph piFlatB) u v), Forward p →
        piFlatBClockReading u + (unitClock.partsPerTick : Int) * p.tally = piFlatBClockReading v) := by
  have hSig := twin_same_signals
  have hOrd := twin_three_orderings
  have hProd := twin_product_choice
  have hCalFlatB :
      ∀ e, 0 < (armGraph piFlatB).w e ∧
        piFlatBClockReading ((armGraph piFlatB).src e) +
          (unitClock.partsPerTick : Int) * (armGraph piFlatB).w e =
            piFlatBClockReading ((armGraph piFlatB).tgt e) := by
    intro e
    rcases e with ⟨v, hv⟩
    match v with
    | 0 => change 0 < (52 : Int) ∧ (0 : Int) + (1 : Nat) * 52 = 52; decide
    | 1 => change 0 < (60 : Int) ∧ (52 : Int) + (1 : Nat) * 60 = 112; decide
    | 2 => change 0 < (52 : Int) ∧ (0 : Int) + (1 : Nat) * 52 = 52; decide
    | 3 => change 0 < (60 : Int) ∧ (52 : Int) + (1 : Nat) * 60 = 112; decide
    | _ + 4 => omega
  refine ⟨by decide, by decide, by decide, rfl, rfl,
    hSig.1, hSig.2, congrArg Prod.fst hOrd.2.1, congrArg Prod.snd hOrd.2.1, hProd.1, hProd.2.1,
    by decide, by decide, by decide, by decide, by decide, by decide,
    trivial, trivial, ?_, (calibrated_iff_forward_elapsed (armGraph piFlatB) piFlatBClockReading unitClock).mp hCalFlatB⟩
  rintro ⟨reading, unit, hcal⟩
  have hCal := (calibrated_iff_forward_elapsed (armGraph piFlatD) reading unit).mp hcal
  have hUp : reading 0 + (unit.partsPerTick : Int) * (upperArmWalk piFlatD).tally = reading 3 :=
    hCal.2 (u := 0) (v := 3) (upperArmWalk piFlatD) trivial
  have hLo : reading 0 + (unit.partsPerTick : Int) * (lowerArmWalk piFlatD).tally = reading 3 :=
    hCal.2 (u := 0) (v := 3) (lowerArmWalk piFlatD) trivial
  have hUpTally : (upperArmWalk piFlatD).tally = 104 := by decide
  have hLoTally : (lowerArmWalk piFlatD).tally = 120 := by decide
  rw [hUpTally] at hUp
  rw [hLoTally] at hLo
  have hEq : reading 0 + (unit.partsPerTick : Int) * 104 =
      reading 0 + (unit.partsPerTick : Int) * 120 := hUp.trans hLo.symm
  have hTickPos : 0 < unit.partsPerTick := unit.positiveTick
  omega

end WitnessedDifference.ValidTimelikeJunction

#print axioms WitnessedDifference.ValidTimelikeJunction.leg_uv_product_eq_dtau_sq
#print axioms WitnessedDifference.ValidTimelikeJunction.junctionCrossUV_twice_eq_uv
#print axioms WitnessedDifference.ValidTimelikeJunction.arm_interval_eq_dtau_sq_plus_cross
#print axioms WitnessedDifference.ValidTimelikeJunction.plaquette_holonomy_regauge_conjugation
#print axioms WitnessedDifference.ValidTimelikeJunction.q_bag_bare_invariances
#print axioms WitnessedDifference.ValidTimelikeJunction.valid_timelike_junction_sep
#print axioms WitnessedDifference.ValidTimelikeJunction.sr_only_terms_loses_gr_readout
#print axioms WitnessedDifference.ValidTimelikeJunction.regauge_invariance_across_all_vertex_gauges
#print axioms WitnessedDifference.ValidTimelikeJunction.encounter_clocks_uv_calibration_bridge

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/GaussianQuadraticSelectorWithAxiomAudit.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/GaussianQuadraticSelectorWithAxiomAudit.lean`
- sha256: `36807904076b5516f605a06462b75e96a19bc81aa9869e9339688ca5301ca87b`
- words: 21025

```lean
import WitnessedDifference.FiniteHermitianization

/-!
# Separable and non-separable Gaussian-integer readout classification under mixing (Milestone 3.6)

Core-only Lean 4.33 formalization (imports `WitnessedDifference.FiniteHermitianization` only;
axioms within `propext` and `Quot.sound`; zero `Classical.choice`).

Setting. Each sector carries a Gaussian integer `z ∈ ℤ[i]` (`GI := Int × Int`).
A separable readout assigns anchored nonnegative rational sector maps `u_j : GI → Rat`
(`u_j(0) = 0`, `0 ≤ u_j(z)`, with at least one positive value `0 < u_{j₀}(z₀)`) whose sum scales
by a constant `c : Rat` under a reversible mixing map.

Main results:
1. **Sylvester Hadamard rigidity (`k ≥ 1`, `N = 2^k`, covering `N = 2, 4, 8`)**:
   * Paired spikes `v_i(z) = u_i(z) + u_i(-z)` force `c = 2^k` (`separable_multiplier_forced`),
     ruling out `c = 2` at `N = 4` (`n4_c_ne_two`).
   * Subtracted spikes `d_i(z) = u_i(z) - u_i(-z)` satisfy `H_N d = c d` and `H_N (H_N d) = N d`,
     forcing `(N^2 - N) d = 0`, so every `u_j` is even and all sector maps coincide: `u_j = q`
     (`separable_even_and_equal`).
   * Two-sector inputs yield the parallelogram identity `q(a + b) + q(a - b) = 2 (q(a) + q(b))`
     (`separable_parallelogram`).
   * Lattice polarization without dividing lattice points by two shows `q(m, n) = A m^2 + 2 B m n + C n^2`
     with rational `A, B, C` satisfying `0 ≤ A`, `0 ≤ C`, and `0 ≤ A C - B^2` (`parallelogram_iff_quadratic`,
     `nonneg_quadratic_iff_psd`, `separable_sylvester_iff_psd`).
2. **Quarter-turn invariance term (`OWE-10310`), finite-test non-forcing, and cyclic `C_4` mixing**:
   * Quarter-turn invariance `q(i z) = q(z)` holds on `A m^2 + 2 B m n + C n^2` iff `A = C` and `B = 0`,
     selecting isotropic multiples `A (m^2 + n^2)` (`quarter_turn_iff_isotropic`).
   * Without quarter-turn invariance, anisotropic forms such as `q(m, n) = m^2` and
     `q(m, n) = 2 m^2 + 2 m n + n^2` keep weight under every `H_{2^k}` (`anisotropic_witnesses_keep_weight`).
   * No finite input-pair test list forces the isotropic square: for any finite list of tested
     pairs, an explicit readout agrees with `m^2 + n^2` on every tested input and output while
     differing outside the tested window (`no_finite_pair_list_forces_square`).
   * Under the four-sector cyclic Fourier transform `C_4` (whose entries `{1, i, -1, -i}` include
     the quarter turn), arbitrary separable weight-keeping forces `c = 4`, equal sector maps,
     AND `q(m, n) = A (m^2 + n^2)` without supplying quarter-turn invariance as a separate term
     (`cyclic_c4_forces_isotropic`).
3. **Non-separable readout classification under `H_2` (decisive negative on deriving separability)**:
   * Constructive `H_2`-orbit peeling on `GI × GI` decomposes every nonzero pair uniquely as
     `H_2^k s` for a seed `s` outside the image of `H_2` (`orbitDecomp_spec`, `orbitDecomp_step`).
   * General anchored nonnegative `H_2` weight-keepers classify by `R(H_2^k s) = c^k f(s)` for
     arbitrary `0 ≤ c` and arbitrary nonnegative seed map `f`, realizing every rational `0 ≤ c`,
     including `c = 0, 1, 2, 3` (`seedReadout_keeps_weight`, `every_nonneg_multiplier_realized`).
   * Even among nonnegative quadratic forms at `c = 2`, `R(a, b) = 3 (Re a)^2 + 2 (Re a)(Re b) + (Re b)^2`
     keeps weight under `H_2` yet fails separability (`positive_quadratic_nonseparable_witness`).
   * Separability of an anchored readout holds iff `R(a, b) = R(a, 0) + R(0, b)` (`separable_iff_axis_sum`);
     swap and independent sign symmetries without quadraticity do not force separability
     (`symmetric_nonseparable_witness`).
-/

namespace WitnessedDifference.GaussianQuadraticSelector

open WitnessedDifference.FiniteHermitianization

set_option linter.unusedSimpArgs false

instance : Std.Associative (· + · : Q → Q → Q) := ⟨Q.add_assoc⟩
instance : Std.Commutative (· + · : Q → Q → Q) := ⟨Q.add_comm⟩
instance : Std.Associative (· * · : Q → Q → Q) := ⟨Q.mul_assoc⟩
instance : Std.Commutative (· * · : Q → Q → Q) := ⟨Q.mul_comm⟩

macro "q_expand" : tactic =>
  `(tactic| simp only [
    Q.sub_eq_add_neg, Q.two_mul, Q.mul_two,
    Q.mul_add, Q.add_mul, Q.mul_sub, Q.sub_mul,
    Q.mul_neg, Q.neg_mul,
    Q.neg_add, Q.neg_neg, Q.neg_zero,
    Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero,
    Q.add_zero, Q.zero_add])

/-! ## 1. Gaussian integer lattice `GI` and rational helper lemmas -/

abbrev GI := Int × Int

def gzero : GI := (0, 0)
def gone : GI := (1, 0)
def gi : GI := (0, 1)
def gadd (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
def gneg (x : GI) : GI := (-x.1, -x.2)
def gsub (x y : GI) : GI := (x.1 - y.1, x.2 - y.2)
def gturn (x : GI) : GI := (-x.2, x.1)
def gscale (k : Int) (x : GI) : GI := (k * x.1, k * x.2)

theorem gneg_gneg (x : GI) : gneg (gneg x) = x := by
  cases x; simp only [gneg, Prod.mk.injEq]; constructor <;> omega

theorem gturn_gturn (x : GI) : gturn (gturn x) = gneg x := by
  cases x; rfl

theorem gneg_gturn (x : GI) : gneg (gturn x) = gturn (gneg x) := by
  cases x; rfl

theorem gsub_gneg (x y : GI) : gsub (gneg x) (gneg y) = gneg (gsub x y) := by
  cases x; cases y; simp only [gsub, gneg, Prod.mk.injEq]; constructor <;> omega

theorem gadd_gneg (x y : GI) : gadd (gneg x) (gneg y) = gneg (gadd x y) := by
  cases x; cases y; simp only [gadd, gneg, Prod.mk.injEq]; constructor <;> omega

theorem gi_basis_decomp (z : GI) : z = gadd (gscale z.1 gone) (gscale z.2 gi) := by
  cases z; simp only [gadd, gscale, gone, gi, Prod.mk.injEq]; constructor <;> omega

theorem rat_ofInt_add (a b : Int) : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b := by
  apply Quotient.sound
  change (a + b) * (1 * 1) = (a * 1 + b * 1) * 1
  int_ring

theorem rat_ofInt_neg (a : Int) : Q.ofInt (-a) = -Q.ofInt a := by
  apply Quotient.sound
  change (-a) * 1 = (-a) * 1
  rfl

theorem rat_ofInt_sub (a b : Int) : Q.ofInt (a - b) = Q.ofInt a - Q.ofInt b := by
  apply Quotient.sound
  change (a - b) * (1 * 1) = (a * 1 - b * 1) * 1
  int_ring

theorem rat_ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b := by
  apply Quotient.sound
  change (a * b) * (1 * 1) = (a * b) * 1
  int_ring

theorem rat_ofInt_pos {n : Int} (hn : 0 < n) : (0 : Rat) < Q.ofInt n := by
  change 0 * 1 < n * 1
  omega

theorem rat_ofInt_nonneg {n : Int} (hn : 0 ≤ n) : (0 : Rat) ≤ Q.ofInt n := by
  change 0 * 1 ≤ n * 1
  omega

theorem rat_eq_zero_of_antisymm {a : Rat} (h1 : 0 ≤ a) (h2 : a ≤ 0) : a = 0 := by
  induction a using Quotient.ind with
  | _ a =>
    change 0 * a.den ≤ a.num * 1 at h1
    change a.num * 1 ≤ 0 * a.den at h2
    have h0 : 0 * a.den = 0 := Int.zero_mul _
    exact (Q.mk_eq_zero_iff a).mpr (by omega)

theorem rat_cancel_pos_left {c x y : Rat} (hc : 0 < c) (h : c * x = c * y) : x = y := by
  have h1 : x ≤ y := Q.le_of_mul_le_mul_left (by rw [h]; exact (Q.le_iff_sub_nonneg _ _).mpr (by rw [Q.sub_self]; exact rat_ofInt_nonneg (Int.le_refl 0))) hc
  have h2 : y ≤ x := Q.le_of_mul_le_mul_left (by rw [h]; exact (Q.le_iff_sub_nonneg _ _).mpr (by rw [Q.sub_self]; exact rat_ofInt_nonneg (Int.le_refl 0))) hc
  have hd1 : 0 ≤ y - x := (Q.le_iff_sub_nonneg x y).mp h1
  have hd2 : y - x ≤ 0 := by
    have := (Q.le_iff_sub_nonneg y x).mp h2
    induction x using Quotient.ind with
    | _ rx =>
      induction y using Quotient.ind with
      | _ ry =>
        change 0 * (rx.den * ry.den) ≤ (rx.num * ry.den - ry.num * rx.den) * 1 at this
        change (ry.num * rx.den - rx.num * ry.den) * 1 ≤ 0 * (ry.den * rx.den)
        have z1 : 0 * (rx.den * ry.den) = 0 := Int.zero_mul _
        have z2 : 0 * (ry.den * rx.den) = 0 := Int.zero_mul _
        omega
  exact (Q.eq_of_sub_eq_zero (rat_eq_zero_of_antisymm hd1 hd2)).symm

theorem rat_le_refl (x : Rat) : x ≤ x := by
  rw [Q.le_iff_sub_nonneg, Q.sub_self]
  exact rat_ofInt_nonneg (Int.le_refl 0)

theorem rat_nonneg_of_pos_mul {c x : Rat} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  have h0 : c * 0 ≤ c * x := by rw [Q.mul_zero]; exact h
  exact Q.le_of_mul_le_mul_left h0 hc

theorem rat_lt_or_le_zero (x : Rat) : 0 < x ∨ x ≤ 0 := by
  induction x using Quotient.ind with
  | _ rx =>
    change (0 * rx.den < rx.num * 1) ∨ (rx.num * 1 ≤ 0 * rx.den)
    have h0 : 0 * rx.den = 0 := Int.zero_mul _
    omega

theorem rat_le_of_lt {x : Rat} (hx : 0 < x) : 0 ≤ x := by
  induction x using Quotient.ind with
  | _ rx =>
    change 0 * rx.den < rx.num * 1 at hx
    change 0 * rx.den ≤ rx.num * 1
    omega

theorem rat_pos_add_nonneg {x y : Rat} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      change 0 * rx.den < rx.num * 1 at hx
      change 0 * ry.den ≤ ry.num * 1 at hy
      change 0 * (rx.den * ry.den) < (rx.num * ry.den + ry.num * rx.den) * 1
      have hdx := rx.den_pos
      have hdy := ry.den_pos
      have zx : 0 * rx.den = 0 := Int.zero_mul _
      have zy : 0 * ry.den = 0 := Int.zero_mul _
      have zxy : 0 * (rx.den * ry.den) = 0 := Int.zero_mul _
      have p1 := Int.mul_pos (by omega : 0 < rx.num) hdy
      have p2 := Int.mul_nonneg (by omega : 0 ≤ ry.num) (Int.le_of_lt hdx)
      omega

theorem rat_lt_of_lt_of_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 0 < b := by
  have hd : 0 ≤ b - a := (Q.le_iff_sub_nonneg a b).mp hab
  have heq : a + (b - a) = b := by rat_ring
  rw [← heq]
  exact rat_pos_add_nonneg ha hd

/-! ## 2. Recursive Sylvester Hadamard family `H_{2^k}` -/

abbrev SIdx : Nat → Type
  | 0 => Unit
  | k + 1 => Bool × SIdx k

abbrev sIdxDecEq : (k : Nat) → DecidableEq (SIdx k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    let _ := sIdxDecEq k
    inferInstanceAs (DecidableEq (Bool × SIdx k))

attribute [local instance] sIdxDecEq

def zeroIdx : (k : Nat) → SIdx k
  | 0 => ()
  | k + 1 => (false, zeroIdx k)

def sSum : (k : Nat) → (SIdx k → Rat) → Rat
  | 0, f => f ()
  | k + 1, f => sSum k (fun i => f (false, i)) + sSum k (fun i => f (true, i))

def pow2 : Nat → Rat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_pos : (k : Nat) → (0 : Rat) < pow2 k
  | 0 => by decide
  | k + 1 => Q.mul_pos (by decide : (0 : Rat) < 2) (pow2_pos k)

theorem pow2_sub_one_pos : (k : Nat) → 1 ≤ k → (0 : Rat) < pow2 k - 1
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := pow2_sub_one_pos (k + 1) (by omega)
    have hp := pow2_pos (k + 1)
    have heq : pow2 (k + 2) - 1 = pow2 (k + 1) + (pow2 (k + 1) - 1) := by
      simp only [pow2]; rat_ring
    rw [heq]
    exact rat_pos_add_nonneg hp (rat_le_of_lt ih)

theorem sSum_add : (k : Nat) → (f g : SIdx k → Rat) →
    sSum k (fun i => f i + g i) = sSum k f + sSum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sSum, sSum_add k]
    rat_ring

theorem sSum_sub : (k : Nat) → (f g : SIdx k → Rat) →
    sSum k (fun i => f i - g i) = sSum k f - sSum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sSum, sSum_sub k]
    rat_ring

theorem sSum_smul : (k : Nat) → (c : Rat) → (f : SIdx k → Rat) →
    sSum k (fun i => c * f i) = c * sSum k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    simp only [sSum, sSum_smul k]
    rat_ring

theorem sSum_const : (k : Nat) → (c : Rat) → sSum k (fun _ => c) = pow2 k * c
  | 0, c => by simp only [sSum, pow2]; rat_ring
  | k + 1, c => by
    simp only [sSum, pow2, sSum_const k]
    rat_ring

theorem sSum_nonneg : (k : Nat) → (f : SIdx k → Rat) → (∀ i, 0 ≤ f i) → 0 ≤ sSum k f
  | 0, _f, hf => hf ()
  | k + 1, _f, hf =>
    Q.add_nonneg (sSum_nonneg k _ (fun i => hf (false, i))) (sSum_nonneg k _ (fun i => hf (true, i)))

theorem term_le_sSum : (k : Nat) → (f : SIdx k → Rat) → (∀ i, 0 ≤ f i) → (j : SIdx k) →
    f j ≤ sSum k f
  | 0, f, _, () => rat_le_refl (f ())
  | k + 1, f, hf, (false, j) => by
    simp only [sSum]
    have h1 := term_le_sSum k (fun i => f (false, i)) (fun i => hf (false, i)) j
    have h2 := sSum_nonneg k (fun i => f (true, i)) (fun i => hf (true, i))
    rw [Q.le_iff_sub_nonneg] at h1 ⊢
    have heq : sSum k (fun i => f (false, i)) + sSum k (fun i => f (true, i)) - f (false, j) =
        (sSum k (fun i => f (false, i)) - f (false, j)) + sSum k (fun i => f (true, i)) := by rat_ring
    rw [heq]
    exact Q.add_nonneg h1 h2
  | k + 1, f, hf, (true, j) => by
    simp only [sSum]
    have h1 := sSum_nonneg k (fun i => f (false, i)) (fun i => hf (false, i))
    have h2 := term_le_sSum k (fun i => f (true, i)) (fun i => hf (true, i)) j
    rw [Q.le_iff_sub_nonneg] at h2 ⊢
    have heq : sSum k (fun i => f (false, i)) + sSum k (fun i => f (true, i)) - f (true, j) =
        sSum k (fun i => f (false, i)) + (sSum k (fun i => f (true, i)) - f (true, j)) := by rat_ring
    rw [heq]
    exact Q.add_nonneg h1 h2

def spike (k : Nat) (j : SIdx k) (z : GI) : SIdx k → GI :=
  fun i => if i = j then z else gzero

theorem sSum_on_spike : (k : Nat) → (u : SIdx k → GI → Rat) → (hu0 : ∀ i, u i gzero = 0) →
    (j : SIdx k) → (z : GI) → sSum k (fun i => u i (spike k j z i)) = u j z
  | 0, u, _, (), z => by unfold sSum spike; dsimp only; rw [if_pos rfl]
  | k + 1, u, hu0, (false, j), z => by
    simp only [sSum]
    have hL : (fun i => u (false, i) (spike (k + 1) (false, j) z (false, i))) =
        (fun i => u (false, i) (spike k j z i)) := by
      funext i; unfold spike
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (false, i) ≠ (false, j) := fun e => hij (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hij]
    have hR : (fun i => u (true, i) (spike (k + 1) (false, j) z (true, i))) = fun _ => 0 := by
      funext i; unfold spike
      have hne : (true, i) ≠ (false, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne, hu0 (true, i)]
    rw [hL, hR, sSum_on_spike k (fun i => u (false, i)) (fun i => hu0 (false, i)) j z,
      sSum_const k 0, Q.mul_zero, Q.add_zero]
  | k + 1, u, hu0, (true, j), z => by
    simp only [sSum]
    have hL : (fun i => u (false, i) (spike (k + 1) (true, j) z (false, i))) = fun _ => 0 := by
      funext i; unfold spike
      have hne : (false, i) ≠ (true, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne, hu0 (false, i)]
    have hR : (fun i => u (true, i) (spike (k + 1) (true, j) z (true, i))) =
        (fun i => u (true, i) (spike k j z i)) := by
      funext i; unfold spike
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (true, i) ≠ (true, j) := fun e => hij (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hij]
    rw [hL, hR, sSum_on_spike k (fun i => u (true, i)) (fun i => hu0 (true, i)) j z,
      sSum_const k 0, Q.mul_zero, Q.zero_add]

def sylvester : (k : Nat) → (SIdx k → GI) → (SIdx k → GI)
  | 0, x => x
  | k + 1, x => fun p =>
    let u := sylvester k (fun j => x (false, j)) p.2
    let v := sylvester k (fun j => x (true, j)) p.2
    if p.1 then gsub u v else gadd u v

def sSign : (k : Nat) → SIdx k → SIdx k → Bool
  | 0, (), () => false
  | k + 1, (b1, i1), (b2, i2) => xor (b1 && b2) (sSign k i1 i2)

theorem sSign_symm : (k : Nat) → (i j : SIdx k) → sSign k i j = sSign k j i
  | 0, (), () => rfl
  | k + 1, (b1, i1), (b2, i2) => by
    simp only [sSign, sSign_symm k i1 i2]
    cases b1 <;> cases b2 <;> rfl

theorem sSign_zero_right : (k : Nat) → (i : SIdx k) → sSign k i (zeroIdx k) = false
  | 0, () => rfl
  | k + 1, (b, i) => by simp [sSign, zeroIdx, sSign_zero_right k i]

theorem sylvester_zero : (k : Nat) → sylvester k (fun _ => gzero) = (fun _ => gzero)
  | 0 => rfl
  | k + 1 => by
    funext ⟨b, i⟩
    simp only [sylvester, sylvester_zero k]
    cases b <;> rfl

theorem sylvester_spike : (k : Nat) → (j : SIdx k) → (z : GI) → (i : SIdx k) →
    sylvester k (spike k j z) i = (if sSign k i j then gneg z else z)
  | 0, (), z, () => by unfold sylvester spike sSign; rw [if_pos rfl]; rfl
  | k + 1, (false, j), z, (b, i) => by
    have hL : (fun m => spike (k + 1) (false, j) z (false, m)) = spike k j z := by
      funext m; unfold spike
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, if_pos rfl]
      · have hne : (false, m) ≠ (false, j) := fun e => hmj (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hmj]
    have hR : (fun m => spike (k + 1) (false, j) z (true, m)) = (fun _ => gzero) := by
      funext m; unfold spike
      have hne : (true, m) ≠ (false, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne]
    simp only [sylvester, sSign, Bool.and_false, Bool.false_xor, hL, hR, sylvester_zero k,
      sylvester_spike k j z i]
    cases b <;> cases sSign k i j <;> cases z <;> simp [gadd, gsub, gneg, gzero]
  | k + 1, (true, j), z, (b, i) => by
    have hL : (fun m => spike (k + 1) (true, j) z (false, m)) = (fun _ => gzero) := by
      funext m; unfold spike
      have hne : (false, m) ≠ (true, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne]
    have hR : (fun m => spike (k + 1) (true, j) z (true, m)) = spike k j z := by
      funext m; unfold spike
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, if_pos rfl]
      · have hne : (true, m) ≠ (true, j) := fun e => hmj (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hmj]
    simp only [sylvester, sSign, Bool.and_true, hL, hR, sylvester_zero k,
      sylvester_spike k j z i]
    cases b <;> cases sSign k i j <;> cases z <;> simp [gadd, gsub, gneg, gzero]

def sylvesterRat : (k : Nat) → (SIdx k → Rat) → (SIdx k → Rat)
  | 0, f => f
  | k + 1, f => fun p =>
    let u := sylvesterRat k (fun j => f (false, j)) p.2
    let v := sylvesterRat k (fun j => f (true, j)) p.2
    if p.1 then u - v else u + v

theorem sylvesterRat_sq : (k : Nat) → (f : SIdx k → Rat) → (i : SIdx k) →
    sylvesterRat k (sylvesterRat k f) i = pow2 k * f i
  | 0, f, () => by simp only [sylvesterRat, pow2]; rat_ring
  | k + 1, f, (b, i) => by
    have lin_add : ∀ (m : Nat) (g1 g2 : SIdx m → Rat) (x : SIdx m),
        sylvesterRat m (fun y => g1 y + g2 y) x = sylvesterRat m g1 x + sylvesterRat m g2 x := by
      intro m
      induction m with
      | zero => intro _ _ (); rfl
      | succ m ih =>
        intro g1 g2 ⟨bb, xx⟩
        simp only [sylvesterRat, ih]
        cases bb <;> dsimp <;> rat_ring
    have lin_sub : ∀ (m : Nat) (g1 g2 : SIdx m → Rat) (x : SIdx m),
        sylvesterRat m (fun y => g1 y - g2 y) x = sylvesterRat m g1 x - sylvesterRat m g2 x := by
      intro m
      induction m with
      | zero => intro _ _ (); rfl
      | succ m ih =>
        intro g1 g2 ⟨bb, xx⟩
        simp only [sylvesterRat, ih]
        cases bb <;> dsimp <;> rat_ring
    simp only [sylvesterRat, pow2, ite_true, Bool.false_eq_true, ite_false]
    rw [lin_add k, lin_sub k, sylvesterRat_sq k, sylvesterRat_sq k]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> rat_ring

theorem sylvesterRat_as_signed_sum : (k : Nat) → (f : SIdx k → Rat) → (j : SIdx k) →
    sSum k (fun i => if sSign k i j then -f i else f i) = sylvesterRat k f j
  | 0, f, () => rfl
  | k + 1, f, (b, j) => by
    simp only [sSum, sylvesterRat, sSign]
    cases b with
    | false =>
      simp only [Bool.and_false, Bool.false_xor]
      rw [sylvesterRat_as_signed_sum k (fun i => f (false, i)) j,
          sylvesterRat_as_signed_sum k (fun i => f (true, i)) j]
      rfl
    | true =>
      simp only [Bool.and_true, Bool.false_xor, ite_true]
      have hneg : (fun i => if xor true (sSign k i j) then -f (true, i) else f (true, i)) =
          (fun i => (-1 : Rat) * (if sSign k i j then -f (true, i) else f (true, i))) := by
        funext i; cases sSign k i j <;> simp <;> rat_ring
      rw [hneg, sSum_smul k (-1),
          sylvesterRat_as_signed_sum k (fun i => f (false, i)) j,
          sylvesterRat_as_signed_sum k (fun i => f (true, i)) j]
      rat_ring

/-! ## 3. Separable rigidity for `H_{2^k}` (`k ≥ 1`) -/

structure SeparableKeep (k : Nat) (u : SIdx k → GI → Rat) (c : Rat) : Prop where
  anchored : ∀ j, u j gzero = 0
  nonneg : ∀ j z, 0 ≤ u j z
  nontrivial : ∃ j0 z0, 0 < u j0 z0
  keeps : ∀ x : SIdx k → GI,
    sSum k (fun i => u i (sylvester k x i)) = c * sSum k (fun j => u j (x j))

theorem paired_spike_identity {k : Nat} {u : SIdx k → GI → Rat} {c : Rat}
    (h : SeparableKeep k u c) (j : SIdx k) (z : GI) :
    sSum k (fun i => u i z + u i (gneg z)) = c * (u j z + u j (gneg z)) := by
  have h1 := h.keeps (spike k j z)
  have h2 := h.keeps (spike k j (gneg z))
  rw [sSum_on_spike k u h.anchored j z] at h1
  rw [sSum_on_spike k u h.anchored j (gneg z)] at h2
  have hsum : sSum k (fun i => u i (sylvester k (spike k j z) i)) +
      sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) =
      sSum k (fun i => u i z + u i (gneg z)) := by
    rw [← sSum_add]
    congr 1; funext i
    rw [sylvester_spike k j z i, sylvester_spike k j (gneg z) i, gneg_gneg]
    cases sSign k i j <;> simp [Q.add_comm]
  calc sSum k (fun i => u i z + u i (gneg z))
    _ = sSum k (fun i => u i (sylvester k (spike k j z) i)) +
        sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) := hsum.symm
    _ = c * u j z + c * u j (gneg z) := by rw [h1, h2]
    _ = c * (u j z + u j (gneg z)) := by rat_ring

theorem separable_multiplier_forced {k : Nat} {u : SIdx k → GI → Rat} {c : Rat}
    (h : SeparableKeep k u c) : c = pow2 k := by
  obtain ⟨j0, z0, hpos⟩ := h.nontrivial
  let v := fun j => u j z0 + u j (gneg z0)
  let S := sSum k v
  have hS_each : ∀ j, S = c * v j := fun j => paired_spike_identity h j z0
  have hsum : sSum k (fun _ => S) = sSum k (fun j => c * v j) := by
    congr 1; funext j; exact hS_each j
  rw [sSum_const k S, sSum_smul k c v] at hsum
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j => Q.add_nonneg (h.nonneg j z0) (h.nonneg j (gneg z0))
  have hv0_ge : u j0 z0 ≤ v j0 := by
    rw [Q.le_iff_sub_nonneg]
    have heq : v j0 - u j0 z0 = u j0 (gneg z0) := by dsimp [v]; rat_ring
    rw [heq]; exact h.nonneg j0 (gneg z0)
  have hS_ge_v0 : v j0 ≤ S := term_le_sSum k v hv_nonneg j0
  have hS_pos : 0 < S := by
    have hge : u j0 z0 ≤ S := by
      rw [Q.le_iff_sub_nonneg] at hv0_ge hS_ge_v0 ⊢
      have heq : S - u j0 z0 = (S - v j0) + (v j0 - u j0 z0) := by rat_ring
      rw [heq]; exact Q.add_nonneg hS_ge_v0 hv0_ge
    exact rat_lt_of_lt_of_le hpos hge
  have hcomm : S * pow2 k = S * c := by
    calc S * pow2 k = pow2 k * S := Q.mul_comm _ _
      _ = c * S := hsum
      _ = S * c := Q.mul_comm _ _
  exact (rat_cancel_pos_left hS_pos hcomm).symm

/-- At `N = 4` (`k = 2`), no separable weight-keeping readout has multiplier `c = 2`. -/
theorem n4_c_ne_two {u : SIdx 2 → GI → Rat} {c : Rat} (h : SeparableKeep 2 u c) : c ≠ 2 := by
  rw [separable_multiplier_forced h]
  decide

theorem separable_even_and_equal {k : Nat} (hk : 1 ≤ k) {u : SIdx k → GI → Rat} {c : Rat}
    (h : SeparableKeep k u c) :
    (∀ j z, u j (gneg z) = u j z) ∧ (∀ j z, u j z = u (zeroIdx k) z) := by
  have hc : c = pow2 k := separable_multiplier_forced h
  have heven : ∀ z j, u j (gneg z) = u j z := by
    intro z
    let d : SIdx k → Rat := fun i => u i z - u i (gneg z)
    have hd_eig : ∀ j, sylvesterRat k d j = pow2 k * d j := by
      intro j
      have h1 := h.keeps (spike k j z)
      have h2 := h.keeps (spike k j (gneg z))
      rw [sSum_on_spike k u h.anchored j z, hc] at h1
      rw [sSum_on_spike k u h.anchored j (gneg z), hc] at h2
      have hsub : sSum k (fun i => u i (sylvester k (spike k j z) i)) -
          sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) =
          sSum k (fun i => if sSign k i j then -d i else d i) := by
        rw [← sSum_sub]
        congr 1; funext i
        rw [sylvester_spike k j z i, sylvester_spike k j (gneg z) i, gneg_gneg]
        cases sSign k i j <;> dsimp [d] <;> rat_ring
      rw [sylvesterRat_as_signed_sum k d j] at hsub
      calc sylvesterRat k d j
        _ = sSum k (fun i => u i (sylvester k (spike k j z) i)) -
            sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) := hsub.symm
        _ = pow2 k * u j z - pow2 k * u j (gneg z) := by rw [h1, h2]
        _ = pow2 k * d j := by dsimp [d]; rat_ring
    have hd_fun : sylvesterRat k d = (fun j => pow2 k * d j) := funext hd_eig
    intro j
    have hsq := sylvesterRat_sq k d j
    have hlin : sylvesterRat k (fun m => pow2 k * d m) j = pow2 k * sylvesterRat k d j := by
      have smul_lem : ∀ (m : Nat) (s : Rat) (g : SIdx m → Rat) (x : SIdx m),
          sylvesterRat m (fun y => s * g y) x = s * sylvesterRat m g x := by
        intro m s
        induction m with
        | zero => intro _ (); rfl
        | succ m ih =>
          intro g ⟨b, x⟩
          simp only [sylvesterRat, ih]
          cases b <;> dsimp <;> rat_ring
      exact smul_lem k (pow2 k) d j
    rw [hd_fun, hlin, hd_eig j] at hsq
    have hzero : (pow2 k * (pow2 k - 1)) * d j = (pow2 k * (pow2 k - 1)) * 0 := by
      rw [Q.mul_zero]
      apply Q.eq_of_sub_eq_zero
      calc (pow2 k * (pow2 k - 1)) * d j - 0
        _ = pow2 k * (pow2 k * d j) - pow2 k * d j := by rat_ring
        _ = pow2 k * d j - pow2 k * d j := by rw [hsq]
        _ = 0 := Q.sub_self _
    have hfac_pos : 0 < pow2 k * (pow2 k - 1) :=
      Q.mul_pos (pow2_pos k) (pow2_sub_one_pos k hk)
    have hdj := rat_cancel_pos_left hfac_pos hzero
    exact (Q.eq_of_sub_eq_zero hdj).symm
  refine ⟨fun j z => heven z j, ?_⟩
  intro j z
  have hj := paired_spike_identity h j z
  have h0 := paired_spike_identity h (zeroIdx k) z
  rw [hc, heven z j] at hj
  rw [hc, heven z (zeroIdx k)] at h0
  have heq : (2 * pow2 k) * u j z = (2 * pow2 k) * u (zeroIdx k) z := by
    have p1 : pow2 k * (u j z + u j z) = (2 * pow2 k) * u j z := by rat_ring
    have p2 : pow2 k * (u (zeroIdx k) z + u (zeroIdx k) z) = (2 * pow2 k) * u (zeroIdx k) z := by rat_ring
    rw [← p1, ← hj, h0, p2]
  exact rat_cancel_pos_left (Q.mul_pos (by decide : (0 : Rat) < 2) (pow2_pos k)) heq

def twoSpike (k : Nat) (a b : GI) : SIdx (k + 1) → GI
  | (false, i) => spike k (zeroIdx k) a i
  | (true, i) => spike k (zeroIdx k) b i

theorem sylvester_twoSpike (k : Nat) (a b : GI) (i : SIdx k) :
    sylvester (k + 1) (twoSpike k a b) (false, i) = gadd a b ∧
    sylvester (k + 1) (twoSpike k a b) (true, i) = gsub a b := by
  have hL : (fun j => twoSpike k a b (false, j)) = spike k (zeroIdx k) a := rfl
  have hR : (fun j => twoSpike k a b (true, j)) = spike k (zeroIdx k) b := rfl
  simp only [sylvester, hL, hR, sylvester_spike k (zeroIdx k), sSign_zero_right k i, if_false]
  exact ⟨rfl, rfl⟩

theorem separable_parallelogram {k : Nat} {u : SIdx (k + 1) → GI → Rat} {c : Rat}
    (h : SeparableKeep (k + 1) u c) (a b : GI) :
    let q := u (zeroIdx (k + 1))
    q (gadd a b) + q (gsub a b) = 2 * (q a + q b) := by
  dsimp only
  have hc := separable_multiplier_forced h
  obtain ⟨_, heq_all⟩ := separable_even_and_equal (by omega) h
  let q := u (zeroIdx (k + 1))
  have hkeep := h.keeps (twoSpike k a b)
  have hLHS : sSum (k + 1) (fun p => u p (sylvester (k + 1) (twoSpike k a b) p)) =
      pow2 k * (q (gadd a b) + q (gsub a b)) := by
    simp only [sSum]
    have h0 : (fun i => u (false, i) (sylvester (k + 1) (twoSpike k a b) (false, i))) =
        (fun _ => q (gadd a b)) := by
      funext i
      rw [(sylvester_twoSpike k a b i).1, heq_all (false, i)]
    have h1 : (fun i => u (true, i) (sylvester (k + 1) (twoSpike k a b) (true, i))) =
        (fun _ => q (gsub a b)) := by
      funext i
      rw [(sylvester_twoSpike k a b i).2, heq_all (true, i)]
    rw [h0, h1, sSum_const k, sSum_const k]
    rat_ring
  have hRHS : sSum (k + 1) (fun p => u p (twoSpike k a b p)) = q a + q b := by
    simp only [sSum, twoSpike]
    have h0 : (fun i => u (false, i) (spike k (zeroIdx k) a i)) =
        (fun i => q (spike k (zeroIdx k) a i)) := by
      funext i; exact heq_all (false, i) _
    have h1 : (fun i => u (true, i) (spike k (zeroIdx k) b i)) =
        (fun i => q (spike k (zeroIdx k) b i)) := by
      funext i; exact heq_all (true, i) _
    rw [h0, h1,
        sSum_on_spike k (fun _ => q) (fun _ => h.anchored (zeroIdx (k + 1))) (zeroIdx k) a,
        sSum_on_spike k (fun _ => q) (fun _ => h.anchored (zeroIdx (k + 1))) (zeroIdx k) b]
  rw [hLHS, hRHS, hc] at hkeep
  apply rat_cancel_pos_left (pow2_pos k)
  calc pow2 k * (q (gadd a b) + q (gsub a b))
    _ = pow2 (k + 1) * (q a + q b) := hkeep
    _ = pow2 k * (2 * (q a + q b)) := by simp only [pow2]; rat_ring

/-! ## 4. Lattice polarization and rational PSD binary quadratic forms -/

def evalQ (A B C : Rat) (z : GI) : Rat :=
  A * Q.ofInt z.1 * Q.ofInt z.1 + 2 * B * Q.ofInt z.1 * Q.ofInt z.2 + C * Q.ofInt z.2 * Q.ofInt z.2

def IsPSD (A B C : Rat) : Prop :=
  0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ A * C - B * B

theorem evalQ_zero (A B C : Rat) : evalQ A B C gzero = 0 := by
  dsimp [evalQ, gzero]
  have z0 : Q.ofInt 0 = 0 := rfl
  rw [z0]
  rat_ring

theorem evalQ_parallelogram (A B C : Rat) (x y : GI) :
    evalQ A B C (gadd x y) + evalQ A B C (gsub x y) = 2 * (evalQ A B C x + evalQ A B C y) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  have p_sq : ∀ u v : Int,
      Q.ofInt (u + v) * Q.ofInt (u + v) + Q.ofInt (u - v) * Q.ofInt (u - v) =
      2 * (Q.ofInt u * Q.ofInt u + Q.ofInt v * Q.ofInt v) := by
    intro u v
    have hi : (u + v) * (u + v) + (u - v) * (u - v) = (u * u + v * v) + (u * u + v * v) := by int_ring
    rw [← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_add, hi, rat_ofInt_add, rat_ofInt_add,
      rat_ofInt_mul, rat_ofInt_mul, Q.two_mul]
  have p_bi :
      Q.ofInt (x1 + y1) * Q.ofInt (x2 + y2) + Q.ofInt (x1 - y1) * Q.ofInt (x2 - y2) =
      2 * (Q.ofInt x1 * Q.ofInt x2 + Q.ofInt y1 * Q.ofInt y2) := by
    have hi : (x1 + y1) * (x2 + y2) + (x1 - y1) * (x2 - y2) =
        (x1 * x2 + y1 * y2) + (x1 * x2 + y1 * y2) := by int_ring
    rw [← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_add, hi, rat_ofInt_add, rat_ofInt_add,
      rat_ofInt_mul, rat_ofInt_mul, Q.two_mul]
  dsimp [evalQ, gadd, gsub]
  have lhs_grp :
      A * Q.ofInt (x1 + y1) * Q.ofInt (x1 + y1) + 2 * B * Q.ofInt (x1 + y1) * Q.ofInt (x2 + y2) +
        C * Q.ofInt (x2 + y2) * Q.ofInt (x2 + y2) +
      (A * Q.ofInt (x1 - y1) * Q.ofInt (x1 - y1) + 2 * B * Q.ofInt (x1 - y1) * Q.ofInt (x2 - y2) +
        C * Q.ofInt (x2 - y2) * Q.ofInt (x2 - y2)) =
      A * (Q.ofInt (x1 + y1) * Q.ofInt (x1 + y1) + Q.ofInt (x1 - y1) * Q.ofInt (x1 - y1)) +
      (2 * B) * (Q.ofInt (x1 + y1) * Q.ofInt (x2 + y2) + Q.ofInt (x1 - y1) * Q.ofInt (x2 - y2)) +
      C * (Q.ofInt (x2 + y2) * Q.ofInt (x2 + y2) + Q.ofInt (x2 - y2) * Q.ofInt (x2 - y2)) := by
    q_expand; ac_rfl
  rw [lhs_grp, p_sq x1 y1, p_bi, p_sq x2 y2]
  q_expand; ac_rfl

theorem parallelogram_even {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (y : GI) :
    q (gneg y) = q y := by
  have h := hp gzero y
  have e1 : gadd gzero y = y := by cases y; simp [gadd, gzero]
  have e2 : gsub gzero y = gneg y := by cases y; simp [gsub, gneg, gzero]
  rw [e1, e2, hq0] at h
  apply Q.eq_of_sub_eq_zero
  calc q (gneg y) - q y
    _ = (q y + q (gneg y)) - 2 * (0 + q y) := by rat_ring
    _ = 2 * (0 + q y) - 2 * (0 + q y) := by rw [h]
    _ = 0 := Q.sub_self _

theorem parallelogram_double {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x : GI) :
    q (gadd x x) = 4 * q x := by
  have h := hp x x
  have e2 : gsub x x = gzero := by cases x; simp [gsub, gzero]
  rw [e2, hq0, Q.add_zero] at h
  have e4 : (2 : Rat) * (q x + q x) = 4 * q x := by
    have h4 : (4 : Rat) = 2 * 2 := rfl
    rw [h4]; rat_ring
  rw [← e4]; exact h

def polarD (q : GI → Rat) (x y : GI) : Rat := q (gadd x y) - q (gsub x y)

theorem polarD_symm {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x y : GI) :
    polarD q x y = polarD q y x := by
  dsimp [polarD]
  have e1 : gadd x y = gadd y x := by cases x; cases y; simp [gadd]; constructor <;> omega
  have e2 : gsub x y = gneg (gsub y x) := by cases x; cases y; simp [gsub, gneg]; constructor <;> omega
  rw [e1, e2, parallelogram_even hq0 hp]

theorem polarD_neg_left {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x y : GI) :
    polarD q (gneg x) y = -polarD q x y := by
  dsimp [polarD]
  have e1 : gadd (gneg x) y = gneg (gsub x y) := by cases x; cases y; simp [gadd, gsub, gneg]; constructor <;> omega
  have e2 : gsub (gneg x) y = gneg (gadd x y) := by cases x; cases y; simp [gadd, gsub, gneg]; constructor <;> omega
  rw [e1, e2, parallelogram_even hq0 hp, parallelogram_even hq0 hp]
  rat_ring

theorem polarD_add_left {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x t y : GI) :
    polarD q (gadd x t) y = polarD q x y + polarD q t y := by
  have mid : ∀ u v : GI, polarD q (gadd u v) y + polarD q (gsub u v) y = 2 * polarD q u y := by
    intro u v
    have h1 := hp (gadd u y) v
    have h2 := hp (gsub u y) v
    have a1 : gadd (gadd u y) v = gadd (gadd u v) y := by cases u; cases v; cases y; simp [gadd]; constructor <;> omega
    have a2 : gsub (gadd u y) v = gadd (gsub u v) y := by cases u; cases v; cases y; simp [gadd, gsub]; constructor <;> omega
    have b1 : gadd (gsub u y) v = gsub (gadd u v) y := by cases u; cases v; cases y; simp [gadd, gsub]; constructor <;> omega
    have b2 : gsub (gsub u y) v = gsub (gsub u v) y := by cases u; cases v; cases y; simp [gsub]; constructor <;> omega
    rw [a1, a2] at h1
    rw [b1, b2] at h2
    dsimp [polarD]
    apply Q.eq_of_sub_eq_zero
    calc (q (gadd (gadd u v) y) - q (gsub (gadd u v) y) +
          (q (gadd (gsub u v) y) - q (gsub (gsub u v) y))) -
          2 * (q (gadd u y) - q (gsub u y))
      _ = (q (gadd (gadd u v) y) + q (gadd (gsub u v) y)) -
          (q (gsub (gadd u v) y) + q (gsub (gsub u v) y)) -
          2 * (q (gadd u y) - q (gsub u y)) := by rat_ring
      _ = 2 * (q (gadd u y) + q v) - 2 * (q (gsub u y) + q v) -
          2 * (q (gadd u y) - q (gsub u y)) := by rw [h1, h2]
      _ = 0 := by rat_ring
  have m1 := mid x t
  have m2 := mid t x
  have eg : gadd t x = gadd x t := by cases x; cases t; simp [gadd]; constructor <;> omega
  have es : gsub t x = gneg (gsub x t) := by cases x; cases t; simp [gsub, gneg]; constructor <;> omega
  rw [eg, es, polarD_neg_left hq0 hp] at m2
  apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
  calc 2 * polarD q (gadd x t) y
    _ = (polarD q (gadd x t) y + polarD q (gsub x t) y) +
        (polarD q (gadd x t) y + -polarD q (gsub x t) y) := by rat_ring
    _ = 2 * polarD q x y + 2 * polarD q t y := by rw [m1, m2]
    _ = 2 * (polarD q x y + polarD q t y) := by rat_ring

theorem polarD_scale_nat {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) :
    (n : Nat) → (x y : GI) → polarD q (gscale (Int.ofNat n) x) y = Q.ofInt (Int.ofNat n) * polarD q x y
  | 0, x, y => by
    have e0 : gscale 0 x = gzero := by cases x; simp [gscale, gzero]
    change polarD q (gscale 0 x) y = Q.ofInt 0 * polarD q x y
    rw [e0]
    dsimp [polarD]
    have a1 : gadd gzero y = y := by cases y; simp [gadd, gzero]
    have a2 : gsub gzero y = gneg y := by cases y; simp [gsub, gneg, gzero]
    rw [a1, a2, parallelogram_even hq0 hp, Q.sub_self]
    have z0 : Q.ofInt 0 = 0 := rfl
    rw [z0, Q.zero_mul]
  | n + 1, x, y => by
    have en : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    have es : gscale (Int.ofNat (n + 1)) x = gadd (gscale (Int.ofNat n) x) x := by
      rw [en]; cases x; simp only [gscale, gadd, Prod.mk.injEq]; constructor <;> int_ring
    rw [es, polarD_add_left hq0 hp, polarD_scale_nat hq0 hp n x y, en, rat_ofInt_add]
    have e1 : Q.ofInt 1 = 1 := rfl
    rw [e1]; rat_ring

theorem polarD_scale_int {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (m : Int) (x y : GI) :
    polarD q (gscale m x) y = Q.ofInt m * polarD q x y := by
  if hm : 0 ≤ m then
    have hn : m = Int.ofNat m.toNat := (Int.toNat_of_nonneg hm).symm
    rw [hn]; exact polarD_scale_nat hq0 hp m.toNat x y
  else
    have hpos : 0 ≤ -m := by omega
    have hn : -m = Int.ofNat (-m).toNat := (Int.toNat_of_nonneg hpos).symm
    have eg : gscale m x = gneg (gscale (-m) x) := by
      cases x; simp only [gscale, gneg, Prod.mk.injEq]; constructor <;> int_ring
    rw [eg, polarD_neg_left hq0 hp, hn, polarD_scale_nat hq0 hp (-m).toNat x y, ← hn, rat_ofInt_neg]
    rat_ring

theorem parallelogram_iff_quadratic (q : GI → Rat) :
    (q gzero = 0 ∧ ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) ↔
    ∃ A B C : Rat, ∀ z, q z = evalQ A B C z := by
  constructor
  · rintro ⟨hq0, hp⟩
    let A := q gone
    let C := q gi
    let B := (q (gadd gone gi) - A - C) / 2
    refine ⟨A, B, C, fun z => ?_⟩
    have hdiag : ∀ w, polarD q w w = 4 * q w := by
      intro w
      dsimp [polarD]
      have ew : gsub w w = gzero := by cases w; simp [gsub, gzero]
      rw [ew, hq0, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
      exact parallelogram_double hq0 hp w
    have hD11 : polarD q gone gone = 4 * A := hdiag gone
    have hD22 : polarD q gi gi = 4 * C := hdiag gi
    have hD12 : polarD q gone gi = 4 * B := by
      have hp12 := hp gone gi
      dsimp [polarD, B, A, C]
      have h2ne : (2 : Rat) ≠ 0 := by decide
      have h4 : (4 : Rat) * ((q (gadd gone gi) - q gone - q gi) / 2) =
          2 * (q (gadd gone gi) - q gone - q gi) := by
        have e4 : (4 : Rat) = 2 * 2 := rfl
        rw [e4, Q.mul_assoc, Q.mul_div_cancel h2ne]
      rw [h4]
      apply Q.eq_of_sub_eq_zero
      calc (q (gadd gone gi) - q (gsub gone gi)) - 2 * (q (gadd gone gi) - q gone - q gi)
        _ = 2 * (q gone + q gi) - (q (gadd gone gi) + q (gsub gone gi)) := by rat_ring
        _ = 2 * (q gone + q gi) - 2 * (q gone + q gi) := by rw [hp12]
        _ = 0 := Q.sub_self _
    have hz : polarD q z z = 4 * evalQ A B C z := by
      conv => lhs; arg 2; rw [gi_basis_decomp z]
      rw [polarD_add_left hq0 hp, polarD_scale_int hq0 hp, polarD_scale_int hq0 hp]
      rw [polarD_symm hq0 hp gone z, polarD_symm hq0 hp gi z]
      conv => lhs; arg 1; arg 2; arg 2; rw [gi_basis_decomp z]
      conv => lhs; arg 2; arg 2; arg 2; rw [gi_basis_decomp z]
      rw [polarD_add_left hq0 hp, polarD_add_left hq0 hp]
      rw [polarD_scale_int hq0 hp, polarD_scale_int hq0 hp,
          polarD_scale_int hq0 hp, polarD_scale_int hq0 hp]
      rw [polarD_symm hq0 hp gone gone, polarD_symm hq0 hp gi gone,
          polarD_symm hq0 hp gi gi, hD11, hD12, hD22]
      dsimp [evalQ]
      have e4 : (4 : Rat) = 2 + 2 := rfl
      rw [e4]; q_expand; ac_rfl
    rw [hdiag z] at hz
    exact rat_cancel_pos_left (by decide : (0 : Rat) < 4) hz
  · rintro ⟨A, B, C, hq⟩
    have hfn : q = evalQ A B C := funext hq
    rw [hfn]
    exact ⟨evalQ_zero A B C, evalQ_parallelogram A B C⟩

/-- PSD equivalence over `Rat`, checked on integer lattice points with zero reals or limits. -/
theorem nonneg_quadratic_iff_psd (A B C : Rat) :
    (∀ z : GI, 0 ≤ evalQ A B C z) ↔ IsPSD A B C := by
  constructor
  · intro hnn
    have hA : 0 ≤ A := by
      have h := hnn gone
      have e : evalQ A B C gone = A := by
        dsimp [evalQ, gone]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rwa [e] at h
    have hC : 0 ≤ C := by
      have h := hnn gi
      have e : evalQ A B C gi = C := by
        dsimp [evalQ, gi]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rwa [e] at h
    refine ⟨hA, hC, ?_⟩
    by_cases hA0 : A = 0
    · by_cases hC0 : C = 0
      · have h1 := hnn (1, 1)
        have h2 := hnn (1, -1)
        have e1 : evalQ A B C (1, 1) = 2 * B := by
          rw [hA0, hC0]; dsimp [evalQ]
          have o1 : Q.ofInt 1 = 1 := rfl
          rw [o1]; rat_ring
        have e2 : evalQ A B C (1, -1) = -(2 * B) := by
          rw [hA0, hC0]; dsimp [evalQ]
          have o1 : Q.ofInt 1 = 1 := rfl
          have om1 : Q.ofInt (-1) = -1 := rat_ofInt_neg 1
          rw [o1, om1]; rat_ring
        rw [e1] at h1
        rw [e2] at h2
        have h2B0 : 2 * B = 0 := by
          apply rat_eq_zero_of_antisymm h1
          rw [Q.le_iff_sub_nonneg, Q.sub_eq_add_neg, Q.zero_add]; exact h2
        have hB0 : B = 0 := rat_cancel_pos_left (by decide : (0 : Rat) < 2) (by rw [h2B0, Q.mul_zero])
        rw [hA0, hC0, hB0]
        have z0 : (0 : Rat) * 0 - 0 * 0 = 0 := by rat_ring
        rw [z0]; exact rat_ofInt_nonneg (Int.le_refl 0)
      · have hCpos : 0 < C := Q.pos_of_nonneg_of_ne_zero hC hC0
        induction B using Quotient.ind with
        | _ rb =>
          induction C using Quotient.ind with
          | _ rc =>
            let d : Int := rb.den * rc.den
            have hd_pos : 0 < d := Int.mul_pos rb.den_pos rc.den_pos
            let mB : Int := rb.num * rc.den
            let mC : Int := rc.num * rb.den
            have hmB : Q.ofInt d * Q.mk rb = Q.ofInt mB := by
              apply Quotient.sound
              change (d * rb.num) * 1 = mB * (1 * rb.den)
              dsimp [mB, d]; int_ring
            have hmC : Q.ofInt d * Q.mk rc = Q.ofInt mC := by
              apply Quotient.sound
              change (d * rc.num) * 1 = mC * (1 * rc.den)
              dsimp [mB, mC, d]; int_ring
            let x0 : Int := -(mC + 1)
            let y0 : Int := 2 * mB
            have hpt2 := hnn (x0, y0)
            have heval : Q.ofInt d * evalQ 0 (Q.mk rb) (Q.mk rc) (x0, y0) =
                Q.ofInt (-4 * (mB * mB)) := by
              dsimp [evalQ]
              have lhs_eq : Q.ofInt d * (0 * Q.ofInt x0 * Q.ofInt x0 +
                  2 * Q.mk rb * Q.ofInt x0 * Q.ofInt y0 +
                  Q.mk rc * Q.ofInt y0 * Q.ofInt y0) =
                  Q.ofInt 2 * (Q.ofInt d * Q.mk rb) * Q.ofInt x0 * Q.ofInt y0 +
                  (Q.ofInt d * Q.mk rc) * Q.ofInt y0 * Q.ofInt y0 := by
                change Q.ofInt d * (0 * Q.ofInt x0 * Q.ofInt x0 +
                  Q.ofInt 2 * Q.mk rb * Q.ofInt x0 * Q.ofInt y0 +
                  Q.mk rc * Q.ofInt y0 * Q.ofInt y0) = _
                q_expand; ac_rfl
              rw [lhs_eq, hmB, hmC, ← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_mul,
                ← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_add]
              apply congrArg Q.ofInt
              dsimp [x0, y0]
              have h4 : (-4 : Int) * (mB * mB) = -((mB * mB + mB * mB) + (mB * mB + mB * mB)) := by omega
              have h2y : 2 * mB = mB + mB := Int.two_mul _
              have h2t : (2 : Int) * mB * -(mC + 1) = -((mB + mB) * (mC + 1)) := by
                rw [h2y, Int.mul_neg]
              rw [h4, h2t, h2y]
              int_ring
            rw [hA0] at hpt2 ⊢
            have hge0 : (0 : Rat) ≤ Q.ofInt (-4 * (mB * mB)) := by
              rw [← heval]
              exact Q.mul_nonneg (rat_ofInt_nonneg (Int.le_of_lt hd_pos)) hpt2
            change 0 * 1 ≤ (-4 * (mB * mB)) * 1 at hge0
            have hmB_sq := int_sq_nonneg mB
            have hmB0 : mB = 0 := by
              if hz : mB = 0 then exact hz
              else have := int_sq_pos hz; omega
            have hrb0 : rb.num = 0 := by
              have hrc_pos := rc.den_pos
              dsimp [mB] at hmB0
              exact (int_mul_eq_zero hmB0).resolve_right (by omega)
            have hB0 : Q.mk rb = 0 := (Q.mk_eq_zero_iff rb).mpr hrb0
            change 0 ≤ 0 * Q.mk rc - Q.mk rb * Q.mk rb
            rw [hB0]
            have z0 : (0 : Rat) * Q.mk rc - 0 * 0 = 0 := by rat_ring
            rw [z0]; exact rat_ofInt_nonneg (Int.le_refl 0)
    · have hApos : 0 < A := Q.pos_of_nonneg_of_ne_zero hA hA0
      induction A using Quotient.ind with
      | _ ra =>
        induction B using Quotient.ind with
        | _ rb =>
          induction C using Quotient.ind with
          | _ rc =>
            let d : Int := ra.den * rb.den * rc.den
            have hd_pos : 0 < d := Int.mul_pos (Int.mul_pos ra.den_pos rb.den_pos) rc.den_pos
            let mA : Int := ra.num * rb.den * rc.den
            let mB : Int := rb.num * ra.den * rc.den
            have hmA : Q.ofInt mA = Q.ofInt d * Q.mk ra := by
              apply Quotient.sound
              change mA * (1 * ra.den) = (d * ra.num) * 1
              dsimp [mA, d]; int_ring
            have hmB : Q.ofInt mB = Q.ofInt d * Q.mk rb := by
              apply Quotient.sound
              change mB * (1 * rb.den) = (d * rb.num) * 1
              dsimp [mB, d]; int_ring
            have hpt := hnn (-mB, mA)
            have heval : evalQ (Q.mk ra) (Q.mk rb) (Q.mk rc) (-mB, mA) =
                (Q.ofInt d * Q.ofInt d * Q.mk ra) * (Q.mk ra * Q.mk rc - Q.mk rb * Q.mk rb) := by
              dsimp [evalQ]
              rw [rat_ofInt_neg, hmA, hmB]
              generalize Q.ofInt d = qd
              generalize Q.mk ra = qa
              generalize Q.mk rb = qb
              generalize Q.mk rc = qc
              have t1 : qa * -(qd * qb) * -(qd * qb) = (qd * qd * qa) * (qb * qb) := by q_expand; ac_rfl
              have t2 : 2 * qb * -(qd * qb) * (qd * qa) =
                  -((qd * qd * qa) * (qb * qb) + (qd * qd * qa) * (qb * qb)) := by q_expand; ac_rfl
              have t3 : qc * (qd * qa) * (qd * qa) = (qd * qd * qa) * (qa * qc) := by ac_rfl
              rw [t1, t2, t3]
              generalize qd * qd * qa = F
              generalize qb * qb = B2
              generalize qa * qc = AC
              rat_ring
            rw [heval] at hpt
            have hfac : 0 < Q.ofInt d * Q.ofInt d * Q.mk ra :=
              Q.mul_pos (Q.mul_pos (rat_ofInt_pos hd_pos) (rat_ofInt_pos hd_pos)) hApos
            exact rat_nonneg_of_pos_mul hfac hpt
  · rintro ⟨hA, hC, hdet⟩ z
    by_cases hA0 : A = 0
    · have hBsq_le : B * B ≤ 0 := by
        rw [hA0, Q.zero_mul] at hdet
        rw [Q.le_iff_sub_nonneg]
        exact hdet
      have hB0_sq : B * B = 0 := rat_eq_zero_of_antisymm (rat_square_nonnegative B) hBsq_le
      have hB0 : B = 0 := by
        rcases Q.mul_eq_zero.mp hB0_sq with h | h <;> exact h
      rw [hA0, hB0]
      have e : evalQ 0 0 C z = C * (Q.ofInt z.2 * Q.ofInt z.2) := by dsimp [evalQ]; rat_ring
      rw [e]
      exact Q.mul_nonneg hC (rat_square_nonnegative _)
    · have hApos : 0 < A := Q.pos_of_nonneg_of_ne_zero hA hA0
      apply rat_nonneg_of_pos_mul hApos
      have hsos : A * evalQ A B C z =
          (A * Q.ofInt z.1 + B * Q.ofInt z.2) * (A * Q.ofInt z.1 + B * Q.ofInt z.2) +
          (A * C - B * B) * (Q.ofInt z.2 * Q.ofInt z.2) := by
        dsimp [evalQ]; rat_ring
      rw [hsos]
      exact Q.add_nonneg (rat_square_nonnegative _) (Q.mul_nonneg hdet (rat_square_nonnegative _))

theorem sylvester_keeps_common_parallelogram :
    (k : Nat) → (q : GI → Rat) →
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) →
    (x : SIdx k → GI) →
    sSum k (fun i => q (sylvester k x i)) = pow2 k * sSum k (fun j => q (x j))
  | 0, q, _, x => by simp only [sSum, sylvester, pow2]; rat_ring
  | k + 1, q, hp, x => by
    simp only [sSum, sylvester, pow2]
    let u := sylvester k (fun j => x (false, j))
    let v := sylvester k (fun j => x (true, j))
    have hsum : sSum k (fun i => q (gadd (u i) (v i))) + sSum k (fun i => q (gsub (u i) (v i))) =
        2 * (sSum k (fun i => q (u i)) + sSum k (fun i => q (v i))) := by
      rw [← sSum_add]
      have hpt : (fun i => q (gadd (u i) (v i)) + q (gsub (u i) (v i))) =
          (fun i => 2 * (q (u i) + q (v i))) := funext (fun i => hp (u i) (v i))
      rw [hpt, sSum_smul k 2, sSum_add]
    calc sSum k (fun i => q (gadd (u i) (v i))) + sSum k (fun i => q (gsub (u i) (v i)))
      _ = 2 * (sSum k (fun i => q (u i)) + sSum k (fun i => q (v i))) := hsum
      _ = 2 * (pow2 k * sSum k (fun j => q (x (false, j))) +
               pow2 k * sSum k (fun j => q (x (true, j)))) := by
          rw [sylvester_keeps_common_parallelogram k q hp (fun j => x (false, j)),
              sylvester_keeps_common_parallelogram k q hp (fun j => x (true, j))]
      _ = (2 * pow2 k) * (sSum k (fun j => q (x (false, j))) +
                          sSum k (fun j => q (x (true, j)))) := by rat_ring

/-- Full Sylvester Hadamard classification (`k ≥ 1`, covering `N = 2, 4, 8, ...`):
separable weight-keeping holds iff `c = 2^k` and every sector map equals one nonzero rational PSD
binary quadratic form `A m^2 + 2 B m n + C n^2`. -/
theorem separable_sylvester_iff_psd {k : Nat} (hk : 1 ≤ k) (u : SIdx k → GI → Rat) (c : Rat) :
    SeparableKeep k u c ↔
    (c = pow2 k ∧ ∃ A B C : Rat, IsPSD A B C ∧ (A ≠ 0 ∨ C ≠ 0) ∧ ∀ j z, u j z = evalQ A B C z) := by
  constructor
  · intro h
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
    | succ m =>
      have hc := separable_multiplier_forced h
      obtain ⟨_, heq_all⟩ := separable_even_and_equal (by omega) h
      let q := u (zeroIdx (m + 1))
      have hpar : ∀ a b, q (gadd a b) + q (gsub a b) = 2 * (q a + q b) :=
        separable_parallelogram h
      obtain ⟨A, B, C, hq⟩ := (parallelogram_iff_quadratic q).mp ⟨h.anchored _, hpar⟩
      have hpsd : IsPSD A B C := (nonneg_quadratic_iff_psd A B C).mp (fun z => by
        rw [← hq z]; exact h.nonneg _ z)
      have hnz : A ≠ 0 ∨ C ≠ 0 := by
        by_cases hA : A = 0
        · by_cases hC : C = 0
          · exfalso
            have hdet := hpsd.2.2
            rw [hA, Q.zero_mul] at hdet
            have hB0_sq : B * B = 0 := rat_eq_zero_of_antisymm (rat_square_nonnegative B)
              ((Q.le_iff_sub_nonneg _ _).mpr hdet)
            have hB0 : B = 0 := by rcases Q.mul_eq_zero.mp hB0_sq with hb | hb <;> exact hb
            obtain ⟨j0, z0, hpos⟩ := h.nontrivial
            dsimp only [q] at hq
            rw [heq_all j0 z0, hq z0, hA, hB0, hC] at hpos
            have ez : evalQ 0 0 0 z0 = 0 := by dsimp [evalQ]; rat_ring
            rw [ez] at hpos
            exact Q.ne_of_gt hpos rfl
          · exact Or.inr hC
        · exact Or.inl hA
      exact ⟨hc, A, B, C, hpsd, hnz, fun j z => (heq_all j z).trans (hq z)⟩
  · rintro ⟨rfl, A, B, C, hpsd, hnz, hu⟩
    have hnn := (nonneg_quadratic_iff_psd A B C).mpr hpsd
    have hfn : u = (fun _ z => evalQ A B C z) := funext (fun j => funext (fun z => hu j z))
    rw [hfn]
    refine ⟨fun _ => evalQ_zero A B C, fun _ z => hnn z, ?_,
      sylvester_keeps_common_parallelogram k (evalQ A B C) (evalQ_parallelogram A B C)⟩
    rcases hnz with hA | hC
    · refine ⟨zeroIdx k, gone, ?_⟩
      have e : evalQ A B C gone = A := by
        dsimp [evalQ, gone]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rw [e]; exact Q.pos_of_nonneg_of_ne_zero hpsd.1 hA
    · refine ⟨zeroIdx k, gi, ?_⟩
      have e : evalQ A B C gi = C := by
        dsimp [evalQ, gi]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rw [e]; exact Q.pos_of_nonneg_of_ne_zero hpsd.2.1 hC

/-! ## 5. Quarter-turn invariance term, finite-test non-forcing, and cyclic `C_4` mixing -/

/-- Quarter-turn invariance `q(i z) = q(z)` holds on `evalQ A B C` iff `A = C` and `B = 0`. -/
theorem quarter_turn_iff_isotropic (A B C : Rat) :
    (∀ z : GI, evalQ A B C (gturn z) = evalQ A B C z) ↔ (A = C ∧ B = 0) := by
  constructor
  · intro h
    have h1 := h gone
    have e1 : evalQ A B C (gturn gone) = C := by
      dsimp [evalQ, gturn, gone]
      have o0 : Q.ofInt 0 = 0 := rfl
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [o0, o1]; rat_ring
    have e2 : evalQ A B C gone = A := by
      dsimp [evalQ, gone]
      have o0 : Q.ofInt 0 = 0 := rfl
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [o0, o1]; rat_ring
    rw [e1, e2] at h1
    have hAC : A = C := h1.symm
    have h2 := h (1, 1)
    have e3 : evalQ A B C (gturn (1, 1)) = A - 2 * B + C := by
      dsimp [evalQ, gturn]
      have om1 : Q.ofInt (-1) = -1 := rat_ofInt_neg 1
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [om1, o1]; rat_ring
    have e4 : evalQ A B C (1, 1) = A + 2 * B + C := by
      dsimp [evalQ]
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [o1]; rat_ring
    rw [e3, e4] at h2
    have h4B : (4 : Rat) * B = 4 * 0 := by
      rw [Q.mul_zero]
      apply Q.eq_of_sub_eq_zero
      have f4 : (4 : Rat) = 2 + 2 := rfl
      calc (4 : Rat) * B - 0
        _ = (A + 2 * B + C) - (A - 2 * B + C) := by rw [f4]; rat_ring
        _ = (A + 2 * B + C) - (A + 2 * B + C) := by rw [h2]
        _ = 0 := Q.sub_self _
    exact ⟨hAC, rat_cancel_pos_left (by decide : (0 : Rat) < 4) h4B⟩
  · rintro ⟨rfl, rfl⟩ z
    rcases z with ⟨m, n⟩
    dsimp [evalQ, gturn]
    rw [rat_ofInt_neg]
    rat_ring

/-- Rank-one `q(m, n) = m^2` and anisotropic `q(m, n) = 2 m^2 + 2 m n + n^2` both keep weight
under `H_{2^k}` for every `k ≥ 1`, while violating quarter-turn invariance. -/
theorem anisotropic_witnesses_keep_weight (k : Nat) (hk : 1 ≤ k) :
    SeparableKeep k (fun _ => evalQ 1 0 0) (pow2 k) ∧
    evalQ 1 0 0 (gturn gone) ≠ evalQ 1 0 0 gone ∧
    SeparableKeep k (fun _ => evalQ 2 1 1) (pow2 k) ∧
    evalQ 2 1 1 (gturn gone) ≠ evalQ 2 1 1 gone := by
  have p1 : IsPSD 1 0 0 := ⟨by decide, by decide, by decide⟩
  have p2 : IsPSD 2 1 1 := ⟨by decide, by decide, by decide⟩
  refine ⟨(separable_sylvester_iff_psd hk _ _).mpr ⟨rfl, 1, 0, 0, p1, Or.inl (by decide), fun _ _ => rfl⟩,
    by decide,
    (separable_sylvester_iff_psd hk _ _).mpr ⟨rfl, 2, 1, 1, p2, Or.inl (by decide), fun _ _ => rfl⟩,
    by decide⟩

/-- Norm-squared integer energy `m^2 + n^2` on `GI`. -/
def gEnergy (z : GI) : Nat := (z.1 * z.1 + z.2 * z.2).toNat

def pairMaxEnergy : List (GI × GI) → Nat
  | [] => 1
  | (a, b) :: rest =>
    let cur := 2 * (gEnergy a + gEnergy b) + 1
    let r := pairMaxEnergy rest
    if cur < r then r else cur

theorem gEnergy_pos_of_coord_ge {z : GI} {B : Nat} (h : B ≤ z.1.natAbs) : B * B ≤ gEnergy z := by
  dsimp [gEnergy]
  have h1 : (B : Int) ≤ z.1.natAbs := Int.ofNat_le.mpr h
  have hsq1 : (B : Int) * (B : Int) ≤ (z.1.natAbs : Int) * (z.1.natAbs : Int) :=
    Int.mul_le_mul h1 h1 (by omega) (by omega)
  have hnat : (z.1.natAbs : Int) * (z.1.natAbs : Int) = z.1 * z.1 := by
    rcases Int.natAbs_eq z.1 with hz | hz
    · rw [← hz]
    · calc (z.1.natAbs : Int) * (z.1.natAbs : Int)
        _ = (-(z.1.natAbs : Int)) * (-(z.1.natAbs : Int)) := by int_ring
        _ = z.1 * z.1 := by rw [← hz]
  rw [hnat] at hsq1
  have h2 := int_sq_nonneg z.2
  have hsum : 0 ≤ z.1 * z.1 + z.2 * z.2 := Int.add_nonneg (int_sq_nonneg z.1) h2
  have hle : (B * B : Int) ≤ z.1 * z.1 + z.2 * z.2 := by omega
  have hto : ((z.1 * z.1 + z.2 * z.2).toNat : Int) = z.1 * z.1 + z.2 * z.2 := Int.toNat_of_nonneg hsum
  omega

theorem pairMaxEnergy_ge (L : List (GI × GI)) (p : GI × GI) (hp : p ∈ L) :
    2 * (gEnergy p.1 + gEnergy p.2) ≤ pairMaxEnergy L := by
  induction L with
  | nil => cases hp
  | cons hd tl ih =>
    unfold pairMaxEnergy
    dsimp only
    rcases List.mem_cons.mp hp with rfl | htl
    · split <;> omega
    · have := ih htl
      split <;> omega

/-- No finite test list of `(a, b)` pairs forces `m^2 + n^2`: for any finite list `T`, an explicit
anchored nonnegative readout `q_T` satisfies `q_T(a + b) + q_T(a - b) = 2 (q_T(a) + q_T(b))` on all
`(a, b) ∈ T` and agrees with `m^2 + n^2` at `(1, 0)` and `(0, 1)`, yet disagrees outside `T`. -/
theorem no_finite_pair_list_forces_square (T : List (GI × GI)) :
    let M := pairMaxEnergy T
    let qSq : GI → Rat := evalQ 1 0 1
    let qPert : GI → Rat := fun z => if gEnergy z ≤ M then qSq z else 2 * qSq z
    qPert gzero = 0 ∧
    (∀ z, 0 ≤ qPert z) ∧
    qPert gone = qSq gone ∧
    qPert gi = qSq gi ∧
    (∀ p ∈ T, qPert (gadd p.1 p.2) + qPert (gsub p.1 p.2) = 2 * (qPert p.1 + qPert p.2)) ∧
    qPert ((M + 1 : Nat), 0) ≠ qSq ((M + 1 : Nat), 0) := by
  intro M qSq qPert
  have hM_ge1 : 1 ≤ M := by
    cases T with
    | nil => decide
    | cons hd tl =>
      dsimp [M]
      unfold pairMaxEnergy
      dsimp only
      split <;> omega
  have hSq_nn : ∀ z, 0 ≤ qSq z := (nonneg_quadratic_iff_psd 1 0 1).mpr ⟨by decide, by decide, by decide⟩
  have hEnergy_add_sub : ∀ a b : GI,
      gEnergy a ≤ 2 * (gEnergy a + gEnergy b) ∧
      gEnergy b ≤ 2 * (gEnergy a + gEnergy b) ∧
      gEnergy (gadd a b) ≤ 2 * (gEnergy a + gEnergy b) ∧
      gEnergy (gsub a b) ≤ 2 * (gEnergy a + gEnergy b) := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [gEnergy, gadd, gsub]
    have na : 0 ≤ a1 * a1 + a2 * a2 := Int.add_nonneg (int_sq_nonneg a1) (int_sq_nonneg a2)
    have nb : 0 ≤ b1 * b1 + b2 * b2 := Int.add_nonneg (int_sq_nonneg b1) (int_sq_nonneg b2)
    have np : 0 ≤ (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) :=
      Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
    have nm : 0 ≤ (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) :=
      Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
    have id1 : ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) +
        ((a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2)) =
        2 * ((a1 * a1 + a2 * a2) + (b1 * b1 + b2 * b2)) := by
      rw [Int.two_mul]; int_ring
    have ta := Int.toNat_of_nonneg na
    have tb := Int.toNat_of_nonneg nb
    have tp := Int.toNat_of_nonneg np
    have tm := Int.toNat_of_nonneg nm
    refine ⟨by omega, by omega, by omega, by omega⟩
  have h_in_T : ∀ p ∈ T, 2 * (gEnergy p.1 + gEnergy p.2) ≤ M :=
    fun p hp => pairMaxEnergy_ge T p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [qPert, qSq]
    have ez : gEnergy gzero = 0 := rfl
    rw [if_pos (by omega)]; exact evalQ_zero 1 0 1
  · intro z; dsimp [qPert]
    split
    · exact hSq_nn z
    · exact Q.mul_nonneg (by decide : (0 : Rat) ≤ 2) (hSq_nn z)
  · dsimp [qPert]
    have e1 : gEnergy gone = 1 := rfl
    rw [if_pos (by omega)]
  · dsimp [qPert]
    have e1 : gEnergy gi = 1 := rfl
    rw [if_pos (by omega)]
  · intro p hp
    have hbnd := h_in_T p hp
    obtain ⟨ha, hb, hp_ab, hm_ab⟩ := hEnergy_add_sub p.1 p.2
    dsimp [qPert]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    exact evalQ_parallelogram 1 0 1 p.1 p.2
  · let zBig : GI := (Int.ofNat (M + 1), 0)
    change qPert zBig ≠ qSq zBig
    have hgt : ¬ gEnergy zBig ≤ M := by
      have habs : M + 1 ≤ zBig.1.natAbs := by
        dsimp [zBig]
        omega
      have hge := gEnergy_pos_of_coord_ge (z := zBig) (B := M + 1) habs
      have h1 : M + 1 ≤ (M + 1) * (M + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    dsimp only [qPert]
    rw [if_neg hgt]
    intro heq
    have hpos : 0 < qSq zBig := by
      dsimp [qSq, evalQ, zBig]
      have o0 : Q.ofInt 0 = 0 := rfl
      have ec : (M : Int) + 1 = Int.ofNat (M + 1) := rfl
      rw [o0, ec]
      have es : 1 * Q.ofInt (Int.ofNat (M + 1)) * Q.ofInt (Int.ofNat (M + 1)) +
          2 * 0 * Q.ofInt (Int.ofNat (M + 1)) * 0 + 1 * 0 * 0 =
          Q.ofInt (Int.ofNat (M + 1) * Int.ofNat (M + 1)) := by
        rw [rat_ofInt_mul]; rat_ring
      rw [es]
      exact rat_ofInt_pos (by
        have hm : 0 < Int.ofNat (M + 1) := by omega
        exact Int.mul_pos hm hm)
    have h12 : (2 : Rat) = 1 := rat_cancel_pos_left hpos (by
      calc qSq zBig * 2 = 2 * qSq zBig := Q.mul_comm _ _
        _ = qSq zBig := heq
        _ = qSq zBig * 1 := (Q.mul_one _).symm)
    exact (by decide : (2 : Rat) ≠ 1) h12

private theorem add_congr {a b c d : Rat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

private theorem sub_congr {a b c d : Rat} (h1 : a = b) (h2 : c = d) : a - c = b - d := by
  rw [h1, h2]

private theorem four_sub_two (x : Rat) : 4 * x - 2 * x = 2 * x := by
  have f4 : (4 : Rat) = 2 + 2 := rfl
  rw [f4]; rat_ring

/-- Four-sector cyclic Fourier transform `C_4` on `GI^4`:
`F_k = ∑_{j=0}^3 i^{j k} x_j`. -/
def c4Mix (x0 x1 x2 x3 : GI) : GI × GI × GI × GI :=
  (gadd (gadd x0 x1) (gadd x2 x3),
   gadd (gadd x0 (gturn x1)) (gadd (gneg x2) (gneg (gturn x3))),
   gadd (gsub x0 x1) (gsub x2 x3),
   gadd (gsub x0 (gturn x1)) (gsub (gneg x2) (gneg (gturn x3))))

structure SeparableC4Keep (u0 u1 u2 u3 : GI → Rat) (c : Rat) : Prop where
  anchored : u0 gzero = 0 ∧ u1 gzero = 0 ∧ u2 gzero = 0 ∧ u3 gzero = 0
  nonneg : ∀ z, 0 ≤ u0 z ∧ 0 ≤ u1 z ∧ 0 ≤ u2 z ∧ 0 ≤ u3 z
  nontrivial : ∃ z0, 0 < u0 z0 + u1 z0 + u2 z0 + u3 z0
  keeps : ∀ x0 x1 x2 x3 : GI,
    let y := c4Mix x0 x1 x2 x3
    u0 y.1 + u1 y.2.1 + u2 y.2.2.1 + u3 y.2.2.2 = c * (u0 x0 + u1 x1 + u2 x2 + u3 x3)

/-- Under `C_4` cyclic mixing, arbitrary separable weight-keeping forces `c = 4`, equal sector maps,
and isotropic `A (m^2 + n^2)` WITHOUT an added quarter-turn invariance term. -/
theorem cyclic_c4_forces_isotropic (u0 u1 u2 u3 : GI → Rat) (c : Rat) :
    SeparableC4Keep u0 u1 u2 u3 c ↔
    (c = 4 ∧ ∃ A : Rat, 0 < A ∧
      ∀ z, u0 z = evalQ A 0 A z ∧ u1 z = evalQ A 0 A z ∧ u2 z = evalQ A 0 A z ∧ u3 z = evalQ A 0 A z) := by
  constructor
  · intro h
    obtain ⟨hz0, hz1, hz2, hz3⟩ := h.anchored
    let v0 := fun z => u0 z + u0 (gneg z)
    let v1 := fun z => u1 z + u1 (gneg z)
    let v2 := fun z => u2 z + u2 (gneg z)
    let v3 := fun z => u3 z + u3 (gneg z)
    let E := fun z => v0 z + v2 z
    let O := fun z => v1 z + v3 z
    have hsp0 : ∀ z, E z + O z = c * v0 z := by
      intro z
      have p1 := h.keeps z gzero gzero gzero
      have p2 := h.keeps (gneg z) gzero gzero gzero
      have m1 : c4Mix z gzero gzero gzero = (z, z, z, z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix (gneg z) gzero gzero gzero = (gneg z, gneg z, gneg z, gneg z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz1, hz2, hz3] at p1
      rw [m2, hz1, hz2, hz3] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 z + u2 z + u3 z) + (u0 (gneg z) + u1 (gneg z) + u2 (gneg z) + u3 (gneg z)) =
          E z + O z := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (u0 z + 0 + 0 + 0) + c * (u0 (gneg z) + 0 + 0 + 0) = c * v0 z := by
        dsimp [v0]; q_expand
      rwa [hl, hr] at hsum
    have hsp2 : ∀ z, E z + O z = c * v2 z := by
      intro z
      have p1 := h.keeps gzero gzero z gzero
      have p2 := h.keeps gzero gzero (gneg z) gzero
      have m1 : c4Mix gzero gzero z gzero = (z, gneg z, z, gneg z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix gzero gzero (gneg z) gzero = (gneg z, z, gneg z, z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz0, hz1, hz3] at p1
      rw [m2, hz0, hz1, hz3] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 (gneg z) + u2 z + u3 (gneg z)) + (u0 (gneg z) + u1 z + u2 (gneg z) + u3 z) =
          E z + O z := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (0 + 0 + u2 z + 0) + c * (0 + 0 + u2 (gneg z) + 0) = c * v2 z := by
        dsimp [v2]; q_expand
      rwa [hl, hr] at hsum
    have hsp1 : ∀ z, E z + O (gturn z) = c * v1 z := by
      intro z
      have p1 := h.keeps gzero z gzero gzero
      have p2 := h.keeps gzero (gneg z) gzero gzero
      have m1 : c4Mix gzero z gzero gzero = (z, gturn z, gneg z, gneg (gturn z)) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix gzero (gneg z) gzero gzero = (gneg z, gneg (gturn z), z, gturn z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz0, hz2, hz3] at p1
      rw [m2, hz0, hz2, hz3] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 (gturn z) + u2 (gneg z) + u3 (gneg (gturn z))) +
          (u0 (gneg z) + u1 (gneg (gturn z)) + u2 z + u3 (gturn z)) =
          E z + O (gturn z) := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (0 + u1 z + 0 + 0) + c * (0 + u1 (gneg z) + 0 + 0) = c * v1 z := by
        dsimp [v1]; q_expand
      rwa [hl, hr] at hsum
    have hsp3 : ∀ z, E z + O (gturn z) = c * v3 z := by
      intro z
      have p1 := h.keeps gzero gzero gzero z
      have p2 := h.keeps gzero gzero gzero (gneg z)
      have m1 : c4Mix gzero gzero gzero z = (z, gneg (gturn z), gneg z, gturn z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix gzero gzero gzero (gneg z) = (gneg z, gturn z, z, gneg (gturn z)) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz0, hz1, hz2] at p1
      rw [m2, hz0, hz1, hz2] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 (gneg (gturn z)) + u2 (gneg z) + u3 (gturn z)) +
          (u0 (gneg z) + u1 (gturn z) + u2 z + u3 (gneg (gturn z))) =
          E z + O (gturn z) := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (0 + 0 + 0 + u3 z) + c * (0 + 0 + 0 + u3 (gneg z)) = c * v3 z := by
        dsimp [v3]; q_expand
      rwa [hl, hr] at hsum
    have hO_neg : ∀ z, O (gneg z) = O z := by
      intro z; dsimp [O, v1, v3]; rw [gneg_gneg]; ac_rfl
    have hc4 : c = 4 := by
      obtain ⟨z0, hpos0⟩ := h.nontrivial
      let T := E z0 + E (gturn z0) + O z0 + O (gturn z0)
      have he1 : 2 * (E z0 + O z0) = c * E z0 := by
        have a := hsp0 z0; have b := hsp2 z0
        calc 2 * (E z0 + O z0)
          _ = (E z0 + O z0) + (E z0 + O z0) := Q.two_mul _
          _ = c * v0 z0 + c * v2 z0 := add_congr a b
          _ = c * E z0 := by dsimp [E]; rw [← Q.mul_add]
      have he2 : 2 * (E (gturn z0) + O (gturn z0)) = c * E (gturn z0) := by
        have a := hsp0 (gturn z0); have b := hsp2 (gturn z0)
        calc 2 * (E (gturn z0) + O (gturn z0))
          _ = (E (gturn z0) + O (gturn z0)) + (E (gturn z0) + O (gturn z0)) := Q.two_mul _
          _ = c * v0 (gturn z0) + c * v2 (gturn z0) := add_congr a b
          _ = c * E (gturn z0) := by dsimp [E]; rw [← Q.mul_add]
      have ho1 : 2 * (E z0 + O (gturn z0)) = c * O z0 := by
        have a := hsp1 z0; have b := hsp3 z0
        calc 2 * (E z0 + O (gturn z0))
          _ = (E z0 + O (gturn z0)) + (E z0 + O (gturn z0)) := Q.two_mul _
          _ = c * v1 z0 + c * v3 z0 := add_congr a b
          _ = c * O z0 := by dsimp [O]; rw [← Q.mul_add]
      have ho2 : 2 * (E (gturn z0) + O z0) = c * O (gturn z0) := by
        have a := hsp1 (gturn z0); have b := hsp3 (gturn z0)
        rw [gturn_gturn, hO_neg] at a b
        calc 2 * (E (gturn z0) + O z0)
          _ = (E (gturn z0) + O z0) + (E (gturn z0) + O z0) := Q.two_mul _
          _ = c * v1 (gturn z0) + c * v3 (gturn z0) := add_congr a b
          _ = c * O (gturn z0) := by dsimp [O]; rw [← Q.mul_add]
      have hT_eq : T * 4 = T * c := by
        have f4 : (4 : Rat) = 2 + 2 := rfl
        calc T * 4
          _ = 2 * (E z0 + O z0) + 2 * (E (gturn z0) + O (gturn z0)) +
              2 * (E z0 + O (gturn z0)) + 2 * (E (gturn z0) + O z0) := by
              dsimp [T]; rw [f4]; q_expand; ac_rfl
          _ = c * E z0 + c * E (gturn z0) + c * O z0 + c * O (gturn z0) := by
              rw [he1, he2, ho1, ho2]
          _ = T * c := by dsimp [T]; q_expand; ac_rfl
      have hT_pos : 0 < T := by
        have nn0 := h.nonneg (gneg z0)
        have nt := h.nonneg (gturn z0)
        have nnt := h.nonneg (gneg (gturn z0))
        let rem := ((u0 (gneg z0) + u1 (gneg z0)) + (u2 (gneg z0) + u3 (gneg z0))) +
            (((u0 (gturn z0) + u0 (gneg (gturn z0))) + (u2 (gturn z0) + u2 (gneg (gturn z0)))) +
             ((u1 (gturn z0) + u1 (gneg (gturn z0))) + (u3 (gturn z0) + u3 (gneg (gturn z0)))))
        have hrem_nn : 0 ≤ rem :=
          Q.add_nonneg
            (Q.add_nonneg (Q.add_nonneg nn0.1 nn0.2.1) (Q.add_nonneg nn0.2.2.1 nn0.2.2.2))
            (Q.add_nonneg
              (Q.add_nonneg (Q.add_nonneg nt.1 nnt.1) (Q.add_nonneg nt.2.2.1 nnt.2.2.1))
              (Q.add_nonneg (Q.add_nonneg nt.2.1 nnt.2.1) (Q.add_nonneg nt.2.2.2 nnt.2.2.2)))
        have hTeq : T = (u0 z0 + u1 z0 + u2 z0 + u3 z0) + rem := by
          dsimp [T, E, O, v0, v1, v2, v3, rem]; ac_rfl
        rw [hTeq]
        exact rat_pos_add_nonneg hpos0 hrem_nn
      exact (rat_cancel_pos_left hT_pos hT_eq).symm
    -- Now prove odd parts vanish: d0 = d1 = d2 = d3 = 0
    let d0 := fun z => u0 z - u0 (gneg z)
    let d1 := fun z => u1 z - u1 (gneg z)
    let d2 := fun z => u2 z - u2 (gneg z)
    let d3 := fun z => u3 z - u3 (gneg z)
    have hd_zero : ∀ z, d0 z = 0 ∧ d1 z = 0 ∧ d2 z = 0 ∧ d3 z = 0 := by
      have eq0 : ∀ z, d0 z + d1 z + d2 z + d3 z = 4 * d0 z := by
        intro z
        have p1 := h.keeps z gzero gzero gzero
        have p2 := h.keeps (gneg z) gzero gzero gzero
        have m1 : c4Mix z gzero gzero gzero = (z, z, z, z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix (gneg z) gzero gzero gzero = (gneg z, gneg z, gneg z, gneg z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz1, hz2, hz3, hc4] at p1
        rw [m2, hz1, hz2, hz3, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 z + u2 z + u3 z) - (u0 (gneg z) + u1 (gneg z) + u2 (gneg z) + u3 (gneg z)) =
            d0 z + d1 z + d2 z + d3 z := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (u0 z + 0 + 0 + 0) - 4 * (u0 (gneg z) + 0 + 0 + 0) = 4 * d0 z := by
          dsimp [d0]; q_expand
        rwa [hl, hr] at hdiff
      have eq2 : ∀ z, d0 z - d1 z + d2 z - d3 z = 4 * d2 z := by
        intro z
        have p1 := h.keeps gzero gzero z gzero
        have p2 := h.keeps gzero gzero (gneg z) gzero
        have m1 : c4Mix gzero gzero z gzero = (z, gneg z, z, gneg z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix gzero gzero (gneg z) gzero = (gneg z, z, gneg z, z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz0, hz1, hz3, hc4] at p1
        rw [m2, hz0, hz1, hz3, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 (gneg z) + u2 z + u3 (gneg z)) - (u0 (gneg z) + u1 z + u2 (gneg z) + u3 z) =
            d0 z - d1 z + d2 z - d3 z := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (0 + 0 + u2 z + 0) - 4 * (0 + 0 + u2 (gneg z) + 0) = 4 * d2 z := by
          dsimp [d2]; q_expand
        rwa [hl, hr] at hdiff
      have eq1 : ∀ z, d0 z + d1 (gturn z) - d2 z - d3 (gturn z) = 4 * d1 z := by
        intro z
        have p1 := h.keeps gzero z gzero gzero
        have p2 := h.keeps gzero (gneg z) gzero gzero
        have m1 : c4Mix gzero z gzero gzero = (z, gturn z, gneg z, gneg (gturn z)) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix gzero (gneg z) gzero gzero = (gneg z, gneg (gturn z), z, gturn z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz0, hz2, hz3, hc4] at p1
        rw [m2, hz0, hz2, hz3, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 (gturn z) + u2 (gneg z) + u3 (gneg (gturn z))) -
            (u0 (gneg z) + u1 (gneg (gturn z)) + u2 z + u3 (gturn z)) =
            d0 z + d1 (gturn z) - d2 z - d3 (gturn z) := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (0 + u1 z + 0 + 0) - 4 * (0 + u1 (gneg z) + 0 + 0) = 4 * d1 z := by
          dsimp [d1]; q_expand
        rwa [hl, hr] at hdiff
      have eq3 : ∀ z, d0 z - d1 (gturn z) - d2 z + d3 (gturn z) = 4 * d3 z := by
        intro z
        have p1 := h.keeps gzero gzero gzero z
        have p2 := h.keeps gzero gzero gzero (gneg z)
        have m1 : c4Mix gzero gzero gzero z = (z, gneg (gturn z), gneg z, gturn z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix gzero gzero gzero (gneg z) = (gneg z, gturn z, z, gneg (gturn z)) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz0, hz1, hz2, hc4] at p1
        rw [m2, hz0, hz1, hz2, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 (gneg (gturn z)) + u2 (gneg z) + u3 (gturn z)) -
            (u0 (gneg z) + u1 (gturn z) + u2 z + u3 (gneg (gturn z))) =
            d0 z - d1 (gturn z) - d2 z + d3 (gturn z) := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (0 + 0 + 0 + u3 z) - 4 * (0 + 0 + 0 + u3 (gneg z)) = 4 * d3 z := by
          dsimp [d3]; q_expand
        rwa [hl, hr] at hdiff
      have hd02 : ∀ z, d0 z = 0 ∧ d2 z = 0 ∧ d3 z = -d1 z := by
        intro z
        have s02 : 2 * (d0 z + d2 z) = 0 := by
          have hadd := add_congr (eq0 z) (eq2 z)
          have hl : (d0 z + d1 z + d2 z + d3 z) + (d0 z - d1 z + d2 z - d3 z) = 2 * (d0 z + d2 z) := by
            generalize d0 z = a; generalize d1 z = b; generalize d2 z = cc; generalize d3 z = dd
            rat_ring
          have hr : 4 * d0 z + 4 * d2 z = 4 * (d0 z + d2 z) := (Q.mul_add 4 (d0 z) (d2 z)).symm
          rw [hl, hr] at hadd
          apply Q.eq_of_sub_eq_zero
          calc 2 * (d0 z + d2 z) - 0
            _ = 4 * (d0 z + d2 z) - 2 * (d0 z + d2 z) := by rw [four_sub_two, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
            _ = 2 * (d0 z + d2 z) - 2 * (d0 z + d2 z) := by rw [← hadd]
            _ = 0 := Q.sub_self _
        have sum02 : d0 z + d2 z = 0 :=
          rat_cancel_pos_left (by decide : (0 : Rat) < 2) (by rw [s02, Q.mul_zero])
        have hd2_neg : d2 z = -d0 z := by
          apply Q.eq_of_sub_eq_zero
          calc d2 z - -d0 z = d0 z + d2 z := by rat_ring
            _ = 0 := sum02
        have s13 : d1 z + d3 z = 4 * d0 z := by
          have e0 := eq0 z
          have hl : d0 z + d1 z + d2 z + d3 z = (d0 z + d2 z) + (d1 z + d3 z) := by ac_rfl
          rw [hl, sum02, Q.zero_add] at e0
          exact e0
        have s13_alt : 2 * (d0 z - d2 z) = 4 * (d1 z + d3 z) := by
          have hadd := add_congr (eq1 z) (eq3 z)
          have hl : (d0 z + d1 (gturn z) - d2 z - d3 (gturn z)) +
              (d0 z - d1 (gturn z) - d2 z + d3 (gturn z)) = 2 * (d0 z - d2 z) := by
            generalize d0 z = a; generalize d2 z = cc
            generalize d1 (gturn z) = bt; generalize d3 (gturn z) = dt
            rat_ring
          have hr : 4 * d1 z + 4 * d3 z = 4 * (d1 z + d3 z) := (Q.mul_add 4 (d1 z) (d3 z)).symm
          rwa [hl, hr] at hadd
        have h12 : 12 * d0 z = 0 := by
          rw [hd2_neg, s13] at s13_alt
          apply Q.eq_of_sub_eq_zero
          have f12 : (12 : Rat) = 4 * 4 - 2 * 2 := by decide
          calc 12 * d0 z - 0
            _ = 4 * (4 * d0 z) - 2 * (d0 z - -d0 z) := by
                rw [f12]; generalize d0 z = a; rat_ring
            _ = 4 * (4 * d0 z) - 4 * (4 * d0 z) := by rw [s13_alt]
            _ = 0 := Q.sub_self _
        have hd0_z : d0 z = 0 :=
          rat_cancel_pos_left (by decide : (0 : Rat) < 12) (by rw [h12, Q.mul_zero])
        have hd2_z : d2 z = 0 := by rw [hd2_neg, hd0_z]; rat_ring
        have hd3_neg : d3 z = -d1 z := by
          rw [hd0_z] at s13
          apply Q.eq_of_sub_eq_zero
          calc d3 z - -d1 z = (d1 z + d3 z) - 4 * 0 := by rat_ring
            _ = 0 := by rw [s13]; rat_ring
        exact ⟨hd0_z, hd2_z, hd3_neg⟩
      have hd1_step : ∀ z, d1 (gturn z) = 2 * d1 z := by
        intro z
        have h1 := eq1 z
        obtain ⟨hd0_z, hd2_z, _⟩ := hd02 z
        obtain ⟨_, _, hd3_tz⟩ := hd02 (gturn z)
        rw [hd0_z, hd2_z, hd3_tz] at h1
        apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
        have f4 : (4 : Rat) = 2 * 2 := rfl
        calc 2 * d1 (gturn z)
          _ = 0 + d1 (gturn z) - 0 - -d1 (gturn z) := by rat_ring
          _ = 4 * d1 z := h1
          _ = 2 * (2 * d1 z) := by rw [f4]; rat_ring
      intro z
      obtain ⟨hd0_z, hd2_z, hd3_neg⟩ := hd02 z
      have hd1_two := hd1_step (gturn z)
      rw [gturn_gturn, hd1_step z] at hd1_two
      have hd1_odd : d1 (gneg z) = -d1 z := by
        dsimp [d1]; rw [gneg_gneg]; rat_ring
      rw [hd1_odd] at hd1_two
      have h5 : 5 * d1 z = 0 := by
        apply Q.eq_of_sub_eq_zero
        have f5 : (5 : Rat) = 2 * 2 + 1 := rfl
        calc 5 * d1 z - 0
          _ = 2 * (2 * d1 z) - (-d1 z) := by rw [f5]; rat_ring
          _ = -d1 z - (-d1 z) := by rw [← hd1_two]
          _ = 0 := Q.sub_self _
      have hd1_z : d1 z = 0 :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 5) (by rw [h5, Q.mul_zero])
      have hd3_z : d3 z = 0 := by rw [hd3_neg, hd1_z]; rat_ring
      exact ⟨hd0_z, hd1_z, hd2_z, hd3_z⟩
    have heven : ∀ z, u0 (gneg z) = u0 z ∧ u1 (gneg z) = u1 z ∧ u2 (gneg z) = u2 z ∧ u3 (gneg z) = u3 z := by
      intro z
      obtain ⟨e0, e1, e2, e3⟩ := hd_zero z
      exact ⟨(Q.eq_of_sub_eq_zero e0).symm, (Q.eq_of_sub_eq_zero e1).symm,
             (Q.eq_of_sub_eq_zero e2).symm, (Q.eq_of_sub_eq_zero e3).symm⟩
    have hv_eq : ∀ z, v0 z = 2 * u0 z ∧ v1 z = 2 * u1 z ∧ v2 z = 2 * u2 z ∧ v3 z = 2 * u3 z := by
      intro z
      obtain ⟨e0, e1, e2, e3⟩ := heven z
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [v0]; rw [e0]; rat_ring
      · dsimp [v1]; rw [e1]; rat_ring
      · dsimp [v2]; rw [e2]; rat_ring
      · dsimp [v3]; rw [e3]; rat_ring
    have hu_all : ∀ z, u1 z = u0 z ∧ u2 z = u0 z ∧ u3 z = u0 z ∧ u0 (gturn z) = u0 z := by
      have hOE : ∀ z, O z = E z := by
        intro z
        have a := hsp0 z; have b := hsp2 z
        rw [hc4] at a b
        apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
        calc 2 * O z
          _ = ((E z + O z) + (E z + O z)) - 2 * E z := by
              generalize E z = ez; generalize O z = oz; rat_ring
          _ = (4 * v0 z + 4 * v2 z) - 2 * E z := sub_congr (add_congr a b) rfl
          _ = 4 * E z - 2 * E z := by dsimp [E]; rw [← Q.mul_add]
          _ = 2 * E z := four_sub_two (E z)
      have hEt : ∀ z, E (gturn z) = E z := by
        intro z
        have a := hsp1 z; have b := hsp3 z
        rw [hc4, hOE (gturn z)] at a b
        apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
        calc 2 * E (gturn z)
          _ = ((E z + E (gturn z)) + (E z + E (gturn z))) - 2 * E z := by
              generalize E z = ez; generalize E (gturn z) = et; rat_ring
          _ = (4 * v1 z + 4 * v3 z) - 2 * E z := sub_congr (add_congr a b) rfl
          _ = 4 * O z - 2 * E z := by dsimp [O]; rw [← Q.mul_add]
          _ = 4 * E z - 2 * E z := by rw [hOE z]
          _ = 2 * E z := four_sub_two (E z)
      intro z
      have a0 := hsp0 z; have a2 := hsp2 z; have a1 := hsp1 z; have a3 := hsp3 z
      rw [hc4, hOE z] at a0 a2
      rw [hc4, hOE (gturn z), hEt z] at a1 a3
      have hv20 : v2 z = v0 z :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 4) (a2.symm.trans a0)
      have hv10 : v1 z = v0 z :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 4) (a1.symm.trans a0)
      have hv30 : v3 z = v0 z :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 4) (a3.symm.trans a0)
      have hvt : v0 (gturn z) = v0 z := by
        have at0 := hsp0 (gturn z)
        rw [hc4, hOE (gturn z), hEt z] at at0
        exact rat_cancel_pos_left (by decide : (0 : Rat) < 4) (at0.symm.trans a0)
      obtain ⟨w0, w1, w2, w3⟩ := hv_eq z
      have wt0 := (hv_eq (gturn z)).1
      rw [w1, w0] at hv10
      rw [w2, w0] at hv20
      rw [w3, w0] at hv30
      rw [wt0, w0] at hvt
      exact ⟨rat_cancel_pos_left (by decide : (0 : Rat) < 2) hv10,
             rat_cancel_pos_left (by decide : (0 : Rat) < 2) hv20,
             rat_cancel_pos_left (by decide : (0 : Rat) < 2) hv30,
             rat_cancel_pos_left (by decide : (0 : Rat) < 2) hvt⟩
    have hpar : ∀ a b, u0 (gadd a b) + u0 (gsub a b) = 2 * (u0 a + u0 b) := by
      intro a b
      have hk_ab := h.keeps a gzero b gzero
      dsimp only at hk_ab
      have mab : c4Mix a gzero b gzero = (gadd a b, gsub a b, gadd a b, gsub a b) := by
        cases a; cases b; simp only [c4Mix, gadd, gsub, gturn, gneg, gzero, Prod.mk.injEq]
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      rw [mab] at hk_ab
      dsimp only at hk_ab
      rw [hc4, hz1, hz3,
          (hu_all (gsub a b)).1, (hu_all (gadd a b)).2.1, (hu_all (gsub a b)).2.2.1,
          (hu_all b).2.1] at hk_ab
      apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
      have f4 : (4 : Rat) = 2 * 2 := rfl
      calc 2 * (u0 (gadd a b) + u0 (gsub a b))
        _ = u0 (gadd a b) + u0 (gsub a b) + u0 (gadd a b) + u0 (gsub a b) := by rat_ring
        _ = 4 * (u0 a + 0 + u0 b + 0) := hk_ab
        _ = 2 * (2 * (u0 a + u0 b)) := by rw [f4]; rat_ring
    obtain ⟨A, B, C, hq⟩ := (parallelogram_iff_quadratic u0).mp ⟨hz0, hpar⟩
    have hpsd : IsPSD A B C :=
      (nonneg_quadratic_iff_psd A B C).mp (fun z => by rw [← hq z]; exact (h.nonneg z).1)
    have hqt : ∀ z, evalQ A B C (gturn z) = evalQ A B C z := by
      intro z; rw [← hq (gturn z), ← hq z]; exact (hu_all z).2.2.2
    obtain ⟨hAC, hB0⟩ := (quarter_turn_iff_isotropic A B C).mp hqt
    subst hAC; subst hB0
    have hA_pos : 0 < A := by
      if hA0 : A = 0 then
        exfalso
        obtain ⟨z0, hpos0⟩ := h.nontrivial
        rw [(hu_all z0).1, (hu_all z0).2.1, (hu_all z0).2.2.1, hq z0, hA0] at hpos0
        have ez : evalQ 0 0 0 z0 = 0 := by dsimp [evalQ]; rat_ring
        rw [ez] at hpos0
        have z4 : (0 : Rat) + 0 + 0 + 0 = 0 := rfl
        rw [z4] at hpos0
        exact Q.ne_of_gt hpos0 rfl
      else
        exact Q.pos_of_nonneg_of_ne_zero hpsd.1 hA0
    refine ⟨hc4, A, hA_pos, fun z => ?_⟩
    exact ⟨hq z, (hu_all z).1.trans (hq z), (hu_all z).2.1.trans (hq z), (hu_all z).2.2.1.trans (hq z)⟩
  · rintro ⟨rfl, A, hA_pos, hu⟩
    have hA_nn : 0 ≤ A := by
      induction A using Quotient.ind with
      | _ ra =>
        change 0 * ra.den < ra.num * 1 at hA_pos
        change 0 * ra.den ≤ ra.num * 1
        omega
    have hpsd : IsPSD A 0 A := ⟨hA_nn, hA_nn, by
      have e : A * A - 0 * 0 = A * A := by rat_ring
      rw [e]; exact rat_square_nonnegative A⟩
    have hnn := (nonneg_quadratic_iff_psd A 0 A).mpr hpsd
    have hfn0 : u0 = evalQ A 0 A := funext (fun z => (hu z).1)
    have hfn1 : u1 = evalQ A 0 A := funext (fun z => (hu z).2.1)
    have hfn2 : u2 = evalQ A 0 A := funext (fun z => (hu z).2.2.1)
    have hfn3 : u3 = evalQ A 0 A := funext (fun z => (hu z).2.2.2)
    rw [hfn0, hfn1, hfn2, hfn3]
    refine ⟨⟨evalQ_zero A 0 A, evalQ_zero A 0 A, evalQ_zero A 0 A, evalQ_zero A 0 A⟩,
      fun z => ⟨hnn z, hnn z, hnn z, hnn z⟩, ⟨gone, ?_⟩, ?_⟩
    · have e : evalQ A 0 A gone = A := by
        dsimp [evalQ, gone]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rw [e]
      have f4 : A + A + A + A = 4 * A := by
        have c4 : (4 : Rat) = 2 + 2 := rfl
        rw [c4]; rat_ring
      rw [f4]
      exact Q.mul_pos (by decide : (0 : Rat) < 4) hA_pos
    · intro x0 x1 x2 x3
      let normZ : GI → Int := fun z => z.1 * z.1 + z.2 * z.2
      have hev : ∀ z : GI, evalQ A 0 A z = A * Q.ofInt (normZ z) := by
        intro ⟨m, n⟩
        dsimp [evalQ, normZ]
        rw [rat_ofInt_add, rat_ofInt_mul, rat_ofInt_mul]
        q_expand; ac_rfl
      have hparZ : ∀ u v : GI, normZ (gadd u v) + normZ (gsub u v) = 2 * (normZ u + normZ v) := by
        intro ⟨u1, u2⟩ ⟨v1, v2⟩
        dsimp [normZ, gadd, gsub]
        rw [Int.two_mul]; int_ring
      have hturnZ : ∀ w : GI, normZ (gturn w) = normZ w := by
        intro ⟨w1, w2⟩
        dsimp [normZ, gturn]; int_ring
      dsimp only
      let y := c4Mix x0 x1 x2 x3
      have hy0 : y.1 = gadd (gadd x0 x2) (gadd x1 x3) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, Prod.mk.injEq]; constructor <;> omega
      have hy2 : y.2.2.1 = gsub (gadd x0 x2) (gadd x1 x3) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, gsub, Prod.mk.injEq]; constructor <;> omega
      have hy1 : y.2.1 = gadd (gsub x0 x2) (gturn (gsub x1 x3)) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, gsub, gturn, gneg, Prod.mk.injEq]; constructor <;> omega
      have hy3 : y.2.2.2 = gsub (gsub x0 x2) (gturn (gsub x1 x3)) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, gsub, gturn, gneg, Prod.mk.injEq]; constructor <;> omega
      rw [hev, hev, hev, hev, hev, hev, hev, hev]
      have hz_id : normZ y.1 + normZ y.2.1 + normZ y.2.2.1 + normZ y.2.2.2 =
          4 * (normZ x0 + normZ x1 + normZ x2 + normZ x3) := by
        rw [hy0, hy2, hy1, hy3]
        have s1 := hparZ (gadd x0 x2) (gadd x1 x3)
        have s2 := hparZ (gsub x0 x2) (gturn (gsub x1 x3))
        rw [hturnZ] at s2
        have s3 := hparZ x0 x2
        have s4 := hparZ x1 x3
        omega
      have hl : A * Q.ofInt (normZ y.1) + A * Q.ofInt (normZ y.2.1) +
          A * Q.ofInt (normZ y.2.2.1) + A * Q.ofInt (normZ y.2.2.2) =
          A * Q.ofInt (normZ y.1 + normZ y.2.1 + normZ y.2.2.1 + normZ y.2.2.2) := by
        generalize normZ y.1 = ny0
        generalize normZ y.2.1 = ny1
        generalize normZ y.2.2.1 = ny2
        generalize normZ y.2.2.2 = ny3
        rw [rat_ofInt_add, rat_ofInt_add, rat_ofInt_add]
        q_expand
      have hr : 4 * (A * Q.ofInt (normZ x0) + A * Q.ofInt (normZ x1) +
          A * Q.ofInt (normZ x2) + A * Q.ofInt (normZ x3)) =
          A * Q.ofInt (4 * (normZ x0 + normZ x1 + normZ x2 + normZ x3)) := by
        generalize normZ x0 = nx0
        generalize normZ x1 = nx1
        generalize normZ x2 = nx2
        generalize normZ x3 = nx3
        rw [rat_ofInt_mul, rat_ofInt_add, rat_ofInt_add, rat_ofInt_add]
        have o4 : Q.ofInt 4 = 4 := rfl
        rw [o4]; q_expand; ac_rfl
      rw [hl, hr, hz_id]

/-! ## 6. Non-separable readouts under `H_2` and exact separability criteria -/

def h2Mix (p : GI × GI) : GI × GI := (gadd p.1 p.2, gsub p.1 p.2)

def pairEnergy (p : GI × GI) : Nat := gEnergy p.1 + gEnergy p.2

theorem pairEnergy_pos {p : GI × GI} (hp : p ≠ (gzero, gzero)) : 0 < pairEnergy p := by
  rcases p with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [pairEnergy, gEnergy]
  have s1 := int_sq_nonneg a1
  have s2 := int_sq_nonneg a2
  have t1 := int_sq_nonneg b1
  have t2 := int_sq_nonneg b2
  have na : 0 ≤ a1 * a1 + a2 * a2 := Int.add_nonneg s1 s2
  have nb : 0 ≤ b1 * b1 + b2 * b2 := Int.add_nonneg t1 t2
  by_cases ha1 : a1 = 0
  · by_cases ha2 : a2 = 0
    · by_cases hb1 : b1 = 0
      · by_cases hb2 : b2 = 0
        · exfalso; apply hp
          subst ha1; subst ha2; subst hb1; subst hb2; rfl
        · have := int_sq_pos hb2; have := Int.toNat_of_nonneg nb; omega
      · have := int_sq_pos hb1; have := Int.toNat_of_nonneg nb; omega
    · have := int_sq_pos ha2; have := Int.toNat_of_nonneg na; omega
  · have := int_sq_pos ha1; have := Int.toNat_of_nonneg na; omega

theorem pairEnergy_h2 (p : GI × GI) : pairEnergy (h2Mix p) = 2 * pairEnergy p := by
  rcases p with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [pairEnergy, h2Mix, gEnergy, gadd, gsub]
  have na : 0 ≤ a1 * a1 + a2 * a2 := Int.add_nonneg (int_sq_nonneg a1) (int_sq_nonneg a2)
  have nb : 0 ≤ b1 * b1 + b2 * b2 := Int.add_nonneg (int_sq_nonneg b1) (int_sq_nonneg b2)
  have np : 0 ≤ (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) :=
    Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have nm : 0 ≤ (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) :=
    Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have id1 : ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) +
      ((a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2)) =
      2 * ((a1 * a1 + a2 * a2) + (b1 * b1 + b2 * b2)) := by
    rw [Int.two_mul]; int_ring
  have ta := Int.toNat_of_nonneg na
  have tb := Int.toNat_of_nonneg nb
  have tp := Int.toNat_of_nonneg np
  have tm := Int.toNat_of_nonneg nm
  omega

def inH2Image (y : GI × GI) : Bool :=
  ((y.1.1 + y.2.1) % 2 == 0) && ((y.1.2 + y.2.2) % 2 == 0)

def h2Parent (y : GI × GI) : GI × GI :=
  let a : GI := ((y.1.1 + y.2.1) / 2, (y.1.2 + y.2.2) / 2)
  (a, gsub y.1 a)

theorem h2Mix_parent {y : GI × GI} (hy : inH2Image y = true) : h2Mix (h2Parent y) = y := by
  rcases y with ⟨⟨p1, p2⟩, ⟨r1, r2⟩⟩
  simp only [inH2Image, Bool.and_eq_true, beq_iff_eq] at hy
  dsimp [h2Parent, h2Mix, gadd, gsub]
  simp only [Prod.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem inH2Image_h2Mix (x : GI × GI) : inH2Image (h2Mix x) = true := by
  rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  simp only [inH2Image, h2Mix, gadd, gsub, Bool.and_eq_true, beq_iff_eq]
  exact ⟨by omega, by omega⟩

theorem h2Parent_h2Mix (x : GI × GI) : h2Parent (h2Mix x) = x := by
  rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [h2Parent, h2Mix, gadd, gsub]
  simp only [Prod.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem h2Mix_ne_zero {x : GI × GI} (hx : x ≠ (gzero, gzero)) : h2Mix x ≠ (gzero, gzero) := by
  intro hz
  have := congrArg h2Parent hz
  rw [h2Parent_h2Mix] at this
  exact hx this

theorem pairEnergy_parent_lt {y : GI × GI} (hy0 : y ≠ (gzero, gzero)) (him : inH2Image y = true) :
    pairEnergy (h2Parent y) < pairEnergy y := by
  have heq := congrArg pairEnergy (h2Mix_parent him)
  rw [pairEnergy_h2] at heq
  have hpos := pairEnergy_pos hy0
  omega

def orbitDecompAux : Nat → GI × GI → Nat × (GI × GI)
  | 0, y => (0, y)
  | fuel + 1, y =>
    if y = (gzero, gzero) then (0, (gzero, gzero))
    else if inH2Image y then
      let r := orbitDecompAux fuel (h2Parent y)
      (r.1 + 1, r.2)
    else (0, y)

private theorem orbitDecompAux_zero_arg (fuel : Nat) :
    orbitDecompAux fuel (gzero, gzero) = (0, (gzero, gzero)) := by
  cases fuel with
  | zero => rfl
  | succ f => unfold orbitDecompAux; rw [if_pos rfl]

private theorem orbitDecompAux_eq_of_ge (f1 : Nat) : ∀ (f2 : Nat) (y : GI × GI),
    pairEnergy y ≤ f1 → pairEnergy y ≤ f2 →
    orbitDecompAux f1 y = orbitDecompAux f2 y := by
  induction f1 with
  | zero =>
    intro f2 y hf1 _
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0
      rw [orbitDecompAux_zero_arg 0, orbitDecompAux_zero_arg f2]
    · exfalso
      have hpos := pairEnergy_pos hy0
      omega
  | succ f1 ih =>
    intro f2 y hf1 hf2
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0
      rw [orbitDecompAux_zero_arg (f1 + 1), orbitDecompAux_zero_arg f2]
    · have hpos := pairEnergy_pos hy0
      cases f2 with
      | zero => exfalso; omega
      | succ f2 =>
        unfold orbitDecompAux
        rw [if_neg hy0, if_neg hy0]
        cases him : inH2Image y with
        | false => rfl
        | true =>
          dsimp only
          have hlt := pairEnergy_parent_lt hy0 him
          rw [ih f2 (h2Parent y) (by omega) (by omega)]

def orbitDecomp (y : GI × GI) : Nat × (GI × GI) :=
  orbitDecompAux (pairEnergy y) y

theorem orbitDecomp_unfold_image {y : GI × GI} (hy0 : y ≠ (gzero, gzero)) (him : inH2Image y = true) :
    orbitDecomp y = ((orbitDecomp (h2Parent y)).1 + 1, (orbitDecomp (h2Parent y)).2) := by
  conv => lhs; unfold orbitDecomp
  have hpos := pairEnergy_pos hy0
  have hlt := pairEnergy_parent_lt hy0 him
  obtain ⟨f, hf⟩ : ∃ f, pairEnergy y = f + 1 := ⟨pairEnergy y - 1, by omega⟩
  rw [hf]
  unfold orbitDecompAux
  rw [if_neg hy0, him]
  dsimp only
  rw [orbitDecompAux_eq_of_ge f (pairEnergy (h2Parent y)) (h2Parent y) (by omega) (Nat.le_refl _)]
  rfl

theorem orbitDecomp_zero : orbitDecomp (gzero, gzero) = (0, (gzero, gzero)) :=
  orbitDecompAux_zero_arg _

theorem orbitDecomp_seed {s : GI × GI} (hs0 : s ≠ (gzero, gzero)) (hseed : inH2Image s = false) :
    orbitDecomp s = (0, s) := by
  unfold orbitDecomp
  cases hE : pairEnergy s with
  | zero => rfl
  | succ f =>
    unfold orbitDecompAux
    rw [if_neg hs0, hseed]
    rfl

theorem orbitDecomp_step {x : GI × GI} (hx : x ≠ (gzero, gzero)) :
    orbitDecomp (h2Mix x) = ((orbitDecomp x).1 + 1, (orbitDecomp x).2) := by
  rw [orbitDecomp_unfold_image (h2Mix_ne_zero hx) (inH2Image_h2Mix x), h2Parent_h2Mix x]

def h2Iter : Nat → GI × GI → GI × GI
  | 0, s => s
  | k + 1, s => h2Mix (h2Iter k s)

private theorem orbitDecomp_spec_aux (fuel : Nat) : ∀ (y : GI × GI),
    pairEnergy y ≤ fuel → y ≠ (gzero, gzero) →
    inH2Image (orbitDecomp y).2 = false ∧
    (orbitDecomp y).2 ≠ (gzero, gzero) ∧
    h2Iter (orbitDecomp y).1 (orbitDecomp y).2 = y := by
  induction fuel with
  | zero =>
    intro y hf hy0
    exfalso; have := pairEnergy_pos hy0; omega
  | succ fuel ih =>
    intro y hf hy0
    cases him : inH2Image y with
    | false =>
      rw [orbitDecomp_seed hy0 him]
      exact ⟨him, hy0, rfl⟩
    | true =>
      have hlt := pairEnergy_parent_lt hy0 him
      have hpar_ne : h2Parent y ≠ (gzero, gzero) := by
        intro hz
        have := h2Mix_parent him
        rw [hz] at this
        exact hy0 this.symm
      have ih_res := ih (h2Parent y) (by omega) hpar_ne
      rw [orbitDecomp_unfold_image hy0 him]
      refine ⟨ih_res.1, ih_res.2.1, ?_⟩
      dsimp [h2Iter]
      rw [ih_res.2.2]
      exact h2Mix_parent him

/-- Every nonzero point in `GI × GI` equals `H_2^k s` for a unique depth `k` and a seed `s`
outside `Im(H_2)`. -/
theorem orbitDecomp_spec (y : GI × GI) (hy0 : y ≠ (gzero, gzero)) :
    inH2Image (orbitDecomp y).2 = false ∧
    (orbitDecomp y).2 ≠ (gzero, gzero) ∧
    h2Iter (orbitDecomp y).1 (orbitDecomp y).2 = y :=
  orbitDecomp_spec_aux (pairEnergy y) y (Nat.le_refl _) hy0

def powRat (c : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => c * powRat c k

theorem powRat_nonneg {c : Rat} (hc : 0 ≤ c) (k : Nat) : 0 ≤ powRat c k := by
  induction k with
  | zero => exact rat_ofInt_nonneg (by decide : (0 : Int) ≤ 1)
  | succ k ih => exact Q.mul_nonneg hc ih

def seedReadout (c : Rat) (f : GI × GI → Rat) (x : GI × GI) : Rat :=
  if x = (gzero, gzero) then 0
  else powRat c (orbitDecomp x).1 * f (orbitDecomp x).2

theorem seedReadout_keeps_weight (c : Rat) (hc : 0 ≤ c) (f : GI × GI → Rat)
    (hf : ∀ s, 0 ≤ f s) :
    seedReadout c f (gzero, gzero) = 0 ∧
    (∀ x, 0 ≤ seedReadout c f x) ∧
    (∀ x, seedReadout c f (h2Mix x) = c * seedReadout c f x) := by
  refine ⟨by unfold seedReadout; rw [if_pos rfl], ?_, ?_⟩
  · intro x
    dsimp [seedReadout]
    by_cases hx : x = (gzero, gzero)
    · rw [if_pos hx]; exact rat_ofInt_nonneg (Int.le_refl 0)
    · rw [if_neg hx]; exact Q.mul_nonneg (powRat_nonneg hc _) (hf _)
  · intro x
    by_cases hx : x = (gzero, gzero)
    · subst hx
      have hz : h2Mix (gzero, gzero) = (gzero, gzero) := rfl
      rw [hz]
      unfold seedReadout
      rw [if_pos rfl]
      rat_ring
    · have hmx := h2Mix_ne_zero hx
      unfold seedReadout
      rw [if_neg hmx, if_neg hx, orbitDecomp_step hx]
      dsimp [powRat]
      rat_ring

/-- Every rational multiplier `0 ≤ c` (including `c = 0, 1, 2, 3`) is realized by a nontrivial
anchored nonnegative readout keeping weight under `H_2`. -/
theorem every_nonneg_multiplier_realized (c : Rat) (hc : 0 ≤ c) :
    let f : GI × GI → Rat := fun s => if s = (gone, gzero) then 1 else 0
    let R := seedReadout c f
    R (gzero, gzero) = 0 ∧
    (∀ x, 0 ≤ R x) ∧
    0 < R (gone, gzero) ∧
    R (gneg gone, gzero) = 0 ∧
    (∀ x, R (h2Mix x) = c * R x) := by
  intro f R
  have hf_nn : ∀ s, 0 ≤ f s := by
    intro s; dsimp [f]
    by_cases hs : s = (gone, gzero)
    · rw [if_pos hs]; decide
    · rw [if_neg hs]; decide
  obtain ⟨h0, hnn, hk⟩ := seedReadout_keeps_weight c hc f hf_nn
  have hs1 : (gone, gzero) ≠ (gzero, gzero) := by decide
  have him1 : inH2Image (gone, gzero) = false := by decide
  have hs2 : (gneg gone, gzero) ≠ (gzero, gzero) := by decide
  have him2 : inH2Image (gneg gone, gzero) = false := by decide
  have hne12 : (gneg gone, gzero) ≠ (gone, gzero) := by decide
  refine ⟨h0, hnn, ?_, ?_, hk⟩
  · dsimp [R, seedReadout]
    rw [if_neg hs1, orbitDecomp_seed hs1 him1]
    dsimp [powRat, f]
    decide
  · dsimp [R, seedReadout]
    rw [if_neg hs2, orbitDecomp_seed hs2 him2]
    dsimp [powRat, f]
    rw [if_neg hne12]
    rat_ring

private theorem general_h2_uniqueness_aux (R : GI × GI → Rat) (c : Rat)
    (h0 : R (gzero, gzero) = 0) (hk : ∀ x, R (h2Mix x) = c * R x) (fuel : Nat) :
    ∀ (y : GI × GI), pairEnergy y ≤ fuel → R y = seedReadout c R y := by
  induction fuel with
  | zero =>
    intro y hf
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0; unfold seedReadout; rw [if_pos rfl, h0]
    · exfalso; have := pairEnergy_pos hy0; omega
  | succ fuel ih =>
    intro y hf
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0; unfold seedReadout; rw [if_pos rfl, h0]
    · cases him : inH2Image y with
      | false =>
        unfold seedReadout
        rw [if_neg hy0, orbitDecomp_seed hy0 him]
        dsimp [powRat]
        rat_ring
      | true =>
        have hlt := pairEnergy_parent_lt hy0 him
        have hpar_ne : h2Parent y ≠ (gzero, gzero) := by
          intro hz
          have := h2Mix_parent him
          rw [hz] at this
          exact hy0 this.symm
        have ih_res := ih (h2Parent y) (by omega)
        have hstep : R y = c * R (h2Parent y) := by
          conv => lhs; rw [← h2Mix_parent him]
          exact hk (h2Parent y)
        rw [hstep, ih_res]
        unfold seedReadout
        rw [if_neg hy0, if_neg hpar_ne, orbitDecomp_unfold_image hy0 him]
        dsimp [powRat]
        rat_ring

/-- Every general `H_2` weight-keeper is uniquely determined by its restriction to seeds. -/
theorem general_h2_uniqueness (R : GI × GI → Rat) (c : Rat)
    (h0 : R (gzero, gzero) = 0) (hk : ∀ x, R (h2Mix x) = c * R x) (y : GI × GI) :
    R y = seedReadout c R y :=
  general_h2_uniqueness_aux R c h0 hk (pairEnergy y) y (Nat.le_refl _)

/-- Necessary and sufficient algebraic test for separability of any anchored two-sector readout. -/
theorem separable_iff_axis_sum (R : GI × GI → Rat) (h0 : R (gzero, gzero) = 0) :
    (∃ u v : GI → Rat, u gzero = 0 ∧ v gzero = 0 ∧ ∀ a b, R (a, b) = u a + v b) ↔
    (∀ a b, R (a, b) = R (a, gzero) + R (gzero, b)) := by
  constructor
  · rintro ⟨u, v, hu0, hv0, hR⟩ a b
    rw [hR a b, hR a gzero, hR gzero b, hu0, hv0]
    rat_ring
  · intro hax
    exact ⟨fun a => R (a, gzero), fun b => R (gzero, b), h0, h0, hax⟩

def quadNonSep (p : GI × GI) : Rat :=
  3 * Q.ofInt p.1.1 * Q.ofInt p.1.1 + 2 * Q.ofInt p.1.1 * Q.ofInt p.2.1 + Q.ofInt p.2.1 * Q.ofInt p.2.1

/-- Positive quadratic non-separable witness at `c = 2`:
`R(a, b) = 3 x^2 + 2 x y + y^2` (`x = Re a`, `y = Re b`) is anchored, nonnegative everywhere,
and satisfies `R(H_2 p) = 2 R(p)`, yet fails `R(1, 1) = R(1, 0) + R(0, 1)`. -/
theorem positive_quadratic_nonseparable_witness :
    quadNonSep (gzero, gzero) = 0 ∧
    (∀ p, 0 ≤ quadNonSep p) ∧
    (∀ p, quadNonSep (h2Mix p) = 2 * quadNonSep p) ∧
    quadNonSep (gone, gone) ≠ quadNonSep (gone, gzero) + quadNonSep (gzero, gone) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro ⟨⟨x, _⟩, ⟨y, _⟩⟩
    have hsos : quadNonSep ((x, 0), (y, 0)) =
        (Q.ofInt x + Q.ofInt y) * (Q.ofInt x + Q.ofInt y) +
        2 * (Q.ofInt x * Q.ofInt x) := by
      dsimp [quadNonSep]
      have f3 : (3 : Rat) = 2 + 1 := rfl
      rw [f3]; rat_ring
    change 0 ≤ quadNonSep ((x, 0), (y, 0))
    rw [hsos]
    exact Q.add_nonneg (rat_square_nonnegative _)
      (Q.mul_nonneg (by decide : (0 : Rat) ≤ 2) (rat_square_nonnegative _))
  · intro ⟨⟨x, x2⟩, ⟨y, y2⟩⟩
    dsimp [quadNonSep, h2Mix, gadd, gsub]
    rw [rat_ofInt_add, rat_ofInt_sub]
    have f3 : (3 : Rat) = 2 + 1 := rfl
    rw [f3]; rat_ring

def symNonSep (p : GI × GI) : Rat :=
  if (p.1.2 == 0) && (p.2.2 == 0) then
    Q.ofInt (p.1.1 * p.1.1 + p.2.1 * p.2.1)
  else 0

/-- Without quadraticity, swap symmetry and independent sector sign symmetries at `c = 2` still
do not force separability: `symNonSep` has all those symmetries and keeps weight under `H_2`,
yet fails `symNonSep(1, i) = symNonSep(1, 0) + symNonSep(0, i)`. -/
theorem symmetric_nonseparable_witness :
    symNonSep (gzero, gzero) = 0 ∧
    (∀ p, 0 ≤ symNonSep p) ∧
    (∀ a b, symNonSep (b, a) = symNonSep (a, b)) ∧
    (∀ a b, symNonSep (gneg a, b) = symNonSep (a, b)) ∧
    (∀ a b, symNonSep (a, gneg b) = symNonSep (a, b)) ∧
    (∀ p, symNonSep (h2Mix p) = 2 * symNonSep p) ∧
    symNonSep (gone, gi) ≠ symNonSep (gone, gzero) + symNonSep (gzero, gi) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [symNonSep]
    cases (a2 == 0) && (b2 == 0)
    · rw [if_neg Bool.noConfusion]; exact rat_ofInt_nonneg (Int.le_refl 0)
    · rw [if_pos rfl]; exact rat_ofInt_nonneg (Int.add_nonneg (int_sq_nonneg a1) (int_sq_nonneg b1))
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [symNonSep]
    cases ha : (a2 == 0) <;> cases hb : (b2 == 0)
    · rfl
    · rfl
    · rfl
    · change Q.ofInt (b1 * b1 + a1 * a1) = Q.ofInt (a1 * a1 + b1 * b1)
      rw [Int.add_comm]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [symNonSep, gneg]
    have hneg0 : ((-a2) == 0) = (a2 == 0) := by
      by_cases h : a2 = 0
      · subst h; rfl
      · have hn : -a2 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr h]
    rw [hneg0]
    have hsq : (-a1) * (-a1) = a1 * a1 := by int_ring
    rw [hsq]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [symNonSep, gneg]
    have hneg0 : ((-b2) == 0) = (b2 == 0) := by
      by_cases h : b2 = 0
      · subst h; rfl
      · have hn : -b2 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr h]
    rw [hneg0]
    have hsq : (-b1) * (-b1) = b1 * b1 := by int_ring
    rw [hsq]
  · intro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [symNonSep, h2Mix, gadd, gsub]
    have heqv : (((a2 + b2 == 0) && (a2 - b2 == 0))) = ((a2 == 0) && (b2 == 0)) := by
      by_cases h1 : a2 = 0 <;> by_cases h2 : b2 = 0
      · subst h1; subst h2; rfl
      · subst h1
        have n1 : 0 + b2 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr h2]; rfl
      · subst h2
        have n1 : a2 + 0 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr h1]; rfl
      · by_cases hs : a2 + b2 = 0
        · have nd : a2 - b2 ≠ 0 := by omega
          rw [beq_iff_eq.mpr hs, beq_eq_false_iff_ne.mpr nd, beq_eq_false_iff_ne.mpr h1]; rfl
        · rw [beq_eq_false_iff_ne.mpr hs, beq_eq_false_iff_ne.mpr h1]; rfl
    rw [heqv]
    cases (a2 == 0) && (b2 == 0)
    · rw [if_neg Bool.noConfusion, if_neg Bool.noConfusion]; rat_ring
    · rw [if_pos rfl, if_pos rfl]
      have id1 : (a1 + b1) * (a1 + b1) + (a1 - b1) * (a1 - b1) =
          2 * (a1 * a1 + b1 * b1) := by
        rw [Int.two_mul]; int_ring
      rw [id1, rat_ofInt_mul]
      rfl

end WitnessedDifference.GaussianQuadraticSelector


#print axioms WitnessedDifference.GaussianQuadraticSelector.gneg_gneg
#print axioms WitnessedDifference.GaussianQuadraticSelector.gturn_gturn
#print axioms WitnessedDifference.GaussianQuadraticSelector.gneg_gturn
#print axioms WitnessedDifference.GaussianQuadraticSelector.gsub_gneg
#print axioms WitnessedDifference.GaussianQuadraticSelector.gadd_gneg
#print axioms WitnessedDifference.GaussianQuadraticSelector.gi_basis_decomp
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_ofInt_add
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_ofInt_neg
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_ofInt_sub
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_ofInt_mul
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_ofInt_pos
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_ofInt_nonneg
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_eq_zero_of_antisymm
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_cancel_pos_left
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_le_refl
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_nonneg_of_pos_mul
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_lt_or_le_zero
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_le_of_lt
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_pos_add_nonneg
#print axioms WitnessedDifference.GaussianQuadraticSelector.rat_lt_of_lt_of_le
#print axioms WitnessedDifference.GaussianQuadraticSelector.pow2_pos
#print axioms WitnessedDifference.GaussianQuadraticSelector.pow2_sub_one_pos
#print axioms WitnessedDifference.GaussianQuadraticSelector.sSum_add
#print axioms WitnessedDifference.GaussianQuadraticSelector.sSum_sub
#print axioms WitnessedDifference.GaussianQuadraticSelector.sSum_smul
#print axioms WitnessedDifference.GaussianQuadraticSelector.sSum_const
#print axioms WitnessedDifference.GaussianQuadraticSelector.sSum_nonneg
#print axioms WitnessedDifference.GaussianQuadraticSelector.term_le_sSum
#print axioms WitnessedDifference.GaussianQuadraticSelector.sSum_on_spike
#print axioms WitnessedDifference.GaussianQuadraticSelector.sSign_symm
#print axioms WitnessedDifference.GaussianQuadraticSelector.sSign_zero_right
#print axioms WitnessedDifference.GaussianQuadraticSelector.sylvester_zero
#print axioms WitnessedDifference.GaussianQuadraticSelector.sylvester_spike
#print axioms WitnessedDifference.GaussianQuadraticSelector.sylvesterRat_sq
#print axioms WitnessedDifference.GaussianQuadraticSelector.sylvesterRat_as_signed_sum
#print axioms WitnessedDifference.GaussianQuadraticSelector.paired_spike_identity
#print axioms WitnessedDifference.GaussianQuadraticSelector.separable_multiplier_forced
#print axioms WitnessedDifference.GaussianQuadraticSelector.n4_c_ne_two
#print axioms WitnessedDifference.GaussianQuadraticSelector.separable_even_and_equal
#print axioms WitnessedDifference.GaussianQuadraticSelector.sylvester_twoSpike
#print axioms WitnessedDifference.GaussianQuadraticSelector.separable_parallelogram
#print axioms WitnessedDifference.GaussianQuadraticSelector.evalQ_zero
#print axioms WitnessedDifference.GaussianQuadraticSelector.evalQ_parallelogram
#print axioms WitnessedDifference.GaussianQuadraticSelector.parallelogram_even
#print axioms WitnessedDifference.GaussianQuadraticSelector.parallelogram_double
#print axioms WitnessedDifference.GaussianQuadraticSelector.polarD_symm
#print axioms WitnessedDifference.GaussianQuadraticSelector.polarD_neg_left
#print axioms WitnessedDifference.GaussianQuadraticSelector.polarD_add_left
#print axioms WitnessedDifference.GaussianQuadraticSelector.polarD_scale_nat
#print axioms WitnessedDifference.GaussianQuadraticSelector.polarD_scale_int
#print axioms WitnessedDifference.GaussianQuadraticSelector.parallelogram_iff_quadratic
#print axioms WitnessedDifference.GaussianQuadraticSelector.nonneg_quadratic_iff_psd
#print axioms WitnessedDifference.GaussianQuadraticSelector.sylvester_keeps_common_parallelogram
#print axioms WitnessedDifference.GaussianQuadraticSelector.separable_sylvester_iff_psd
#print axioms WitnessedDifference.GaussianQuadraticSelector.quarter_turn_iff_isotropic
#print axioms WitnessedDifference.GaussianQuadraticSelector.anisotropic_witnesses_keep_weight
#print axioms WitnessedDifference.GaussianQuadraticSelector.gEnergy_pos_of_coord_ge
#print axioms WitnessedDifference.GaussianQuadraticSelector.pairMaxEnergy_ge
#print axioms WitnessedDifference.GaussianQuadraticSelector.no_finite_pair_list_forces_square
#print axioms WitnessedDifference.GaussianQuadraticSelector.add_congr
#print axioms WitnessedDifference.GaussianQuadraticSelector.sub_congr
#print axioms WitnessedDifference.GaussianQuadraticSelector.four_sub_two
#print axioms WitnessedDifference.GaussianQuadraticSelector.cyclic_c4_forces_isotropic
#print axioms WitnessedDifference.GaussianQuadraticSelector.pairEnergy_pos
#print axioms WitnessedDifference.GaussianQuadraticSelector.pairEnergy_h2
#print axioms WitnessedDifference.GaussianQuadraticSelector.h2Mix_parent
#print axioms WitnessedDifference.GaussianQuadraticSelector.inH2Image_h2Mix
#print axioms WitnessedDifference.GaussianQuadraticSelector.h2Parent_h2Mix
#print axioms WitnessedDifference.GaussianQuadraticSelector.h2Mix_ne_zero
#print axioms WitnessedDifference.GaussianQuadraticSelector.pairEnergy_parent_lt
#print axioms WitnessedDifference.GaussianQuadraticSelector.orbitDecompAux_zero_arg
#print axioms WitnessedDifference.GaussianQuadraticSelector.orbitDecompAux_eq_of_ge
#print axioms WitnessedDifference.GaussianQuadraticSelector.orbitDecomp_unfold_image
#print axioms WitnessedDifference.GaussianQuadraticSelector.orbitDecomp_zero
#print axioms WitnessedDifference.GaussianQuadraticSelector.orbitDecomp_seed
#print axioms WitnessedDifference.GaussianQuadraticSelector.orbitDecomp_step
#print axioms WitnessedDifference.GaussianQuadraticSelector.orbitDecomp_spec_aux
#print axioms WitnessedDifference.GaussianQuadraticSelector.orbitDecomp_spec
#print axioms WitnessedDifference.GaussianQuadraticSelector.powRat_nonneg
#print axioms WitnessedDifference.GaussianQuadraticSelector.seedReadout_keeps_weight
#print axioms WitnessedDifference.GaussianQuadraticSelector.every_nonneg_multiplier_realized
#print axioms WitnessedDifference.GaussianQuadraticSelector.general_h2_uniqueness_aux
#print axioms WitnessedDifference.GaussianQuadraticSelector.general_h2_uniqueness
#print axioms WitnessedDifference.GaussianQuadraticSelector.separable_iff_axis_sum
#print axioms WitnessedDifference.GaussianQuadraticSelector.positive_quadratic_nonseparable_witness
#print axioms WitnessedDifference.GaussianQuadraticSelector.symmetric_nonseparable_witness

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/src/WitnessedDifference/AdditiveTensorCompletion.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/src/WitnessedDifference/AdditiveTensorCompletion.lean`
- sha256: `3784304edea08ef6a59d4bfb5f126ef213f72bf520e75b5b6a994543c5124e9f`
- words: 5046

```lean
/-!
# Free alternatives, signed completion, and algebraic tensor composition

This module starts only after a type `X` of admitted generators has been
supplied.  Finite lists are quotiented by equality under every commutative
monoid interpretation.  The resulting carrier is the free commutative monoid
of finite alternatives.  Signed list pairs are quotiented by equality under
every abelian-group interpretation.  The resulting carrier is the free
abelian group and is the Grothendieck completion of the alternative carrier by
its universal extension property.

For two generator types, the free abelian group on pairs is then proved to be
the tensor object for biadditive maps between the two free abelian groups.
This is an algebraic construction.  It does not select complex scalars, a
norm, an involution, positivity, Hilbert completion, probabilities, or quantum
readout.

Lean core only.  The quotients use semantic equality, so their universal
properties are definitions followed by uniqueness proofs rather than imported
algebraic machinery.
-/

namespace WitnessedDifference.AdditiveTensorCompletion

universe u

set_option linter.checkUnivs false

/-! ## Explicit algebraic targets -/

/-- A commutative monoid, with every law carried explicitly. -/
structure CommMonoid where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x

/-- An abelian group.  The inverse-distribution laws are included explicitly
so that the file remains independent of a typeclass library. -/
structure AbelianGroup extends CommMonoid where
  neg : Carrier → Carrier
  add_neg : ∀ x, add x (neg x) = zero
  neg_zero : neg zero = zero
  neg_add : ∀ x y, neg (add x y) = add (neg x) (neg y)
  neg_neg : ∀ x, neg (neg x) = x

/-- Four-term interchange follows from associativity and commutativity. -/
theorem CommMonoid.interchange (M : CommMonoid) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  calc
    M.add (M.add a b) (M.add c d) = M.add a (M.add b (M.add c d)) :=
      M.add_assoc a b (M.add c d)
    _ = M.add a (M.add (M.add b c) d) :=
      congrArg (M.add a) (M.add_assoc b c d).symm
    _ = M.add a (M.add (M.add c b) d) :=
      congrArg (fun x => M.add a (M.add x d)) (M.add_comm b c)
    _ = M.add a (M.add c (M.add b d)) :=
      congrArg (M.add a) (M.add_assoc c b d)
    _ = M.add (M.add a c) (M.add b d) :=
      (M.add_assoc a c (M.add b d)).symm

/-! ## Free finite alternatives -/

/-- Evaluation of a finite word in a commutative monoid. -/
def evalList {X : Type u} (M : CommMonoid.{u}) (f : X → M.Carrier) :
    List X → M.Carrier
  | [] => M.zero
  | x :: xs => M.add (f x) (evalList M f xs)

theorem evalList_append {X : Type u} (M : CommMonoid.{u}) (f : X → M.Carrier)
    (xs ys : List X) :
    evalList M f (xs ++ ys) = M.add (evalList M f xs) (evalList M f ys) := by
  induction xs with
  | nil => exact (M.zero_add (evalList M f ys)).symm
  | cons x xs ih =>
      change M.add (f x) (evalList M f (xs ++ ys)) =
        M.add (M.add (f x) (evalList M f xs)) (evalList M f ys)
      rw [ih]
      exact (M.add_assoc (f x) (evalList M f xs) (evalList M f ys)).symm

/-- Two finite words represent the same alternative exactly when every
commutative-monoid interpretation gives them the same value. -/
def AlternativeEq {X : Type u} (xs ys : List X) : Prop :=
  ∀ (M : CommMonoid.{u}) (f : X → M.Carrier), evalList M f xs = evalList M f ys

theorem alternativeEq_refl {X : Type u} (xs : List X) : AlternativeEq xs xs := by
  intro M f
  rfl

theorem alternativeEq_symm {X : Type u} {xs ys : List X}
    (h : AlternativeEq xs ys) : AlternativeEq ys xs := by
  intro M f
  exact (h M f).symm

theorem alternativeEq_trans {X : Type u} {xs ys zs : List X}
    (h₁ : AlternativeEq xs ys) (h₂ : AlternativeEq ys zs) : AlternativeEq xs zs := by
  intro M f
  exact (h₁ M f).trans (h₂ M f)

theorem alternativeEq_append {X : Type u} {xs xs' ys ys' : List X}
    (hx : AlternativeEq xs xs') (hy : AlternativeEq ys ys') :
    AlternativeEq (xs ++ ys) (xs' ++ ys') := by
  intro M f
  rw [evalList_append, evalList_append, hx M f, hy M f]

def alternativeSetoid (X : Type u) : Setoid (List X) where
  r := AlternativeEq
  iseqv := {
    refl := alternativeEq_refl
    symm := alternativeEq_symm
    trans := alternativeEq_trans
  }

/-- The free commutative monoid of finite alternatives. -/
abbrev Alternative (X : Type u) := Quotient (alternativeSetoid X)

def alternativeMk {X : Type u} (xs : List X) : Alternative X :=
  Quotient.mk (alternativeSetoid X) xs

def alternativeZero {X : Type u} : Alternative X := alternativeMk []

def alternativeUnit {X : Type u} (x : X) : Alternative X := alternativeMk [x]

def alternativeAdd {X : Type u} : Alternative X → Alternative X → Alternative X :=
  Quotient.lift₂
    (fun xs ys => alternativeMk (xs ++ ys))
    (fun _ _ _ _ hx hy => Quotient.sound (alternativeEq_append hx hy))

theorem alternative_add_zero {X : Type u} (a : Alternative X) :
    alternativeAdd a alternativeZero = a := by
  refine Quotient.inductionOn a ?_
  intro xs
  change alternativeMk (xs ++ []) = alternativeMk xs
  rw [List.append_nil]

theorem alternative_zero_add {X : Type u} (a : Alternative X) :
    alternativeAdd alternativeZero a = a := by
  refine Quotient.inductionOn a ?_
  intro xs
  rfl

theorem alternative_add_assoc {X : Type u} (a b c : Alternative X) :
    alternativeAdd (alternativeAdd a b) c = alternativeAdd a (alternativeAdd b c) := by
  refine Quotient.inductionOn a ?_
  intro xs
  refine Quotient.inductionOn b ?_
  intro ys
  refine Quotient.inductionOn c ?_
  intro zs
  change alternativeMk ((xs ++ ys) ++ zs) = alternativeMk (xs ++ (ys ++ zs))
  rw [List.append_assoc]

theorem alternative_add_comm {X : Type u} (a b : Alternative X) :
    alternativeAdd a b = alternativeAdd b a := by
  refine Quotient.inductionOn a ?_
  intro xs
  refine Quotient.inductionOn b ?_
  intro ys
  apply Quotient.sound
  intro M f
  rw [evalList_append, evalList_append]
  exact M.add_comm (evalList M f xs) (evalList M f ys)

/-- The canonical fold from alternatives to a declared commutative monoid. -/
def alternativeLift {X : Type u} (M : CommMonoid.{u}) (f : X → M.Carrier) :
    Alternative X → M.Carrier :=
  Quotient.lift (evalList M f) (fun _ _ h => h M f)

theorem alternativeLift_zero {X : Type u} (M : CommMonoid.{u}) (f : X → M.Carrier) :
    alternativeLift M f alternativeZero = M.zero := rfl

theorem alternativeLift_unit {X : Type u} (M : CommMonoid.{u}) (f : X → M.Carrier)
    (x : X) : alternativeLift M f (alternativeUnit x) = f x := by
  exact M.add_zero (f x)

theorem alternativeLift_add {X : Type u} (M : CommMonoid.{u}) (f : X → M.Carrier)
    (a b : Alternative X) :
    alternativeLift M f (alternativeAdd a b) =
      M.add (alternativeLift M f a) (alternativeLift M f b) := by
  refine Quotient.inductionOn a ?_
  intro xs
  refine Quotient.inductionOn b ?_
  intro ys
  exact evalList_append M f xs ys

/-- The free-alternative fold is the unique map preserving zero, addition,
and every admitted generator. -/
theorem alternativeLift_unique {X : Type u} (M : CommMonoid.{u}) (f : X → M.Carrier)
    (h : Alternative X → M.Carrier)
    (hzero : h alternativeZero = M.zero)
    (hadd : ∀ a b, h (alternativeAdd a b) = M.add (h a) (h b))
    (hunit : ∀ x, h (alternativeUnit x) = f x) :
    ∀ a, h a = alternativeLift M f a := by
  intro a
  refine Quotient.inductionOn a ?_
  intro xs
  induction xs with
  | nil => exact hzero
  | cons x xs ih =>
      change h (alternativeMk (x :: xs)) = evalList M f (x :: xs)
      have hdecomp : alternativeMk (x :: xs) =
          alternativeAdd (alternativeUnit x) (alternativeMk xs) := rfl
      have ih' : h (alternativeMk xs) = evalList M f xs := ih
      rw [hdecomp, hadd, hunit, ih']
      rfl

/-! ## Free signed completion -/

/-- Evaluation of a positive/negative word pair in an abelian group. -/
def evalSigned {X : Type u} (G : AbelianGroup.{u}) (f : X → G.Carrier)
    (pair : List X × List X) : G.Carrier :=
  G.add (evalList G.toCommMonoid f pair.1)
    (G.neg (evalList G.toCommMonoid f pair.2))

/-- Semantic equality of signed expressions. -/
def SignedEq {X : Type u} (p q : List X × List X) : Prop :=
  ∀ (G : AbelianGroup.{u}) (f : X → G.Carrier), evalSigned G f p = evalSigned G f q

theorem signedEq_refl {X : Type u} (p : List X × List X) : SignedEq p p := by
  intro G f
  rfl

theorem signedEq_symm {X : Type u} {p q : List X × List X}
    (h : SignedEq p q) : SignedEq q p := by
  intro G f
  exact (h G f).symm

theorem signedEq_trans {X : Type u} {p q r : List X × List X}
    (h₁ : SignedEq p q) (h₂ : SignedEq q r) : SignedEq p r := by
  intro G f
  exact (h₁ G f).trans (h₂ G f)

def signedSetoid (X : Type u) : Setoid (List X × List X) where
  r := SignedEq
  iseqv := {
    refl := signedEq_refl
    symm := signedEq_symm
    trans := signedEq_trans
  }

/-- The free abelian group on the admitted generators. -/
abbrev Signed (X : Type u) := Quotient (signedSetoid X)

def signedMk {X : Type u} (p : List X × List X) : Signed X :=
  Quotient.mk (signedSetoid X) p

def signedZero {X : Type u} : Signed X := signedMk ([], [])

def signedUnit {X : Type u} (x : X) : Signed X := signedMk ([x], [])

theorem evalSigned_add_pair {X : Type u} (G : AbelianGroup.{u})
    (f : X → G.Carrier) (p q : List X × List X) :
    evalSigned G f (p.1 ++ q.1, p.2 ++ q.2) =
      G.add (evalSigned G f p) (evalSigned G f q) := by
  simp only [evalSigned, evalList_append, G.neg_add]
  exact G.toCommMonoid.interchange _ _ _ _

theorem evalSigned_neg_pair {X : Type u} (G : AbelianGroup.{u})
    (f : X → G.Carrier) (p : List X × List X) :
    evalSigned G f (p.2, p.1) = G.neg (evalSigned G f p) := by
  simp only [evalSigned, G.neg_add, G.neg_neg]
  exact G.add_comm _ _

theorem signedEq_add {X : Type u} {p p' q q' : List X × List X}
    (hp : SignedEq p p') (hq : SignedEq q q') :
    SignedEq (p.1 ++ q.1, p.2 ++ q.2) (p'.1 ++ q'.1, p'.2 ++ q'.2) := by
  intro G f
  rw [evalSigned_add_pair, evalSigned_add_pair, hp G f, hq G f]

theorem signedEq_neg {X : Type u} {p q : List X × List X}
    (h : SignedEq p q) : SignedEq (p.2, p.1) (q.2, q.1) := by
  intro G f
  rw [evalSigned_neg_pair, evalSigned_neg_pair, h G f]

def signedAdd {X : Type u} : Signed X → Signed X → Signed X :=
  Quotient.lift₂
    (fun p q => signedMk (p.1 ++ q.1, p.2 ++ q.2))
    (fun _ _ _ _ hp hq => Quotient.sound (signedEq_add hp hq))

def signedNeg {X : Type u} : Signed X → Signed X :=
  Quotient.lift (fun p => signedMk (p.2, p.1))
    (fun _ _ h => Quotient.sound (signedEq_neg h))

theorem signed_zero_add {X : Type u} (a : Signed X) :
    signedAdd signedZero a = a := by
  refine Quotient.inductionOn a ?_
  intro p
  cases p
  rfl

theorem signed_add_zero {X : Type u} (a : Signed X) :
    signedAdd a signedZero = a := by
  refine Quotient.inductionOn a ?_
  intro p
  cases p with
  | mk ps ns =>
      change signedMk (ps ++ [], ns ++ []) = signedMk (ps, ns)
      rw [List.append_nil, List.append_nil]

theorem signed_add_assoc {X : Type u} (a b c : Signed X) :
    signedAdd (signedAdd a b) c = signedAdd a (signedAdd b c) := by
  refine Quotient.inductionOn a ?_
  intro p
  refine Quotient.inductionOn b ?_
  intro q
  refine Quotient.inductionOn c ?_
  intro r
  cases p with
  | mk ps ns =>
    cases q with
    | mk qs ms =>
      cases r with
      | mk rs ls =>
        change signedMk ((ps ++ qs) ++ rs, (ns ++ ms) ++ ls) =
          signedMk (ps ++ (qs ++ rs), ns ++ (ms ++ ls))
        rw [List.append_assoc, List.append_assoc]

theorem signed_add_comm {X : Type u} (a b : Signed X) :
    signedAdd a b = signedAdd b a := by
  refine Quotient.inductionOn a ?_
  intro p
  refine Quotient.inductionOn b ?_
  intro q
  apply Quotient.sound
  intro G f
  rw [evalSigned_add_pair, evalSigned_add_pair]
  exact G.add_comm _ _

theorem signed_neg_zero {X : Type u} : signedNeg (signedZero : Signed X) = signedZero := rfl

theorem signed_neg_add {X : Type u} (a b : Signed X) :
    signedNeg (signedAdd a b) = signedAdd (signedNeg a) (signedNeg b) := by
  refine Quotient.inductionOn a ?_
  intro p
  refine Quotient.inductionOn b ?_
  intro q
  apply Quotient.sound
  intro G f
  rw [evalSigned_neg_pair, evalSigned_add_pair, G.neg_add]

theorem signed_neg_neg {X : Type u} (a : Signed X) : signedNeg (signedNeg a) = a := by
  refine Quotient.inductionOn a ?_
  intro p
  cases p
  rfl

theorem signed_add_neg {X : Type u} (a : Signed X) :
    signedAdd a (signedNeg a) = signedZero := by
  refine Quotient.inductionOn a ?_
  intro p
  apply Quotient.sound
  intro G f
  change evalSigned G f (p.1 ++ p.2, p.2 ++ p.1) = evalSigned G f ([], [])
  simp only [evalSigned, evalList_append, evalList, G.neg_zero, G.add_zero]
  rw [G.add_comm (evalList G.toCommMonoid f p.2)
    (evalList G.toCommMonoid f p.1), G.add_neg]

/-- The quotient carries the required abelian-group structure. -/
abbrev signedGroup (X : Type u) : AbelianGroup.{u} where
  Carrier := Signed X
  zero := signedZero
  add := signedAdd
  zero_add := signed_zero_add
  add_zero := signed_add_zero
  add_assoc := signed_add_assoc
  add_comm := signed_add_comm
  neg := signedNeg
  add_neg := signed_add_neg
  neg_zero := signed_neg_zero
  neg_add := signed_neg_add
  neg_neg := signed_neg_neg

/-- The canonical homomorphism from alternatives to their signed completion. -/
def alternativeToSigned {X : Type u} : Alternative X → Signed X :=
  Quotient.lift (fun xs => signedMk (xs, [])) (by
    intro xs ys h
    apply Quotient.sound
    intro G f
    simp only [evalSigned, evalList, G.neg_zero, G.add_zero]
    exact h G.toCommMonoid f)

theorem alternativeToSigned_zero {X : Type u} :
    alternativeToSigned (alternativeZero : Alternative X) = signedZero := rfl

theorem alternativeToSigned_unit {X : Type u} (x : X) :
    alternativeToSigned (alternativeUnit x) = signedUnit x := rfl

theorem alternativeToSigned_add {X : Type u} (a b : Alternative X) :
    alternativeToSigned (alternativeAdd a b) =
      signedAdd (alternativeToSigned a) (alternativeToSigned b) := by
  refine Quotient.inductionOn a ?_
  intro xs
  refine Quotient.inductionOn b ?_
  intro ys
  rfl

/-- Every signed expression is a difference of two finite alternatives. -/
theorem signed_is_difference {X : Type u} (s : Signed X) :
    ∃ p n : Alternative X,
      s = signedAdd (alternativeToSigned p) (signedNeg (alternativeToSigned n)) := by
  refine Quotient.inductionOn s ?_
  intro pair
  refine ⟨alternativeMk pair.1, alternativeMk pair.2, ?_⟩
  cases pair with
  | mk ps ns =>
      change signedMk (ps, ns) = signedMk (ps ++ [], [] ++ ns)
      rw [List.append_nil, List.nil_append]

/-! ## Universal property of the signed completion -/

/-- A homomorphism between explicit abelian groups. -/
structure GroupHom (A B : AbelianGroup.{u}) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

theorem GroupHom.ext {A B : AbelianGroup} (h k : GroupHom A B)
    (pointwise : ∀ x, h.toFun x = k.toFun x) : h = k := by
  cases h with
  | mk hf h0 ha hn =>
      cases k with
      | mk kf k0 ka kn =>
          have hfun : hf = kf := funext pointwise
          cases hfun
          rfl

/-- The canonical signed fold into any abelian group. -/
def signedLift {X : Type u} (G : AbelianGroup.{u}) (f : X → G.Carrier) :
    Signed X → G.Carrier :=
  Quotient.lift (evalSigned G f) (fun _ _ h => h G f)

theorem signedLift_zero {X : Type u} (G : AbelianGroup.{u}) (f : X → G.Carrier) :
    signedLift G f signedZero = G.zero := by
  change evalSigned G f ([], []) = G.zero
  simp only [evalSigned, evalList, G.neg_zero, G.add_zero]

theorem signedLift_unit {X : Type u} (G : AbelianGroup.{u}) (f : X → G.Carrier)
    (x : X) : signedLift G f (signedUnit x) = f x := by
  change evalSigned G f ([x], []) = f x
  simp only [evalSigned, evalList, G.neg_zero, G.add_zero]

theorem signedLift_add {X : Type u} (G : AbelianGroup.{u}) (f : X → G.Carrier)
    (a b : Signed X) :
    signedLift G f (signedAdd a b) = G.add (signedLift G f a) (signedLift G f b) := by
  refine Quotient.inductionOn a ?_
  intro p
  refine Quotient.inductionOn b ?_
  intro q
  exact evalSigned_add_pair G f p q

theorem signedLift_neg {X : Type u} (G : AbelianGroup.{u}) (f : X → G.Carrier)
    (a : Signed X) : signedLift G f (signedNeg a) = G.neg (signedLift G f a) := by
  refine Quotient.inductionOn a ?_
  intro p
  exact evalSigned_neg_pair G f p

def signedLiftHom {X : Type u} (G : AbelianGroup.{u}) (f : X → G.Carrier) :
    GroupHom (signedGroup X) G where
  toFun := signedLift G f
  map_zero := signedLift_zero G f
  map_add := signedLift_add G f
  map_neg := signedLift_neg G f

theorem signedLift_positive_list {X : Type u} (G : AbelianGroup.{u})
    (f : X → G.Carrier) (xs : List X) :
    signedLift G f (signedMk (xs, [])) = evalList G.toCommMonoid f xs := by
  change evalSigned G f (xs, []) = evalList G.toCommMonoid f xs
  simp only [evalSigned, evalList, G.neg_zero, G.add_zero]

/-- Every group homomorphism out of the signed carrier is determined by its
values on admitted generators. -/
theorem signedHom_eq_lift {X : Type u} (G : AbelianGroup.{u})
    (h : GroupHom (signedGroup X) G) :
    h = signedLiftHom G (fun x => h.toFun (signedUnit x)) := by
  apply GroupHom.ext
  intro s
  refine Quotient.inductionOn s ?_
  intro pair
  change h.toFun (signedMk pair) =
    evalSigned G (fun x => h.toFun (signedUnit x)) pair
  have positive : ∀ xs : List X,
      h.toFun (signedMk (xs, [])) =
        evalList G.toCommMonoid (fun x => h.toFun (signedUnit x)) xs := by
    intro xs
    induction xs with
    | nil => exact h.map_zero
    | cons x xs ih =>
        have decomp : signedMk (x :: xs, []) =
            signedAdd (signedUnit x) (signedMk (xs, [])) := rfl
        rw [decomp, h.map_add, ih]
        rfl
  have decomp : signedMk pair = signedAdd (signedMk (pair.1, []))
      (signedNeg (signedMk (pair.2, []))) := by
    cases pair with
    | mk ps ns =>
        change signedMk (ps, ns) = signedMk (ps ++ [], [] ++ ns)
        rw [List.append_nil, List.nil_append]
  rw [decomp, h.map_add, h.map_neg, positive, positive]
  rfl

/-- Grothendieck extension: every alternative-monoid map into an abelian group
extends uniquely to the signed carrier. -/
theorem grothendieck_extension {X : Type u} (G : AbelianGroup.{u})
    (h : Alternative X → G.Carrier)
    (hzero : h alternativeZero = G.zero)
    (hadd : ∀ a b, h (alternativeAdd a b) = G.add (h a) (h b)) :
    ∃ k : GroupHom (signedGroup X) G,
      (∀ a, k.toFun (alternativeToSigned a) = h a) ∧
      ∀ k' : GroupHom (signedGroup X) G,
        (∀ a, k'.toFun (alternativeToSigned a) = h a) → k' = k := by
  let f : X → G.Carrier := fun x => h (alternativeUnit x)
  let k : GroupHom (signedGroup X) G := signedLiftHom G f
  refine ⟨k, ?_, ?_⟩
  · intro a
    refine Quotient.inductionOn a ?_
    intro xs
    change signedLift G f (signedMk (xs, [])) = h (alternativeMk xs)
    rw [signedLift_positive_list]
    symm
    exact alternativeLift_unique G.toCommMonoid f h hzero hadd (fun _ => rfl)
      (alternativeMk xs)
  · intro k' hk'
    have generators : ∀ x, k'.toFun (signedUnit x) = f x := by
      intro x
      exact hk' (alternativeUnit x)
    calc
      k' = signedLiftHom G (fun x => k'.toFun (signedUnit x)) := signedHom_eq_lift G k'
      _ = signedLiftHom G f := by
        apply GroupHom.ext
        intro s
        apply congrArg (fun g => signedLift G g s)
        funext x
        exact generators x
      _ = k := rfl

/-! ## Tensor object for independent biadditive composition -/

/-- Pointwise abelian-group structure on homomorphisms. -/
def zeroHom (A B : AbelianGroup.{u}) : GroupHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_neg := fun _ => B.neg_zero.symm

def addHom {A B : AbelianGroup.{u}} (h k : GroupHom A B) : GroupHom A B where
  toFun := fun x => B.add (h.toFun x) (k.toFun x)
  map_zero := by rw [h.map_zero, k.map_zero, B.zero_add]
  map_add := by
    intro x y
    rw [h.map_add, k.map_add]
    exact B.toCommMonoid.interchange _ _ _ _
  map_neg := by intro x; rw [h.map_neg, k.map_neg, B.neg_add]

def negHom {A B : AbelianGroup.{u}} (h : GroupHom A B) : GroupHom A B where
  toFun := fun x => B.neg (h.toFun x)
  map_zero := by rw [h.map_zero, B.neg_zero]
  map_add := by intro x y; rw [h.map_add, B.neg_add]
  map_neg := by intro x; rw [h.map_neg, B.neg_neg]

abbrev homGroup (A B : AbelianGroup.{u}) : AbelianGroup.{u} where
  Carrier := GroupHom A B
  zero := zeroHom A B
  add := addHom
  zero_add := by
    intro h
    apply GroupHom.ext
    intro x
    exact B.zero_add _
  add_zero := by
    intro h
    apply GroupHom.ext
    intro x
    exact B.add_zero _
  add_assoc := by
    intro h k l
    apply GroupHom.ext
    intro x
    exact B.add_assoc _ _ _
  add_comm := by
    intro h k
    apply GroupHom.ext
    intro x
    exact B.add_comm _ _
  neg := negHom
  add_neg := by
    intro h
    apply GroupHom.ext
    intro x
    exact B.add_neg _
  neg_zero := by
    apply GroupHom.ext
    intro x
    exact B.neg_zero
  neg_add := by
    intro h k
    apply GroupHom.ext
    intro x
    exact B.neg_add _ _
  neg_neg := by
    intro h
    apply GroupHom.ext
    intro x
    exact B.neg_neg _

/-- Algebraic tensor carrier for the two free signed systems. -/
abbrev Tensor (X Y : Type u) := Signed (X × Y)

/-- For one generator on the left, extend paired generators over the whole
right signed carrier. -/
def tensorRightGenerator {X Y : Type u} (x : X) :
    GroupHom (signedGroup Y) (signedGroup (X × Y)) :=
  signedLiftHom (signedGroup (X × Y)) (fun y => signedUnit (x, y))

/-- Extend the preceding right homomorphisms over the left signed carrier. -/
def tensorCurried {X Y : Type u} :
    GroupHom (signedGroup X) (homGroup (signedGroup Y) (signedGroup (X × Y))) :=
  signedLiftHom (homGroup (signedGroup Y) (signedGroup (X × Y))) tensorRightGenerator

/-- Canonical biadditive independent composition. -/
def tensor {X Y : Type u} (a : Signed X) (b : Signed Y) : Tensor X Y :=
  (tensorCurried.toFun a).toFun b

theorem tensor_unit_unit {X Y : Type u} (x : X) (y : Y) :
    tensor (signedUnit x) (signedUnit y) = signedUnit (x, y) := by
  change (signedLift (homGroup (signedGroup Y) (signedGroup (X × Y)))
    tensorRightGenerator (signedUnit x)).toFun (signedUnit y) = signedUnit (x, y)
  rw [signedLift_unit]
  change signedLift (signedGroup (X × Y)) (fun y => signedUnit (x, y))
    (signedUnit y) = signedUnit (x, y)
  rw [signedLift_unit]

theorem tensor_zero_left {X Y : Type u} (b : Signed Y) :
    tensor (signedZero : Signed X) b = signedZero := by
  rw [tensor, tensorCurried.map_zero]
  rfl

theorem tensor_add_left {X Y : Type u} (a a' : Signed X) (b : Signed Y) :
    tensor (signedAdd a a') b = signedAdd (tensor a b) (tensor a' b) := by
  rw [tensor, tensorCurried.map_add]
  rfl

theorem tensor_neg_left {X Y : Type u} (a : Signed X) (b : Signed Y) :
    tensor (signedNeg a) b = signedNeg (tensor a b) := by
  rw [tensor, tensorCurried.map_neg]
  rfl

theorem tensor_zero_right {X Y : Type u} (a : Signed X) :
    tensor a (signedZero : Signed Y) = signedZero := by
  exact (tensorCurried.toFun a).map_zero

theorem tensor_add_right {X Y : Type u} (a : Signed X) (b b' : Signed Y) :
    tensor a (signedAdd b b') = signedAdd (tensor a b) (tensor a b') := by
  exact (tensorCurried.toFun a).map_add b b'

theorem tensor_neg_right {X Y : Type u} (a : Signed X) (b : Signed Y) :
    tensor a (signedNeg b) = signedNeg (tensor a b) := by
  exact (tensorCurried.toFun a).map_neg b

/-- Any declared operation on generators has a canonical biadditive extension.
For contextual histories, the generator operation can be compatible sequential
composition on fixed source/middle/target hom-sets. -/
def extendBinary {X Y Z : Type u} (operation : X → Y → Z)
    (a : Signed X) (b : Signed Y) : Signed Z :=
  (signedLiftHom (signedGroup Z) (fun xy => signedUnit (operation xy.1 xy.2))).toFun
    (tensor a b)

theorem extendBinary_unit_unit {X Y Z : Type u} (operation : X → Y → Z)
    (x : X) (y : Y) :
    extendBinary operation (signedUnit x) (signedUnit y) =
      signedUnit (operation x y) := by
  rw [extendBinary, tensor_unit_unit]
  change signedLift (signedGroup Z) (fun xy => signedUnit (operation xy.1 xy.2))
    (signedUnit (x, y)) = signedUnit (operation x y)
  rw [signedLift_unit]

theorem extendBinary_add_left {X Y Z : Type u} (operation : X → Y → Z)
    (a a' : Signed X) (b : Signed Y) :
    extendBinary operation (signedAdd a a') b =
      signedAdd (extendBinary operation a b) (extendBinary operation a' b) := by
  rw [extendBinary, tensor_add_left, GroupHom.map_add]
  rfl

theorem extendBinary_add_right {X Y Z : Type u} (operation : X → Y → Z)
    (a : Signed X) (b b' : Signed Y) :
    extendBinary operation a (signedAdd b b') =
      signedAdd (extendBinary operation a b) (extendBinary operation a b') := by
  rw [extendBinary, tensor_add_right, GroupHom.map_add]
  rfl

/-- A submitted biadditive map out of two signed systems. -/
structure BiadditiveMap (X Y : Type u) (G : AbelianGroup.{u}) where
  toFun : Signed X → Signed Y → G.Carrier
  left_zero : ∀ b, toFun signedZero b = G.zero
  left_add : ∀ a a' b, toFun (signedAdd a a') b = G.add (toFun a b) (toFun a' b)
  left_neg : ∀ a b, toFun (signedNeg a) b = G.neg (toFun a b)
  right_zero : ∀ a, toFun a signedZero = G.zero
  right_add : ∀ a b b', toFun a (signedAdd b b') = G.add (toFun a b) (toFun a b')
  right_neg : ∀ a b, toFun a (signedNeg b) = G.neg (toFun a b)

def BiadditiveMap.leftHom {X Y : Type u} {G : AbelianGroup.{u}}
    (B : BiadditiveMap X Y G) (b : Signed Y) : GroupHom (signedGroup X) G where
  toFun := fun a => B.toFun a b
  map_zero := B.left_zero b
  map_add := fun a a' => B.left_add a a' b
  map_neg := fun a => B.left_neg a b

def BiadditiveMap.rightHom {X Y : Type u} {G : AbelianGroup.{u}}
    (B : BiadditiveMap X Y G) (a : Signed X) : GroupHom (signedGroup Y) G where
  toFun := B.toFun a
  map_zero := B.right_zero a
  map_add := B.right_add a
  map_neg := B.right_neg a

/-- The factor induced by a biadditive map, defined on pair generators. -/
def tensorFactor {X Y : Type u} {G : AbelianGroup.{u}} (B : BiadditiveMap X Y G) :
    GroupHom (signedGroup (X × Y)) G :=
  signedLiftHom G (fun xy => B.toFun (signedUnit xy.1) (signedUnit xy.2))

theorem tensorFactor_right_generator {X Y : Type u} {G : AbelianGroup.{u}}
    (B : BiadditiveMap X Y G) (x : X) (b : Signed Y) :
    (tensorFactor B).toFun (tensor (signedUnit x) b) =
      B.toFun (signedUnit x) b := by
  let h : GroupHom (signedGroup Y) G := {
    toFun := fun b => (tensorFactor B).toFun (tensor (signedUnit x) b)
    map_zero := by rw [tensor_zero_right, (tensorFactor B).map_zero]
    map_add := by
      intro b b'
      rw [tensor_add_right, (tensorFactor B).map_add]
    map_neg := by
      intro b
      rw [tensor_neg_right, (tensorFactor B).map_neg]
  }
  have hh := signedHom_eq_lift G h
  have hk := signedHom_eq_lift G (B.rightHom (signedUnit x))
  have generators : ∀ y,
      h.toFun (signedUnit y) = (B.rightHom (signedUnit x)).toFun (signedUnit y) := by
    intro y
    change (tensorFactor B).toFun (tensor (signedUnit x) (signedUnit y)) =
      B.toFun (signedUnit x) (signedUnit y)
    rw [tensor_unit_unit]
    exact signedLift_unit G
      (fun xy => B.toFun (signedUnit xy.1) (signedUnit xy.2)) (x, y)
  have equal : h = B.rightHom (signedUnit x) := by
    calc
      h = signedLiftHom G (fun y => h.toFun (signedUnit y)) := hh
      _ = signedLiftHom G
          (fun y => (B.rightHom (signedUnit x)).toFun (signedUnit y)) := by
        apply GroupHom.ext
        intro s
        apply congrArg (fun g => signedLift G g s)
        funext y
        exact generators y
      _ = B.rightHom (signedUnit x) := hk.symm
  exact congrArg (fun k => k.toFun b) equal

/-- Every biadditive map factors through the tensor carrier. -/
theorem tensorFactor_factors {X Y : Type u} {G : AbelianGroup.{u}}
    (B : BiadditiveMap X Y G) (a : Signed X) (b : Signed Y) :
    (tensorFactor B).toFun (tensor a b) = B.toFun a b := by
  let h : GroupHom (signedGroup X) G := {
    toFun := fun a => (tensorFactor B).toFun (tensor a b)
    map_zero := by rw [tensor_zero_left, (tensorFactor B).map_zero]
    map_add := by
      intro a a'
      rw [tensor_add_left, (tensorFactor B).map_add]
    map_neg := by
      intro a
      rw [tensor_neg_left, (tensorFactor B).map_neg]
  }
  have hh := signedHom_eq_lift G h
  have hk := signedHom_eq_lift G (B.leftHom b)
  have generators : ∀ x,
      h.toFun (signedUnit x) = (B.leftHom b).toFun (signedUnit x) := by
    intro x
    exact tensorFactor_right_generator B x b
  have equal : h = B.leftHom b := by
    calc
      h = signedLiftHom G (fun x => h.toFun (signedUnit x)) := hh
      _ = signedLiftHom G (fun x => (B.leftHom b).toFun (signedUnit x)) := by
        apply GroupHom.ext
        intro s
        apply congrArg (fun g => signedLift G g s)
        funext x
        exact generators x
      _ = B.leftHom b := hk.symm
  exact congrArg (fun k => k.toFun a) equal

/-- The factor through the tensor carrier is unique. -/
theorem tensorFactor_unique {X Y : Type u} {G : AbelianGroup.{u}}
    (B : BiadditiveMap X Y G) (h : GroupHom (signedGroup (X × Y)) G)
    (onPure : ∀ x y, h.toFun (tensor (signedUnit x) (signedUnit y)) =
      B.toFun (signedUnit x) (signedUnit y)) :
    h = tensorFactor B := by
  calc
    h = signedLiftHom G (fun xy => h.toFun (signedUnit xy)) := signedHom_eq_lift G h
    _ = signedLiftHom G
        (fun xy => B.toFun (signedUnit xy.1) (signedUnit xy.2)) := by
      apply GroupHom.ext
      intro s
      apply congrArg (fun g => signedLift G g s)
      funext xy
      rw [← tensor_unit_unit]
      exact onPure xy.1 xy.2
    _ = tensorFactor B := rfl

end WitnessedDifference.AdditiveTensorCompletion


```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/src/WitnessedDifference/DaggerObserverPairing.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/src/WitnessedDifference/DaggerObserverPairing.lean`
- sha256: `c2ef874a00fa5fc13215eb04f3e60b2caa04e0a714dbd8477632e2b8b92f76b7`
- words: 1714

```lean
import WitnessedDifference.AdditiveTensorCompletion

/-!
# Dagger extension and positive observer pairings

An involution on admitted generators extends uniquely to the free signed
carrier and componentwise through its algebraic tensor object.  Separately, a
declared additive observer into two integer coordinates induces a symmetric
positive-semidefinite Gram pairing.  Its self-null vectors are exactly the
observer kernel, and equal reports are exactly null observed differences.

No dagger, observer, positive form, complex structure, or probability readout
is selected by primitive difference.  This file proves preservation after the
corresponding finite data have been supplied.  Lean core plus the bundled Omega
tactic only.
-/

namespace WitnessedDifference.DaggerObserverPairing

open WitnessedDifference.AdditiveTensorCompletion

universe u

set_option linter.checkUnivs false

/-! ## Dagger on a free signed carrier -/

/-- A declared involution on admitted generators. -/
structure GeneratorDagger (X : Type u) where
  dagger : X → X
  involutive : ∀ x, dagger (dagger x) = x

def identityHom (A : AbelianGroup.{u}) : GroupHom A A where
  toFun := id
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

def composeHom {A B C : AbelianGroup.{u}} (g : GroupHom B C) (f : GroupHom A B) :
    GroupHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := by intro x y; rw [f.map_add, g.map_add]
  map_neg := by intro x; rw [f.map_neg, g.map_neg]

/-- Homomorphisms from a free signed carrier agree when they agree on units. -/
theorem signedHom_ext_units {X : Type u} {G : AbelianGroup.{u}}
    (h k : GroupHom (signedGroup X) G)
    (onUnits : ∀ x, h.toFun (signedUnit x) = k.toFun (signedUnit x)) : h = k := by
  calc
    h = signedLiftHom G (fun x => h.toFun (signedUnit x)) := signedHom_eq_lift G h
    _ = signedLiftHom G (fun x => k.toFun (signedUnit x)) := by
      apply GroupHom.ext
      intro s
      apply congrArg (fun f => signedLift G f s)
      funext x
      exact onUnits x
    _ = k := (signedHom_eq_lift G k).symm

/-- The unique additive extension of the generator dagger. -/
def signedDaggerHom {X : Type u} (I : GeneratorDagger X) :
    GroupHom (signedGroup X) (signedGroup X) :=
  signedLiftHom (signedGroup X) (fun x => signedUnit (I.dagger x))

def signedDagger {X : Type u} (I : GeneratorDagger X) (a : Signed X) : Signed X :=
  (signedDaggerHom I).toFun a

theorem signedDagger_unit {X : Type u} (I : GeneratorDagger X) (x : X) :
    signedDagger I (signedUnit x) = signedUnit (I.dagger x) := by
  exact signedLift_unit (signedGroup X) (fun x => signedUnit (I.dagger x)) x

theorem signedDagger_add {X : Type u} (I : GeneratorDagger X) (a b : Signed X) :
    signedDagger I (signedAdd a b) =
      signedAdd (signedDagger I a) (signedDagger I b) :=
  (signedDaggerHom I).map_add a b

theorem signedDagger_neg {X : Type u} (I : GeneratorDagger X) (a : Signed X) :
    signedDagger I (signedNeg a) = signedNeg (signedDagger I a) :=
  (signedDaggerHom I).map_neg a

/-- The additive extension is itself involutive. -/
theorem signedDagger_involutive {X : Type u} (I : GeneratorDagger X)
    (a : Signed X) : signedDagger I (signedDagger I a) = a := by
  let twice := composeHom (signedDaggerHom I) (signedDaggerHom I)
  have h : twice = identityHom (signedGroup X) := by
    apply signedHom_ext_units
    intro x
    change signedDagger I (signedDagger I (signedUnit x)) = signedUnit x
    rw [signedDagger_unit, signedDagger_unit, I.involutive]
  exact congrArg (fun k => k.toFun a) h

/-! ## Compatibility with the algebraic tensor object -/

def pairDagger {X Y : Type u} (I : GeneratorDagger X) (J : GeneratorDagger Y) :
    GeneratorDagger (X × Y) where
  dagger := fun xy => (I.dagger xy.1, J.dagger xy.2)
  involutive := by
    intro xy
    cases xy
    simp only [I.involutive, J.involutive]

def tensorLeftHom {X Y : Type u} (b : Signed Y) :
    GroupHom (signedGroup X) (signedGroup (X × Y)) where
  toFun := fun a => tensor a b
  map_zero := tensor_zero_left b
  map_add := fun a a' => tensor_add_left a a' b
  map_neg := fun a => tensor_neg_left a b

def tensorRightHom {X Y : Type u} (a : Signed X) :
    GroupHom (signedGroup Y) (signedGroup (X × Y)) where
  toFun := tensor a
  map_zero := tensor_zero_right a
  map_add := tensor_add_right a
  map_neg := tensor_neg_right a

/-- Dagger acts componentwise on the universal algebraic tensor. -/
theorem signedDagger_tensor {X Y : Type u}
    (I : GeneratorDagger X) (J : GeneratorDagger Y)
    (a : Signed X) (b : Signed Y) :
    signedDagger (pairDagger I J) (tensor a b) =
      tensor (signedDagger I a) (signedDagger J b) := by
  have onLeftUnit : ∀ x : X,
      signedDagger (pairDagger I J) (tensor (signedUnit x) b) =
        tensor (signedDagger I (signedUnit x)) (signedDagger J b) := by
    intro x
    let lhs : GroupHom (signedGroup Y) (signedGroup (X × Y)) :=
      composeHom (signedDaggerHom (pairDagger I J)) (tensorRightHom (signedUnit x))
    let rhs : GroupHom (signedGroup Y) (signedGroup (X × Y)) :=
      composeHom (tensorRightHom (signedUnit (I.dagger x))) (signedDaggerHom J)
    have eq : lhs = rhs := by
      apply signedHom_ext_units
      intro y
      change signedDagger (pairDagger I J)
          (tensor (signedUnit x) (signedUnit y)) =
        tensor (signedUnit (I.dagger x))
          (signedDagger J (signedUnit y))
      rw [tensor_unit_unit, signedDagger_unit, signedDagger_unit,
        tensor_unit_unit]
      rfl
    have point := congrArg (fun k => k.toFun b) eq
    change signedDagger (pairDagger I J) (tensor (signedUnit x) b) =
      tensor (signedUnit (I.dagger x)) (signedDagger J b) at point
    rw [signedDagger_unit]
    exact point
  let lhs : GroupHom (signedGroup X) (signedGroup (X × Y)) :=
    composeHom (signedDaggerHom (pairDagger I J)) (tensorLeftHom b)
  let rhs : GroupHom (signedGroup X) (signedGroup (X × Y)) :=
    composeHom (tensorLeftHom (signedDagger J b)) (signedDaggerHom I)
  have eq : lhs = rhs := signedHom_ext_units lhs rhs onLeftUnit
  exact congrArg (fun k => k.toFun a) eq

/-! ## A concrete exact observer pairing -/

structure IVec2 where
  first : Int
  second : Int
  deriving DecidableEq

def vecZero : IVec2 := ⟨0, 0⟩
def vecAdd (u v : IVec2) : IVec2 := ⟨u.first + v.first, u.second + v.second⟩
def vecNeg (u : IVec2) : IVec2 := ⟨-u.first, -u.second⟩

abbrev ivec2Group : AbelianGroup where
  Carrier := IVec2
  zero := vecZero
  add := vecAdd
  zero_add := by intro x; cases x; simp [vecZero, vecAdd]
  add_zero := by intro x; cases x; simp [vecZero, vecAdd]
  add_assoc := by intro x y z; cases x; cases y; cases z; simp [vecAdd, Int.add_assoc]
  add_comm := by intro x y; cases x; cases y; simp [vecAdd, Int.add_comm]
  neg := vecNeg
  add_neg := by
    intro x
    cases x
    simp only [vecAdd, vecNeg, vecZero, IVec2.mk.injEq]
    constructor <;> omega
  neg_zero := by simp [vecNeg, vecZero]
  neg_add := by
    intro x y
    cases x
    cases y
    simp only [vecNeg, vecAdd, IVec2.mk.injEq]
    constructor <;> omega
  neg_neg := by intro x; cases x; simp [vecNeg]

def dot (u v : IVec2) : Int := u.first * v.first + u.second * v.second

theorem int_square_nonnegative (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
      change (0 : Int) ≤ Int.ofNat (n * n)
      exact Int.natCast_nonneg (n * n)
  | negSucc n =>
      change (0 : Int) ≤ Int.ofNat ((n + 1) * (n + 1))
      exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem dot_self_nonnegative (u : IVec2) : 0 ≤ dot u u :=
  Int.add_nonneg (int_square_nonnegative u.first) (int_square_nonnegative u.second)

theorem dot_self_eq_zero_iff (u : IVec2) : dot u u = 0 ↔ u = vecZero := by
  constructor
  · intro h
    have hfirst_nonneg := int_square_nonnegative u.first
    have hsecond_nonneg := int_square_nonnegative u.second
    have hfirst_sq : u.first * u.first = 0 := by
      dsimp [dot] at h
      omega
    have hsecond_sq : u.second * u.second = 0 := by
      dsimp [dot] at h
      omega
    have hfirst : u.first = 0 := (Int.mul_eq_zero.mp hfirst_sq).elim id id
    have hsecond : u.second = 0 := (Int.mul_eq_zero.mp hsecond_sq).elim id id
    cases u
    simp only [vecZero, IVec2.mk.injEq]
    exact ⟨hfirst, hsecond⟩
  · intro h
    rw [h]
    rfl

/-- A finite additive observation of the free signed carrier. -/
abbrev Observation (X : Type) := GroupHom (signedGroup X) ivec2Group

/-- The observer-induced Gram pairing. -/
def observerPairing {X : Type} (L : Observation X) (a b : Signed X) : Int :=
  dot (L.toFun a) (L.toFun b)

theorem observerPairing_symmetric {X : Type} (L : Observation X)
    (a b : Signed X) : observerPairing L a b = observerPairing L b a := by
  simp only [observerPairing, dot]
  rw [Int.mul_comm (L.toFun a).first (L.toFun b).first,
    Int.mul_comm (L.toFun a).second (L.toFun b).second]

theorem observerPairing_self_nonnegative {X : Type} (L : Observation X)
    (a : Signed X) : 0 ≤ observerPairing L a a :=
  dot_self_nonnegative (L.toFun a)

/-- Self-null vectors of the induced positive-semidefinite form are exactly
the differences invisible to the observer. -/
theorem observerPairing_self_zero_iff_kernel {X : Type} (L : Observation X)
    (a : Signed X) :
    observerPairing L a a = 0 ↔ L.toFun a = vecZero :=
  dot_self_eq_zero_iff (L.toFun a)

def signedSub {X : Type u} (a b : Signed X) : Signed X :=
  signedAdd a (signedNeg b)

theorem observed_sub_eq_zero_iff {X : Type} (L : Observation X)
    (a b : Signed X) : L.toFun (signedSub a b) = vecZero ↔ L.toFun a = L.toFun b := by
  change L.toFun (signedAdd a (signedNeg b)) = vecZero ↔ L.toFun a = L.toFun b
  rw [L.map_add, L.map_neg]
  cases ha : L.toFun a with
  | mk a₁ a₂ =>
    cases hb : L.toFun b with
    | mk b₁ b₂ =>
      simp only [vecAdd, vecNeg, vecZero, IVec2.mk.injEq]
      constructor
      · rintro ⟨h₁, h₂⟩
        constructor <;> omega
      · rintro ⟨h₁, h₂⟩
        constructor <;> omega

/-- Equal observer reports are exactly the differences in the Gram radical. -/
theorem same_observation_iff_null_difference {X : Type} (L : Observation X)
    (a b : Signed X) :
    L.toFun a = L.toFun b ↔
      observerPairing L (signedSub a b) (signedSub a b) = 0 := by
  rw [observerPairing_self_zero_iff_kernel, observed_sub_eq_zero_iff]

/-! ## Nonselection boundaries -/

/-- Rank one over the integers has no endomorphism squaring to minus one. -/
theorem no_rank_one_integer_complex_structure : ¬ ∃ j : Int, j * j = -1 := by
  rintro ⟨j, hj⟩
  have h := int_square_nonnegative j
  omega

/-- Positivity does not select a unique pairing even on one generator. -/
theorem positive_pairing_not_unique :
    (∀ x : Int, 0 ≤ x * x) ∧
    (∀ x : Int, 0 ≤ 2 * (x * x)) ∧
    (1 : Int) * 1 ≠ 2 * (1 * 1) := by
  refine ⟨int_square_nonnegative, ?_, by decide⟩
  intro x
  exact Int.mul_nonneg (by decide) (int_square_nonnegative x)

end WitnessedDifference.DaggerObserverPairing


```

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/src/WitnessedDifference/FiniteHermitianization.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/quantum_replay/src/WitnessedDifference/FiniteHermitianization.lean`
- sha256: `cb1614d31c3fe5c4924ddc1efd43e7ca48f10a0c60a4bd01d9ef792f70ae5b38`
- words: 8186

```lean
import WitnessedDifference.DaggerObserverPairing

/-!
# Finite rational Hermitianization from a supplied complex structure

The previous finite spine constructs signed additive carriers, an algebraic
tensor, a declared dagger and observer-induced positive forms. Those data do
not choose complex scalars. This file starts only after a rational carrier and
a checked endomorphism `J` with `J² = -I` have been supplied.

It constructs a self-contained constructive rational field `Rat` (`Q`) with
zero `Classical.choice`, the Gaussian-rational scalar action, and the Hermitian form

`h(x,y) = g(x,y) + i g(Jx,y)`

from a symmetric rational bilinear form for which `J` is skew-adjoint. It
proves conjugate symmetry, sesquilinearity, positivity on the diagonal, and
equality of the real and Hermitian radicals. A concrete rational plane proves
the hypotheses are inhabited. Reversing the orientation of `J` retains the
same positive real form but changes the Hermitian form, so positivity does not
select the complex orientation. Lean core only, zero Classical.choice.
-/

namespace WitnessedDifference.FiniteHermitianization

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

universe u

/-! ## Constructive rational field `Rat` (`0 Classical.choice`) -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hn : 0 ≤ -x := by omega
    have hp := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by int_ring
    rw [← heq]
    exact hp

theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  if hp : 0 < x then
    have h1 : 1 * 1 ≤ x * x := Int.mul_le_mul hp hp (by decide) (by omega)
    omega
  else
    have hn : 1 ≤ -x := by omega
    have h1 : 1 * 1 ≤ (-x) * (-x) := Int.mul_le_mul hn hn (by decide) (by omega)
    have heq : (-x) * (-x) = x * x := by int_ring
    omega

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  if hx : x = 0 then exact hx
  else
    have hp := int_sq_pos hx
    omega

theorem int_eq_of_pos_mul_eq {c x y : Int} (hc : 0 < c) (h : c * x = c * y) : x = y := by
  if hxy : x = y then exact hxy
  else if hgt : y < x then
    have hp : 1 * 1 ≤ c * (x - y) := Int.mul_le_mul hc (by omega) (by decide) (by omega)
    have hd : c * (x - y) = c * x - c * y := by int_ring
    omega
  else
    have hp : 1 * 1 ≤ c * (y - x) := Int.mul_le_mul hc (by omega) (by decide) (by omega)
    have hd : c * (y - x) = c * y - c * x := by int_ring
    omega

theorem int_le_of_pos_mul_le {c x y : Int} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  if hxy : x ≤ y then exact hxy
  else
    have hgt : 1 ≤ x - y := by omega
    have hp : 1 * 1 ≤ c * (x - y) := Int.mul_le_mul hc hgt (by decide) (by omega)
    have hd : c * (x - y) = c * x - c * y := by int_ring
    omega

theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  if ha : a = 0 then exact Or.inl ha
  else if hb : b = 0 then exact Or.inr hb
  else
    have ha2 := int_sq_pos ha
    have hb2 := int_sq_pos hb
    have hp : 1 * 1 ≤ (a * a) * (b * b) := Int.mul_le_mul ha2 hb2 (by decide) (by omega)
    have hsq : (a * a) * (b * b) = (a * b) * (a * b) := by int_ring
    rw [h] at hsq
    omega

structure RawRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RawRat

def equiv (a b : RawRat) : Prop := a.num * b.den = b.num * a.den

instance (a b : RawRat) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

theorem equiv_refl (a : RawRat) : equiv a a := rfl
theorem equiv_symm {a b : RawRat} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawRat} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  dsimp [equiv] at *
  apply int_eq_of_pos_mul_eq b.den_pos
  calc b.den * (a.num * c.den)
    _ = (a.num * b.den) * c.den := by int_ring
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := by int_ring
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = b.den * (c.num * a.den) := by int_ring

instance setoid : Setoid RawRat where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofInt (n : Int) : RawRat := ⟨n, 1, by decide⟩
def add (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def neg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : RawRat) : RawRat :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def mul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def inv (a : RawRat) : RawRat :=
  if h : a.num = 0 then ⟨0, 1, by decide⟩
  else ⟨a.num * a.den, a.num * a.num, int_sq_pos h⟩
def le (a b : RawRat) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : RawRat) : Prop := a.num * b.den < b.num * a.den

instance (a b : RawRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : RawRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem add_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (add a1 b1) (add a2 b2) := by
  dsimp [equiv, add] at *
  calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by int_ring

theorem neg_resp {a1 a2 : RawRat} (ha : equiv a1 a2) : equiv (neg a1) (neg a2) := by
  dsimp [equiv, neg] at *; int_ring

theorem sub_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (sub a1 b1) (sub a2 b2) := by
  dsimp [equiv, sub] at *
  calc (a1.num * b1.den - b1.num * a1.den) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.den * b2.den) - (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
    _ = (a2.num * a1.den) * (b1.den * b2.den) - (b2.num * b1.den) * (a1.den * a2.den) := by rw [ha, hb]
    _ = (a2.num * b2.den - b2.num * a2.den) * (a1.den * b1.den) := by int_ring

theorem mul_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (mul a1 b1) (mul a2 b2) := by
  dsimp [equiv, mul] at *
  calc (a1.num * b1.num) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.num * b2.den) := by int_ring
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by int_ring

theorem inv_resp {a b : RawRat} (h : equiv a b) : equiv (inv a) (inv b) := by
  dsimp [equiv] at h
  dsimp [inv]
  by_cases ha : a.num = 0
  · have hb : b.num = 0 := by
      have h1 : 0 * b.den = b.num * a.den := by rw [← ha, h]
      have h2 : a.den * b.num = a.den * 0 := by int_ring
      exact int_eq_of_pos_mul_eq a.den_pos h2
    rw [dif_pos ha, dif_pos hb]
    rfl
  · have hb : b.num ≠ 0 := by
      intro hb0
      have h1 : a.num * b.den = 0 * a.den := by rw [← hb0, ← h]
      have h2 : b.den * a.num = b.den * 0 := by int_ring
      exact ha (int_eq_of_pos_mul_eq b.den_pos h2)
    rw [dif_neg ha, dif_neg hb]
    dsimp [equiv]
    calc (a.num * a.den) * (b.num * b.num)
      _ = a.num * b.num * (b.num * a.den) := by int_ring
      _ = a.num * b.num * (a.num * b.den) := by rw [← h]
      _ = (b.num * b.den) * (a.num * a.num) := by int_ring

theorem le_iff {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  dsimp [equiv, le] at *
  constructor
  · intro h
    apply int_le_of_pos_mul_le (Int.mul_pos a1.den_pos b1.den_pos)
    have hpos : 0 ≤ a2.den * b2.den := Int.le_of_lt (Int.mul_pos a2.den_pos b2.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a1.den * b1.den) * (a2.num * b2.den) = (a1.num * b1.den) * (a2.den * b2.den) := by
      calc (a1.den * b1.den) * (a2.num * b2.den)
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by int_ring
        _ = (a1.num * a2.den) * (b1.den * b2.den) := by rw [← ha]
        _ = (a1.num * b1.den) * (a2.den * b2.den) := by int_ring
    have hR : (a1.den * b1.den) * (b2.num * a2.den) = (b1.num * a1.den) * (a2.den * b2.den) := by
      calc (a1.den * b1.den) * (b2.num * a2.den)
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by int_ring
        _ = (b1.num * b2.den) * (a1.den * a2.den) := by rw [← hb]
        _ = (b1.num * a1.den) * (a2.den * b2.den) := by int_ring
    omega
  · intro h
    apply int_le_of_pos_mul_le (Int.mul_pos a2.den_pos b2.den_pos)
    have hpos : 0 ≤ a1.den * b1.den := Int.le_of_lt (Int.mul_pos a1.den_pos b1.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a2.den * b2.den) * (a1.num * b1.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a2.den * b2.den) * (a1.num * b1.den)
        _ = (a1.num * a2.den) * (b1.den * b2.den) := by int_ring
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := by int_ring
    have hR : (a2.den * b2.den) * (b1.num * a1.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (a2.den * b2.den) * (b1.num * a1.den)
        _ = (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by int_ring
    omega

theorem lt_iff {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    lt a1 b1 ↔ lt a2 b2 := by
  have hle1 := (le_iff hb ha).mp
  have hle2 := (le_iff hb ha).mpr
  dsimp [lt, le] at hle1 hle2 ⊢
  constructor
  · intro h
    if h2 : b2.num * a2.den ≤ a2.num * b2.den then
      have h1 := hle2 h2
      omega
    else
      omega
  · intro h
    if h1 : b1.num * a1.den ≤ a1.num * b1.den then
      have h2 := hle1 h1
      omega
    else
      omega

end RawRat

abbrev Q := Quotient RawRat.setoid
notation (priority := high) "Rat" => Q

namespace Q

abbrev mk (a : RawRat) : Q := Quotient.mk RawRat.setoid a
def ofInt (n : Int) : Q := mk (RawRat.ofInt n)
instance (n : Nat) : OfNat Q n := ⟨ofInt (Int.ofNat n)⟩
instance : Coe Int Q := ⟨ofInt⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.add a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_resp ha hb))
def neg : Q → Q :=
  Quotient.lift (fun a => mk (RawRat.neg a)) (fun _ _ ha => Quotient.sound (RawRat.neg_resp ha))
def sub : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.sub a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.sub_resp ha hb))
def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.mul a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.mul_resp ha hb))
def inv : Q → Q :=
  Quotient.lift (fun a => mk (RawRat.inv a)) (fun _ _ ha => Quotient.sound (RawRat.inv_resp ha))
def div (a b : Q) : Q := mul a (inv b)
def le : Q → Q → Prop :=
  Quotient.lift₂ RawRat.le (fun _ _ _ _ ha hb => propext (RawRat.le_iff ha hb))
def lt : Q → Q → Prop :=
  Quotient.lift₂ RawRat.lt (fun _ _ _ _ ha hb => propext (RawRat.lt_iff ha hb))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Inv Q := ⟨inv⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

instance : DecidableEq Q :=
  fun q1 q2 => Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    if h : RawRat.equiv a b then isTrue (Quotient.sound h)
    else isFalse (fun heq => h (Quotient.exact heq))

instance (q1 q2 : Q) : Decidable (q1 ≤ q2) :=
  Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    inferInstanceAs (Decidable (RawRat.le a b))

instance (q1 q2 : Q) : Decidable (q1 < q2) :=
  Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    inferInstanceAs (Decidable (RawRat.lt a b))

theorem mk_add (a b : RawRat) : mk a + mk b = mk (RawRat.add a b) := rfl
theorem mk_sub (a b : RawRat) : mk a - mk b = mk (RawRat.sub a b) := rfl
theorem mk_mul (a b : RawRat) : mk a * mk b = mk (RawRat.mul a b) := rfl
theorem mk_neg (a : RawRat) : -mk a = mk (RawRat.neg a) := rfl
theorem mk_inv (a : RawRat) : (mk a)⁻¹ = mk (RawRat.inv a) := rfl
theorem mk_div (a b : RawRat) : mk a / mk b = mk (RawRat.mul a (RawRat.inv b)) := rfl
theorem mk_ofNat (n : Nat) : (OfNat.ofNat n : Q) = mk (RawRat.ofInt (Int.ofNat n)) := rfl
theorem mk_le (a b : RawRat) : (mk a ≤ mk b) ↔ RawRat.le a b := Iff.rfl
theorem mk_lt (a b : RawRat) : (mk a < mk b) ↔ RawRat.lt a b := Iff.rfl

macro "raw_law" : tactic =>
  `(tactic| (
    simp only [Q.mk_add, Q.mk_sub, Q.mk_mul, Q.mk_neg, Q.mk_ofNat, Q.ofInt]
    apply Quotient.sound
    change RawRat.equiv _ _
    dsimp [RawRat.equiv, RawRat.add, RawRat.sub, RawRat.mul, RawRat.neg, RawRat.ofInt]
    int_ring))

theorem add_comm (a b : Q) : a + b = b + a := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem add_left_comm (a b c : Q) : a + (b + c) = b + (a + c) := by rw [← add_assoc, add_comm a b, add_assoc]
theorem add_zero (a : Q) : a + 0 = a := by induction a using Quotient.ind; raw_law
theorem zero_add (a : Q) : 0 + a = a := by induction a using Quotient.ind; raw_law
theorem add_neg_cancel (a : Q) : a + -a = 0 := by induction a using Quotient.ind; raw_law
theorem neg_add_cancel (a : Q) : -a + a = 0 := by induction a using Quotient.ind; raw_law
theorem add_neg_cancel_left (a b : Q) : a + (-a + b) = b := by rw [← add_assoc, add_neg_cancel, zero_add]
theorem neg_add_cancel_left (a b : Q) : -a + (a + b) = b := by rw [← add_assoc, neg_add_cancel, zero_add]
theorem cancel_1 (a b : Q) : a + (b + -a) = b := by rw [add_left_comm, add_neg_cancel, add_zero]
theorem cancel_1b (a b c : Q) : a + (b + (-a + c)) = b + c := by rw [add_left_comm, add_neg_cancel_left]
theorem cancel_2 (a b c : Q) : a + (b + (c + -a)) = b + c := by rw [add_left_comm, cancel_1]
theorem cancel_2b (a b c d : Q) : a + (b + (c + (-a + d))) = b + (c + d) := by rw [add_left_comm, cancel_1b]
theorem cancel_3 (a b c d : Q) : a + (b + (c + (d + -a))) = b + (c + d) := by rw [add_left_comm, cancel_2]
theorem cancel_3b (a b c d e : Q) : a + (b + (c + (d + (-a + e)))) = b + (c + (d + e)) := by rw [add_left_comm, cancel_2b]
theorem cancel_4 (a b c d e : Q) : a + (b + (c + (d + (e + -a)))) = b + (c + (d + e)) := by rw [add_left_comm, cancel_3]
theorem cancel_4b (a b c d e f : Q) : a + (b + (c + (d + (e + (-a + f))))) = b + (c + (d + (e + f))) := by rw [add_left_comm, cancel_3b]
theorem cancel_5 (a b c d e f : Q) : a + (b + (c + (d + (e + (f + -a))))) = b + (c + (d + (e + f))) := by rw [add_left_comm, cancel_4]
theorem cancel_5b (a b c d e f g : Q) : a + (b + (c + (d + (e + (f + (-a + g)))))) = b + (c + (d + (e + (f + g)))) := by rw [add_left_comm, cancel_4b]
theorem cancel_6 (a b c d e f g : Q) : a + (b + (c + (d + (e + (f + (g + -a)))))) = b + (c + (d + (e + (f + g)))) := by rw [add_left_comm, cancel_5]
theorem cancel_6b (a b c d e f g h : Q) : a + (b + (c + (d + (e + (f + (g + (-a + h))))))) = b + (c + (d + (e + (f + (g + h))))) := by rw [add_left_comm, cancel_5b]
theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem neg_neg (a : Q) : - -a = a := by induction a using Quotient.ind; raw_law
theorem neg_zero : -(0 : Q) = 0 := rfl
theorem neg_add (a b : Q) : -(a + b) = -a + -b := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem mul_comm (a b : Q) : a * b = b * a := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_left_comm (a b c : Q) : a * (b * c) = b * (a * c) := by rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem one_mul (a : Q) : 1 * a = a := by induction a using Quotient.ind; raw_law
theorem mul_one (a : Q) : a * 1 = a := by induction a using Quotient.ind; raw_law
theorem zero_mul (a : Q) : 0 * a = 0 := by induction a using Quotient.ind; raw_law
theorem mul_zero (a : Q) : a * 0 = 0 := by induction a using Quotient.ind; raw_law
theorem mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_neg (a b : Q) : a * -b = -(a * b) := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem neg_mul (a b : Q) : -a * b = -(a * b) := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem two_mul (a : Q) : 2 * a = a + a := by
  have h2 : (2 : Q) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]
theorem mul_two (a : Q) : a * 2 = a + a := by rw [mul_comm, two_mul]

theorem mk_eq_zero_iff (a : RawRat) : mk a = 0 ↔ a.num = 0 := by
  constructor
  · intro h
    have heq := Quotient.exact h
    change a.num * 1 = 0 * a.den at heq
    have hd := a.den_pos
    omega
  · intro h
    apply Quotient.sound
    change a.num * 1 = 0 * a.den
    rw [h]
    int_ring

theorem eq_of_sub_eq_zero {a b : Q} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem sub_self (a : Q) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem div_def (a b : Q) : a / b = a * b⁻¹ := rfl

theorem mul_inv_cancel (a : Q) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  induction a using Quotient.ind with
  | _ a =>
    have hnum : a.num ≠ 0 := fun h0 => ha ((mk_eq_zero_iff a).mpr h0)
    apply Quotient.sound
    change (RawRat.mul a (RawRat.inv a)).num * 1 = 1 * (RawRat.mul a (RawRat.inv a)).den
    dsimp [RawRat.mul, RawRat.inv]
    rw [dif_neg hnum]
    dsimp
    int_ring

theorem inv_mul_cancel (a : Q) (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel b hb, mul_one]

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, div_mul_cancel hb]

theorem div_self {a : Q} (ha : a ≠ 0) : a / a = 1 :=
  mul_inv_cancel a ha

theorem inv_zero : (0 : Q)⁻¹ = 0 := rfl

theorem inv_mul_rev (a b : Q) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      change RawRat.equiv (RawRat.inv (RawRat.mul a b)) (RawRat.mul (RawRat.inv b) (RawRat.inv a))
      dsimp [RawRat.inv, RawRat.mul]
      by_cases ha : a.num = 0
      · have hab : a.num * b.num = 0 := by rw [ha, Int.zero_mul]
        rw [dif_pos hab, dif_pos ha]
        dsimp [RawRat.equiv]
        int_ring
      · by_cases hb : b.num = 0
        · have hab : a.num * b.num = 0 := by rw [hb, Int.mul_zero]
          rw [dif_pos hab, dif_pos hb]
          dsimp [RawRat.equiv]
          int_ring
        · have hab : a.num * b.num ≠ 0 := fun h =>
            (int_mul_eq_zero h).elim ha hb
          rw [dif_neg hab, dif_neg hb, dif_neg ha]
          dsimp [RawRat.equiv]
          int_ring

theorem mul_eq_zero {a b : Q} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change (mk (RawRat.mul a b) = 0) ↔ (mk a = 0 ∨ mk b = 0)
      rw [mk_eq_zero_iff, mk_eq_zero_iff, mk_eq_zero_iff]
      dsimp [RawRat.mul]
      constructor
      · exact int_mul_eq_zero
      · rintro (h | h)
        · rw [h, Int.zero_mul]
        · rw [h, Int.mul_zero]

theorem mul_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den ≤ a.num * 1 at ha
      change 0 * b.den ≤ b.num * 1 at hb
      change 0 * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * 1
      have had := a.den_pos
      have hbd := b.den_pos
      have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg (by omega) (Int.le_of_lt hbd)
      have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (Int.le_of_lt had)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den ≤ a.num * 1 at ha
      change 0 * b.den ≤ b.num * 1 at hb
      change 0 * (a.den * b.den) ≤ (a.num * b.num) * 1
      have h1 : 0 ≤ a.num * b.num := Int.mul_nonneg (by omega) (by omega)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den < a.num * 1 at ha
      change 0 * b.den < b.num * 1 at hb
      change 0 * (a.den * b.den) < (a.num * b.num) * 1
      have h1 : 0 < a.num * b.num := Int.mul_pos (by omega) (by omega)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem inv_pos {a : Q} : 0 < a⁻¹ ↔ 0 < a := by
  induction a using Quotient.ind with
  | _ a =>
    change (0 * (RawRat.inv a).den < (RawRat.inv a).num * 1) ↔ (0 * a.den < a.num * 1)
    dsimp [RawRat.inv]
    by_cases ha : a.num = 0
    · rw [dif_pos ha]
      dsimp
      have h0 : 0 * a.den = 0 := Int.zero_mul _
      constructor <;> intro h <;> omega
    · rw [dif_neg ha]
      dsimp
      have hd := a.den_pos
      have h0L : 0 * (a.num * a.num) = 0 := Int.zero_mul _
      have h0R : 0 * a.den = 0 := Int.zero_mul _
      constructor
      · intro h
        if hp : 0 < a.num then omega
        else
          have hn : a.num ≤ 0 := by omega
          have hm : a.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hn (Int.le_of_lt hd)
          omega
      · intro h
        have hp : 0 < a.num * a.den := Int.mul_pos (by omega) hd
        omega

theorem pos_of_nonneg_of_ne_zero {a : Q} (hge : 0 ≤ a) (hne : a ≠ 0) : 0 < a := by
  induction a using Quotient.ind with
  | _ a =>
    have hnum : a.num ≠ 0 := fun h0 => hne ((mk_eq_zero_iff a).mpr h0)
    change 0 * a.den ≤ a.num * 1 at hge
    change 0 * a.den < a.num * 1
    have h0 : 0 * a.den = 0 := Int.zero_mul _
    omega

theorem ne_of_gt {a b : Q} (h : b < a) : a ≠ b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change b.num * a.den < a.num * b.den at h
      intro heq
      have he := Quotient.exact heq
      change a.num * b.den = b.num * a.den at he
      omega

theorem le_of_mul_le_mul_left {a b c : Q} (h : a * b ≤ a * c) (ha : 0 < a) : b ≤ c := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        change 0 * a.den < a.num * 1 at ha
        change (a.num * b.num) * (a.den * c.den) ≤ (a.num * c.num) * (a.den * b.den) at h
        change b.num * c.den ≤ c.num * b.den
        have h0 : 0 * a.den = 0 := Int.zero_mul _
        have hapos : 0 < a.num * a.den := Int.mul_pos (by omega) a.den_pos
        apply int_le_of_pos_mul_le hapos
        have hL : (a.num * a.den) * (b.num * c.den) = (a.num * b.num) * (a.den * c.den) := by int_ring
        have hR : (a.num * a.den) * (c.num * b.den) = (a.num * c.num) * (a.den * b.den) := by int_ring
        omega

theorem le_of_mul_le_mul_right {a b c : Q} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact le_of_mul_le_mul_left h hc

theorem le_iff_sub_nonneg (a b : Q) : a ≤ b ↔ 0 ≤ b - a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change (a.num * b.den ≤ b.num * a.den) ↔ (0 * (b.den * a.den) ≤ (b.num * a.den - a.num * b.den) * 1)
      have h0 : 0 * (b.den * a.den) = 0 := Int.zero_mul _
      constructor <;> intro h <;> omega

theorem div_mul_div (a b c d : Q) : (a / b) * (c / d) = (a * c) / (b * d) := by
  simp only [div_def, inv_mul_rev, mul_assoc, mul_comm, mul_left_comm]

theorem add_div (a b c : Q) : a / c + b / c = (a + b) / c := by
  simp only [div_def, add_mul]

theorem sub_div (a b c : Q) : a / c - b / c = (a - b) / c := by
  simp only [div_def, sub_mul]

theorem neg_div (a b : Q) : (-a) / b = -(a / b) := by
  simp only [div_def, neg_mul]

theorem zero_div (a : Q) : 0 / a = 0 := by
  simp only [div_def, zero_mul]

theorem div_one (a : Q) : a / 1 = a := by
  have h1 : (1 : Q)⁻¹ = 1 := rfl
  rw [div_def, h1, mul_one]

theorem div_eq_iff {a b c : Q} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h
    rw [← h, div_mul_cancel hb]
  · intro h
    rw [h, div_def, mul_assoc, mul_inv_cancel b hb, mul_one]

theorem eq_div_iff {a b c : Q} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h
    rw [h, div_mul_cancel hc]
  · intro h
    exact ((div_eq_iff hc).mpr h.symm).symm

end Q

macro "rat_ring" : tactic =>
  `(tactic| simp only [
    Q.sub_eq_add_neg, Q.two_mul, Q.mul_two,
    Q.mul_add, Q.add_mul, Q.mul_sub, Q.sub_mul,
    Q.mul_neg, Q.neg_mul,
    Q.neg_add, Q.neg_neg, Q.neg_zero,
    Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero,
    Q.add_zero, Q.zero_add,
    Q.mul_assoc, Q.mul_comm, Q.mul_left_comm,
    Q.add_assoc, Q.add_comm, Q.add_left_comm,
    Q.add_neg_cancel, Q.neg_add_cancel,
    Q.add_neg_cancel_left, Q.neg_add_cancel_left,
    Q.cancel_1, Q.cancel_1b, Q.cancel_2, Q.cancel_2b,
    Q.cancel_3, Q.cancel_3b, Q.cancel_4, Q.cancel_4b,
    Q.cancel_5, Q.cancel_5b, Q.cancel_6, Q.cancel_6b])

/-! ## Exact Gaussian-rational scalars -/

/-- A self-contained presentation of `ℚ(i)`. -/
structure GaussianRat where
  re : Rat
  im : Rat
  deriving DecidableEq

theorem gaussian_ext {z w : GaussianRat} (hre : z.re = w.re)
    (him : z.im = w.im) : z = w := by
  cases z
  cases w
  simp only [GaussianRat.mk.injEq] at hre him ⊢
  exact ⟨hre, him⟩

def gzero : GaussianRat := ⟨0, 0⟩
def gone : GaussianRat := ⟨1, 0⟩
def gi : GaussianRat := ⟨0, 1⟩
def gadd (z w : GaussianRat) : GaussianRat := ⟨z.re + w.re, z.im + w.im⟩
def gneg (z : GaussianRat) : GaussianRat := ⟨-z.re, -z.im⟩
def gmul (z w : GaussianRat) : GaussianRat :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def gconj (z : GaussianRat) : GaussianRat := ⟨z.re, -z.im⟩
def gnorm (z : GaussianRat) : Rat := z.re * z.re + z.im * z.im

theorem gmul_assoc (x y z : GaussianRat) :
    gmul (gmul x y) z = gmul x (gmul y z) := by
  cases x
  cases y
  cases z
  apply gaussian_ext <;> simp only [gmul] <;> rat_ring

theorem gone_mul (z : GaussianRat) : gmul gone z = z := by
  cases z
  apply gaussian_ext <;> simp only [gmul, gone] <;> rat_ring

theorem gmul_one (z : GaussianRat) : gmul z gone = z := by
  cases z
  apply gaussian_ext <;> simp only [gmul, gone] <;> rat_ring

theorem gi_square : gmul gi gi = gneg gone := by
  decide

theorem gconj_involutive (z : GaussianRat) : gconj (gconj z) = z := by
  cases z
  apply gaussian_ext <;> simp only [gconj] <;> try rat_ring

theorem gconj_mul (z w : GaussianRat) :
    gconj (gmul z w) = gmul (gconj z) (gconj w) := by
  cases z
  cases w
  apply gaussian_ext <;> simp only [gconj, gmul] <;> rat_ring

theorem rat_square_nonnegative (x : Rat) : 0 ≤ x * x := by
  induction x using Quotient.ind with
  | _ a =>
    change 0 * (a.den * a.den) ≤ (a.num * a.num) * 1
    have h := int_sq_nonneg a.num
    have h0 : 0 * (a.den * a.den) = 0 := Int.zero_mul _
    omega

theorem rat_two_squares_zero (x y : Rat) (h : x * x + y * y = 0) :
    x = 0 ∧ y = 0 := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      change Q.mk (RawRat.add (RawRat.mul a a) (RawRat.mul b b)) = 0 at h
      change Q.mk a = 0 ∧ Q.mk b = 0
      rw [Q.mk_eq_zero_iff] at h
      rw [Q.mk_eq_zero_iff, Q.mk_eq_zero_iff]
      dsimp [RawRat.add, RawRat.mul] at h
      have h1 : 0 ≤ (a.num * a.num) * (b.den * b.den) :=
        Int.mul_nonneg (int_sq_nonneg a.num) (int_sq_nonneg b.den)
      have h2 : 0 ≤ (b.num * b.num) * (a.den * a.den) :=
        Int.mul_nonneg (int_sq_nonneg b.num) (int_sq_nonneg a.den)
      have ha0 : (a.num * a.num) * (b.den * b.den) = 0 := by omega
      have hb0 : (b.num * b.num) * (a.den * a.den) = 0 := by omega
      have hbpos := b.den_pos
      have hapos := a.den_pos
      have hbd : b.den * b.den ≠ 0 := by have := int_sq_pos (by omega : b.den ≠ 0); omega
      have had : a.den * a.den ≠ 0 := by have := int_sq_pos (by omega : a.den ≠ 0); omega
      have han : a.num * a.num = 0 := (int_mul_eq_zero ha0).resolve_right hbd
      have hbn : b.num * b.num = 0 := (int_mul_eq_zero hb0).resolve_right had
      exact ⟨int_sq_eq_zero han, int_sq_eq_zero hbn⟩

theorem gnorm_nonnegative (z : GaussianRat) : 0 ≤ gnorm z :=
  Q.add_nonneg (rat_square_nonnegative z.re) (rat_square_nonnegative z.im)

theorem gnorm_eq_zero_iff (z : GaussianRat) : gnorm z = 0 ↔ z = gzero := by
  constructor
  · intro h
    rcases rat_two_squares_zero z.re z.im h with ⟨hre, him⟩
    cases z
    simp only [gzero, GaussianRat.mk.injEq]
    exact ⟨hre, him⟩
  · intro h
    rw [h]
    rfl

theorem gnorm_mul (z w : GaussianRat) :
    gnorm (gmul z w) = gnorm z * gnorm w := by
  rcases z with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  simp only [gnorm, gmul]
  rat_ring

/-! ## A supplied rational complex structure -/

abbrev QVec (ι : Type u) := ι → Rat

def vzero {ι : Type u} : QVec ι := fun _ => 0
def vadd {ι : Type u} (x y : QVec ι) : QVec ι := fun i => x i + y i
def vneg {ι : Type u} (x : QVec ι) : QVec ι := fun i => -x i
def vsmul {ι : Type u} (r : Rat) (x : QVec ι) : QVec ι := fun i => r * x i

/-- The extra datum needed to pass from a rational carrier to a complex one. -/
structure ComplexStructure (ι : Type u) where
  J : QVec ι → QVec ι
  map_add : ∀ x y, J (vadd x y) = vadd (J x) (J y)
  map_smul : ∀ r x, J (vsmul r x) = vsmul r (J x)
  square : ∀ x, J (J x) = vneg x

/-- Scalar multiplication by `a+ib` is `aI+bJ`. -/
def complexSmul {ι : Type u} (C : ComplexStructure ι)
    (z : GaussianRat) (x : QVec ι) : QVec ι :=
  vadd (vsmul z.re x) (vsmul z.im (C.J x))

theorem complexSmul_one {ι : Type u} (C : ComplexStructure ι) (x : QVec ι) :
    complexSmul C gone x = x := by
  funext i
  simp only [complexSmul, gone, vadd, vsmul]
  rat_ring

theorem complexSmul_i {ι : Type u} (C : ComplexStructure ι) (x : QVec ι) :
    complexSmul C gi x = C.J x := by
  funext i
  simp only [complexSmul, gi, vadd, vsmul]
  rat_ring

theorem complexSmul_add_scalar {ι : Type u} (C : ComplexStructure ι)
    (z w : GaussianRat) (x : QVec ι) :
    complexSmul C (gadd z w) x =
      vadd (complexSmul C z x) (complexSmul C w x) := by
  funext i
  simp only [complexSmul, gadd, vadd, vsmul]
  rat_ring

theorem complexSmul_add_vector {ι : Type u} (C : ComplexStructure ι)
    (z : GaussianRat) (x y : QVec ι) :
    complexSmul C z (vadd x y) =
      vadd (complexSmul C z x) (complexSmul C z y) := by
  rw [complexSmul, C.map_add]
  funext i
  simp only [complexSmul, vadd, vsmul]
  rat_ring

theorem complexSmul_mul {ι : Type u} (C : ComplexStructure ι)
    (z w : GaussianRat) (x : QVec ι) :
    complexSmul C (gmul z w) x =
      complexSmul C z (complexSmul C w x) := by
  simp only [complexSmul]
  rw [C.map_add, C.map_smul, C.map_smul, C.square]
  funext i
  simp only [gmul, complexSmul, vadd, vsmul, vneg]
  rat_ring

/-! ## Compatible real forms and Hermitianization -/

/-- A positive-semidefinite real rational form compatible with `J`. -/
structure CompatibleForm {ι : Type u} (C : ComplexStructure ι) where
  form : QVec ι → QVec ι → Rat
  add_left : ∀ x y z, form (vadd x y) z = form x z + form y z
  smul_left : ∀ r x y, form (vsmul r x) y = r * form x y
  symmetric : ∀ x y, form x y = form y x
  J_skew : ∀ x y, form (C.J x) y = -form x (C.J y)
  nonnegative : ∀ x, 0 ≤ form x x

theorem form_add_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y z : QVec ι) :
    F.form x (vadd y z) = F.form x y + F.form x z := by
  calc
    F.form x (vadd y z) = F.form (vadd y z) x := F.symmetric _ _
    _ = F.form y x + F.form z x := F.add_left _ _ _
    _ = F.form x y + F.form x z := by rw [F.symmetric y x, F.symmetric z x]

theorem form_smul_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (r : Rat) (x y : QVec ι) :
    F.form x (vsmul r y) = r * F.form x y := by
  calc
    F.form x (vsmul r y) = F.form (vsmul r y) x := F.symmetric _ _
    _ = r * F.form y x := F.smul_left _ _ _
    _ = r * F.form x y := by rw [F.symmetric y x]

theorem form_neg_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form (vneg x) y = -F.form x y := by
  have hv : vneg x = vsmul (-1) x := by
    funext i
    simp only [vneg, vsmul]
    rat_ring
  rw [hv, F.smul_left]
  rat_ring

theorem form_neg_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form x (vneg y) = -F.form x y := by
  have hv : vneg y = vsmul (-1) y := by
    funext i
    simp only [vneg, vsmul]
    rat_ring
  rw [hv, form_smul_right]
  rat_ring

/-- Skew-adjointness plus `J²=-I` makes `J` an isometry. -/
theorem form_J_isometry {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form (C.J x) (C.J y) = F.form x y := by
  rw [F.J_skew, C.square, form_neg_right]
  rat_ring

/-- The Hermitian form with real part `g` and imaginary part `g(J-, -)`. -/
def hermitian {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) : GaussianRat :=
  ⟨F.form x y, F.form (C.J x) y⟩

theorem hermitian_conjugate_symmetry {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    hermitian F y x = gconj (hermitian F x y) := by
  apply gaussian_ext
  · exact F.symmetric y x
  · simp only [hermitian, gconj]
    rw [F.J_skew y x, F.symmetric y (C.J x)]

theorem hermitian_add_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y z : QVec ι) :
    hermitian F (vadd x y) z = gadd (hermitian F x z) (hermitian F y z) := by
  apply gaussian_ext
  · exact F.add_left x y z
  · simp only [hermitian, gadd]
    rw [C.map_add, F.add_left]

theorem hermitian_add_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y z : QVec ι) :
    hermitian F x (vadd y z) = gadd (hermitian F x y) (hermitian F x z) := by
  apply gaussian_ext
  · exact form_add_right F x y z
  · exact form_add_right F (C.J x) y z

/-- The first slot is conjugate linear. -/
theorem hermitian_smul_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (z : GaussianRat) (x y : QVec ι) :
    hermitian F (complexSmul C z x) y =
      gmul (gconj z) (hermitian F x y) := by
  apply gaussian_ext
  · simp only [hermitian, complexSmul, gmul, gconj]
    rw [F.add_left, F.smul_left, F.smul_left]
    rat_ring
  · simp only [hermitian, complexSmul, gmul, gconj]
    rw [C.map_add, C.map_smul, C.map_smul, C.square,
      F.add_left, F.smul_left, F.smul_left, form_neg_left]
    rat_ring

/-- The second slot is linear. -/
theorem hermitian_smul_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (z : GaussianRat) (x y : QVec ι) :
    hermitian F x (complexSmul C z y) =
      gmul z (hermitian F x y) := by
  apply gaussian_ext
  · simp only [hermitian, complexSmul, gmul]
    have hright : F.form x (C.J y) = -F.form (C.J x) y := by
      have hs := F.J_skew x y
      have h1 : -F.form (C.J x) y = - -F.form x (C.J y) := congrArg Neg.neg hs
      rw [Q.neg_neg] at h1
      exact h1.symm
    rw [form_add_right, form_smul_right, form_smul_right, hright]
    rat_ring
  · simp only [hermitian, complexSmul, gmul]
    rw [form_add_right, form_smul_right, form_smul_right, form_J_isometry]

theorem hermitian_self_im_zero {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : (hermitian F x x).im = 0 := by
  simp only [hermitian]
  have hs := F.J_skew x x
  have hsym := F.symmetric (C.J x) x
  rw [hsym] at hs
  have h2 : 2 * F.form x (C.J x) = 0 := by
    calc 2 * F.form x (C.J x)
      _ = F.form x (C.J x) + F.form x (C.J x) := Q.two_mul _
      _ = F.form x (C.J x) + -F.form x (C.J x) := by rw [← hs]
      _ = 0 := Q.add_neg_cancel _
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have h0 := (Q.mul_eq_zero.mp h2).resolve_left h2ne
  rw [hsym, h0]

theorem hermitian_self {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) :
    hermitian F x x = ⟨F.form x x, 0⟩ := by
  apply gaussian_ext
  · rfl
  · exact hermitian_self_im_zero F x

theorem hermitian_self_nonnegative {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) :
    0 ≤ (hermitian F x x).re := F.nonnegative x

theorem hermitian_self_zero_iff_form_self_zero {ι : Type u}
    {C : ComplexStructure ι} (F : CompatibleForm C) (x : QVec ι) :
    hermitian F x x = gzero ↔ F.form x x = 0 := by
  rw [hermitian_self]
  constructor
  · intro h
    exact congrArg GaussianRat.re h
  · intro h
    simp [gzero, h]

def FormRadical {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : Prop :=
  ∀ y, F.form x y = 0

def HermitianRadical {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : Prop :=
  ∀ y, hermitian F x y = gzero

/-- Hermitianization changes scalars but does not change the radical. -/
theorem hermitian_radical_iff_form_radical {ι : Type u}
    {C : ComplexStructure ι} (F : CompatibleForm C) (x : QVec ι) :
    HermitianRadical F x ↔ FormRadical F x := by
  constructor
  · intro h y
    exact congrArg GaussianRat.re (h y)
  · intro h y
    apply gaussian_ext
    · exact h y
    · simp only [hermitian, gzero]
      rw [F.J_skew, h (C.J y), Q.neg_zero]

/-! ## A constructive finite model and the orientation counterexample -/

abbrev Plane := QVec Bool

def planeJ (x : Plane) (i : Bool) : Rat :=
  match i with
  | false => -x true
  | true => x false

def oppositePlaneJ (x : Plane) (i : Bool) : Rat :=
  match i with
  | false => x true
  | true => -x false

def planeComplex : ComplexStructure Bool where
  J := planeJ
  map_add := by
    intro x y
    funext i
    cases i <;> (dsimp [planeJ, vadd]; try rat_ring)
  map_smul := by
    intro r x
    funext i
    cases i <;> (dsimp [planeJ, vsmul]; try rat_ring)
  square := by
    intro x
    funext i
    cases i <;> (dsimp [planeJ, vneg]; try rat_ring)

def oppositePlaneComplex : ComplexStructure Bool where
  J := oppositePlaneJ
  map_add := by
    intro x y
    funext i
    cases i <;> (dsimp [oppositePlaneJ, vadd]; try rat_ring)
  map_smul := by
    intro r x
    funext i
    cases i <;> (dsimp [oppositePlaneJ, vsmul]; try rat_ring)
  square := by
    intro x
    funext i
    cases i <;> (dsimp [oppositePlaneJ, vneg]; try rat_ring)

def planeForm (x y : Plane) : Rat :=
  x false * y false + x true * y true

def planeCompatible : CompatibleForm planeComplex where
  form := planeForm
  add_left := by
    intro x y z
    simp only [planeForm, vadd]
    rat_ring
  smul_left := by
    intro r x y
    simp only [planeForm, vsmul]
    rat_ring
  symmetric := by
    intro x y
    simp only [planeForm]
    rat_ring
  J_skew := by
    intro x y
    dsimp [planeForm, planeComplex, planeJ]
    rat_ring
  nonnegative := by
    intro x
    exact Q.add_nonneg (rat_square_nonnegative (x false))
      (rat_square_nonnegative (x true))

def oppositePlaneCompatible : CompatibleForm oppositePlaneComplex where
  form := planeForm
  add_left := planeCompatible.add_left
  smul_left := planeCompatible.smul_left
  symmetric := planeCompatible.symmetric
  J_skew := by
    intro x y
    dsimp [planeForm, oppositePlaneComplex, oppositePlaneJ]
    rat_ring
  nonnegative := planeCompatible.nonnegative

theorem plane_form_zero_iff_vector_zero (x : Plane) :
    planeForm x x = 0 ↔ x = vzero := by
  constructor
  · intro h
    rcases rat_two_squares_zero (x false) (x true) h with ⟨hfalse, htrue⟩
    funext i
    cases i <;> simp [vzero, hfalse, htrue]
  · intro h
    rw [h]
    rfl

def planeToGaussian (x : Plane) : GaussianRat := ⟨x false, x true⟩

theorem plane_complex_action_is_multiplication (z : GaussianRat) (x : Plane) :
    planeToGaussian (complexSmul planeComplex z x) =
      gmul z (planeToGaussian x) := by
  apply gaussian_ext <;>
    (dsimp [planeToGaussian, complexSmul, planeComplex, planeJ, gmul, vadd, vsmul]; try rat_ring)

theorem plane_hermitian_is_standard (x y : Plane) :
    hermitian planeCompatible x y =
      gmul (gconj (planeToGaussian x)) (planeToGaussian y) := by
  apply gaussian_ext <;>
    (dsimp [hermitian, planeCompatible, planeForm, gmul, gconj, planeToGaussian, planeComplex, planeJ]; try rat_ring)

def realBasis : Plane
  | false => 1
  | true => 0

def imaginaryBasis : Plane
  | false => 0
  | true => 1

/-- The same positive real form admits opposite complex orientations, and the
resulting Hermitian pairings differ. Positivity does not choose `J`. -/
theorem positive_form_does_not_select_complex_orientation :
    planeForm realBasis realBasis = 1 ∧
      planeForm imaginaryBasis imaginaryBasis = 1 ∧
      hermitian planeCompatible realBasis imaginaryBasis = gi ∧
      hermitian oppositePlaneCompatible realBasis imaginaryBasis = gneg gi ∧
      hermitian planeCompatible realBasis imaginaryBasis ≠
        hermitian oppositePlaneCompatible realBasis imaginaryBasis := by
  decide

end WitnessedDifference.FiniteHermitianization

```
