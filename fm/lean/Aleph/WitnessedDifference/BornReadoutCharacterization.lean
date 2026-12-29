import BornObserver.DiagonalRetraction
import WitnessedDifference.InnerSeparability
import WitnessedDifference.UnitCalibration
import WitnessedDifference.InnerSeparabilityCountermodel
import Aleph.«1.2.0.0.41.ReportDescent»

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
