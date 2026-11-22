# Claim ledger for OWE-10

The IDs below refer to sections of the [working paper](paper.md). The source baseline is Omega Codex `81a3eaa6abf2066f7a0497afb35b0c51f3c00207`. A written proof is an argument in the paper. A source theorem is an existing named result. Three Lean replays check seven ordered-pair statements, three nested-fibre statements and six statements about the integer metric tests against the imported definitions.

| ID | Claim and terms | Proof, countermodel or remaining question |
|---|---|---|
| P01 | `S2` supplies a unique counterpart for each endpoint and a common renaming. | `irrefl_witness_ne`, `counterpart_characterization` and `swap_preserves_relation`. A loop cannot witness an irreflexive difference. [N04–N05](../../lean4/PrimitiveDifference.lean) |
| P02 | The N08 evaluator accepts both `AA` and `AB` as candidate tables. Its one-bit register loses the earlier comparison. | Constant and identity are explicit inputs. The two histories in §1 end in the same flag. Simultaneous recovery of both historical entries is still owed for that register. [Evaluator and update](../../lean4/PrimitiveDifference.lean#L147) |
| P03 | On `U0` the diagonal and counterpart sections cover the host square. Availability of both sections as operations in one presentation suffices for all four rows. | One orbit and involutivity give the two cases for the second coordinate. The maps are natural under maps commuting with the counterpart. Written proof in §1. [Unnamed endpoints](../../lean4/research/unnamed_structure/C2/UnnamedStructure.lean#L13) |
| P04 | On a common readout, the nonzero outcomes of the two DER-29 columns individually isolate the four rows. Full image is equivalent to hitting those four outcomes. | Direct lookup in §1. Two identity readouts on `Fin 3` give the forbidden pair $(1,1)$ if one attempts to glue them. [Original columns](../../lean4/TorsorAndOperations.lean#L474) |
| P05 | One realized member of each orbit and closure under simultaneous exchange force all four records. The two requirements are independent on the base terms. | Two-orbit proof. The edge-only readout keeps exchange and misses each diagonal. The fixed-frame readout keeps both sorts and misses their within-frame partners. Frame covariance is checked separately. See replay below. |
| P06 | Closure of the image is necessary for a performed exchange and insufficient to provide an allowed transition. | Applying the readout to an allowed exchange gives closure. The full-product identity readout with only idle transitions fails at all four rows. See §2 and `noIdleExchange` below. |
| P07 | C4 implements simultaneous complement in two setting steps. G014's given transported record transposes the slots. | Substitute twice in `prNext`. Track $(0,0,1)$ on the original three loci. A common ordered `AB` on both adjacent sheets would require $A=B$ at their overlap. The handoff requires its stated readout equation. [C4](../../lean4/research/unnamed_structure/C4/ContextualModels.lean#L8) · [G014 source and replay](../../dag/derivations/06_wdp/owe_08_original_terms.md) |
| P08 | OWE-08 motivates OWE-10. Split lifts and overlapping probes preserve its cited stagewise arithmetic. | Separate substitutions in the [finite-terms audit](../../dag/derivations/08_finite_to_continuum/owe_10_finite_terms.md). Neither substitution supplies an internally chosen vertex complex. |
| P09 | Strict growth of cyclic orders with the named generator-square inclusion forces doubling. Compatible refinements alone allow later tripling. | Divisibility and the mixed schedule in §3. [Original assumptions and Lean results](../../dag/derivations/08_finite_to_continuum/owe_10_tower_selection.md) |
| P10 | Compatible readings have a unique map into the full thread type. Prefix-density plus prefix-closed image gives realization. | Coordinatewise proof and nested fibres in §3. The Lean closure equivalence uses inclusion of the natural-number threads to obtain density. Integer threads contain them and omit the inverse of three. [Thread proof](../../lean4/FiniteToContinuum/Owe10FiniteTerms.lean) · [Closure theorem and countermodel](../../lean4/FiniteToContinuum/Owe10TowerSelection.lean#L129) |
| P11 | At a fine mark $u$ the extensions of one coarse probe give $L/\gcd(u,L)$ values. | Image size of multiplication by $u$ on the cyclic group of order $L$. The saved Fugu audit distinguishes the written count from the Lean divisibility test. [Fugu review](../../dag/derivations/08_finite_to_continuum/evidence/owe_10_fugu_ultra_v2/README.md) |
| P12 | Discrete dyadic $D$ has full thread dual. Circle-subspace $D$ has the integer characters. | Restriction and gluing of finite characters, then extension in the circle topology. Both models have identical finite stage pairings. Pontryagin evaluation applies under the locally compact Hausdorff abelian hypotheses. [Duality source](../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md) |
| P13 | A decoder error $e_n$ bounds same-cell gap by $2e_n$. Unique extension to a complete target requires uniform continuity for the presentation metric. | Triangle inequality and Cauchy extension. The square and threshold on the same dyadic sheet test shrinking separately. [CODA discussion with original terms](../../dag/derivations/08_finite_to_continuum/owe_10_paper_zoom_conversation.md) |
| P14 | On the round $S^n$, the question $x_1+x_{n+1}$ has differential $v\mapsto v_1$ at the north pole, with normalized prediction error at most $2\lVert v\rVert/3$ locally. Cell answer gap is at most $\sqrt2$ times geodesic diameter. | Written derivation in §6 from the geodesic and elementary integral inequalities. Illustrates a supplied smooth real geometry in every dimension $n\ge1$. |
| P15 | Realization on the parties' actual carrier and an internally selected geometry remain open. | For realization, exhibit a common state in every nested family of compatible nonempty reading fibres. For an ordered real continuum, specify and justify the corresponding metric/order and completeness terms. [Original obligation](../../dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md) |

## Nested reading fibres (paper §3.1)

| ID | Claim and terms | Evidence and scope |
|---|---|---|
| P16 | For compatible readings the fibres are nested. Their intersection at $t$ is exactly the fibre of the joint readout over $t$. | Coordinate equality gives thread equality. The Lean replay below checks nesting and the existence equivalence for an arbitrary state type. Uniqueness additionally uses separation of states. |
| P17 | All nonempty-prefix families have a common state exactly when the readout image is closed in the prefix topology. | Written proof using prefix cylinders. No density assumption is needed for this equivalence. Compactness of the actual space with continuous readings is sufficient. A single finite fibre suffices along one branch. |
| P18 | PC-1 for the identity query on a complete metric state space with continuous finite readings gives a continuous state-valued inverse on the closure of the image. | Written specialization in §3.1. Each recovered coordinate equals the requested coordinate on a dense set, hence on the closure. [PC-1](../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L17) |
| P19 | Integer threads separate states and meet every finite prefix but miss the inverse of three. Completeness of an answer space or of an unrelated state metric leaves this failure possible. | Lean checks the finite/all-level quantifiers below. The discrete integer metric fails identity-query PC on $0,2^N$. The inherited metric satisfies PC but is incomplete. The thread-valued query extends to the complete answer space. [Integer limit proof](../../lean4/FiniteToContinuum/Owe10TowerSelection.lean#L167) |

### Replay for P16 and the arithmetic in P19

Save this block as `NestedFibres.lean` and run `lake env lean -DwarningAsError=true <path-to-NestedFibres.lean>` from the repository root. With pinned Lean 4.33.0, `nested` reported no axioms, `allDepths` reported `Quot.sound`, and `integerFibres` reported `propext` and `Quot.sound`. P17 and P18 are written topological proofs.

```lean
import FiniteToContinuum.DyadicDualThreads

namespace Owe10NestedFibres
open FiniteToContinuum.DyadicDualThreads

def Fibre {X : Type u} (r : X → Thread) (t : Thread) (n : Nat) (x : X) : Prop :=
  (r x).t n = t.t n

theorem nested {X : Type u} (r : X → Thread) (t : Thread) (n : Nat) (x : X)
    (h : Fibre r t (n + 1) x) : Fibre r t n x := by
  change (r x).t (n + 1) = t.t (n + 1) at h
  exact ((r x).compat n).symm.trans ((congrArg (fun k : Nat => k % 2^n) h).trans (t.compat n))

theorem allDepths {X : Type u} (r : X → Thread) (t : Thread) :
    (∃ x, ∀ n, Fibre r t n x) ↔ ∃ x, r x = t := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x, ?_⟩
    have he : (r x).t = t.t := funext h
    cases hr : r x with
    | mk s _ _ =>
      rw [hr] at he
      cases t
      cases he
      rfl
  · rintro ⟨x,h⟩
    exact ⟨x, fun n => congrArg (fun z : Thread => z.t n) h⟩

theorem integerFibres :
    (∀ n : Nat, ∃ m : Int, ∀ j, j ≤ n →
      m % (2 : Int)^j = (third j : Int)) ∧
    ¬ ∃ m : Int, ∀ j : Nat, m % (2 : Int)^j = (third j : Int) :=
  ⟨fun n => ⟨third n, third_prefix_is_natural n⟩, third_not_integer⟩

#print axioms nested
#print axioms allDepths
#print axioms integerFibres
end Owe10NestedFibres
```

## State metrics and reading precision

These claims refer to §3.2 of the [paper](paper.md). The dyadic stages, reduction maps and integer readout are fixed across the tests.

| ID | Terms and result | Proof or countermodel |
|---|---|---|
| P20 | Q-T1 embeds a metric state space densely and isometrically in its completion. The source is complete exactly when that embedding is onto. For an isometric embedding into a complete space, closed image suffices and is necessary. | Written sequence proof in §3.2. Q-T3 and PC-1 use completeness of the target. LE-4 uses the closure of its image. [Q-T1](../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L109) · [Metric extension with its complete-target term](../../atlas/archive/070_witnessed_difference_programme/lean4/WitnessedDifference/PresentationCompletion.lean#L120) |
| P21 | For prefix readings, identity-query PC is equivalent to uniformly small diameters of all occupied fibres at a sufficiently deep level. The separating pullback metric supplies this control. An arbitrarily accurate finite state decoder in a separately specified metric also supplies it. | The pullback is an isometry onto the image. CSQ-T2 gives the bound $2e$ for a decoder of error $e$. A representative in each occupied fibre gives the converse existence result. CSQ-T1 gives exact image recovery under fibre constancy, and CSQ-T3 controls the forward change in a query. [Pullback construction](../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L322) · [CSQ-T2](../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L156) |
| P22 | The largest state gap at depth $n$ on translation-invariant integer metrics is the supremum of $d_X(0,2^n a)$. It equals $2^{-n}$ in the inherited metric and $1/2$ in the compact-set character metric $d_K$. | Subtract two integers in one fibre. For $d_2$ the pair $0,2^n$ attains the bound. For $d_K$, the mark at depth $v_2(m-l)+1$ achieves a half-turn for every distinct pair. The latter metric is complete and fails (R). The former satisfies (R) and the inverse-of-three sequence witnesses incompleteness. [LE-2 compact test](../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L196) · [Inverse-of-three arithmetic](../../lean4/FiniteToContinuum/DyadicDualThreads.lean#L110) |
| P23 | For a metric state space with continuous, nested, jointly separating finite readings, actual-state compactness is equivalent to completeness together with (R). | Written proof using a finite net in one direction and a finite subcover of the separated pairs in the other. The finite readings make the net finite. The original compact group is the full inverse limit. [Full dyadic dual](../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/dyadic_refinement_and_duality.md#L84) |
| P24 | No metric on the actual integers makes every residue reading continuous and satisfies both completeness and (R). | (R) sends the inverse-of-three prefix Cauchy sequence to a state Cauchy sequence. Completeness would give an integer limit. Continuity would make it realize all prescribed residues. The replay below proves this for every countable family of closeness tests satisfying the three stated conditions. |

With the prefix topology fixed, every singleton in the integer image is closed and has empty interior. Baire therefore excludes a complete compatible metric. With LE-2's discrete dual topology fixed, translation invariance suffices for a compatible metric to be uniformly discrete. These written corollaries of P22 specify the role of the chosen metric. [Baire argument in the source](../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L372)

### Replay for the integer metric tests

At prefix precision $k$, `sameReading` means equality modulo $2^k$. The resulting relations form a base for the prefix metric. The diagonal relations `discrete` form a base for $d_K$ because every distinct pair is at distance $1/2$. For any other state metric the tests $d_X(x,y)<2^{-k}$ form a countable base. Thus `complete` below says that each metric Cauchy sequence converges in the actual integer carrier, and `continuousReads` only asks for continuity at the specified integer. The exact numerical gap and compactness calculations in P22–P23 are written proofs.

Save this block as `Owe10StateMetrics.lean` and run `lake env lean -DwarningAsError=true <path-to-Owe10StateMetrics.lean>` with the pinned toolchain from the repository root. Lean 4.33.0 reported `propext` for `discreteTest` and `propext`, `Quot.sound` for each of `halfTurnNumerator`, `prefixCauchy`, `missingLimit`, `prefixTest` and `incompatibleOnIntegers`. The half-turn lemma checks the integer numerator for every odd multiplier, including negative ones. The compact-open metric calculation uses that arithmetic and the circle distance.

```lean
import FiniteToContinuum.DyadicDualThreads

namespace Owe10StateMetrics
open FiniteToContinuum.DyadicDualThreads (third third_prefix_is_natural third_not_integer)

abbrev Closeness := Nat → Int → Int → Prop

def sameReading (n : Nat) (x y : Int) : Prop :=
  x % (2 : Int)^n = y % (2 : Int)^n

def discrete (_ : Nat) (x y : Int) : Prop := x = y

def recovery (near : Closeness) : Prop :=
  ∀ k, ∃ n, ∀ x y, sameReading n x y → near k x y

def continuousReads (near : Closeness) : Prop :=
  ∀ x n, ∃ k, ∀ y, near k y x → sameReading n y x

def cauchy (near : Closeness) (s : Nat → Int) : Prop :=
  ∀ k, ∃ N, ∀ i j, N ≤ i → N ≤ j → near k (s i) (s j)

def tends (near : Closeness) (s : Nat → Int) (x : Int) : Prop :=
  ∀ k, ∃ N, ∀ i, N ≤ i → near k (s i) x

def complete (near : Closeness) : Prop :=
  ∀ s, cauchy near s → ∃ x, tends near s x

def representatives (n : Nat) : Int := third n

theorem prefixCauchy : cauchy sameReading representatives := by
  intro n
  exact ⟨n, fun i j hi hj =>
    (third_prefix_is_natural i n hi).trans (third_prefix_is_natural j n hj).symm⟩

theorem missingLimit : ¬ ∃ x, tends sameReading representatives x := by
  rintro ⟨x, hx⟩
  apply third_not_integer
  refine ⟨x, fun j => ?_⟩
  obtain ⟨N, tail⟩ := hx j
  have h := tail (max j N) (Nat.le_max_right j N)
  exact h.symm.trans (third_prefix_is_natural (max j N) j (Nat.le_max_left j N))

theorem discreteTest : continuousReads discrete ∧ complete discrete ∧ ¬ recovery discrete := by
  refine ⟨?_, ?_, ?_⟩
  · intro x n
    exact ⟨0, fun y (h : y = x) => congrArg (fun z : Int => z % (2 : Int)^n) h⟩
  · intro s hs
    obtain ⟨N, tail⟩ := hs 0
    exact ⟨s N, fun _ => ⟨N, fun i hi => tail i N hi (Nat.le_refl N)⟩⟩
  · intro recovers
    obtain ⟨n, h⟩ := recovers 0
    have same : sameReading n 0 ((2 : Int)^n) := by simp [sameReading]
    have eq : (0 : Int) = (2 : Int)^n := h _ _ same
    have pos : (0 : Int) < (2 : Int)^n := Int.pow_pos (by decide)
    rw [← eq] at pos
    exact Int.lt_irrefl 0 pos

theorem prefixTest :
    continuousReads sameReading ∧ recovery sameReading ∧ ¬ complete sameReading := by
  exact ⟨fun _ n => ⟨n, fun _ h => h⟩, fun k => ⟨k, fun _ _ h => h⟩,
    fun h => missingLimit (h _ prefixCauchy)⟩

theorem incompatibleOnIntegers (near : Closeness) (reads : continuousReads near) :
    ¬ (complete near ∧ recovery near) := by
  rintro ⟨allLimits, recovers⟩
  have stateCauchy : cauchy near representatives := by
    intro k
    obtain ⟨n, bound⟩ := recovers k
    obtain ⟨N, tail⟩ := prefixCauchy n
    exact ⟨N, fun i j hi hj => bound _ _ (tail i j hi hj)⟩
  obtain ⟨x, stateLimit⟩ := allLimits _ stateCauchy
  apply missingLimit
  refine ⟨x, fun n => ?_⟩
  obtain ⟨k, stable⟩ := reads x n
  obtain ⟨N, tail⟩ := stateLimit k
  exact ⟨N, fun i hi => stable _ (tail i hi)⟩

theorem halfTurnNumerator (v : Nat) (q : Int) :
    (2 : Int)^v * (2*q + 1) = q * (2 : Int)^(v+1) + (2 : Int)^v ∧
    (2 : Int)^(v+1) = 2 * (2 : Int)^v := by
  rw [Int.pow_succ, Int.mul_add, Int.mul_one]
  exact ⟨by ac_rfl, Int.mul_comm _ _⟩

#print axioms halfTurnNumerator
#print axioms prefixCauchy
#print axioms missingLimit
#print axioms discreteTest
#print axioms prefixTest
#print axioms incompatibleOnIntegers
end Owe10StateMetrics
```

## Scoped Lean replay for the ordered pairs

Save the following block as `Owe10Paper.lean` in a temporary directory. From the repository root with the pinned toolchain and compiled `TorsorAndOperations` import, run `lake env lean -DwarningAsError=true <path-to-Owe10Paper.lean>`. The G014, duality and calculus arguments have their proof and source status in the table above.

```lean
import TorsorAndOperations

namespace Owe10Paper

open OmegaCodex.PrimitiveDifference
open OmegaCodex.TorsorAndOperations

abbrev Pair := Bool × Bool
def table (c : Bool → Bool) : Pair := (c false, c true)

theorem candidateTables (c : Bool → Bool) :
    table (fun _ => false) = (false, false) ∧ table id = (false, true) ∧
    table (fun x => counterpart (c x)) = diagSwap (table c) ∧
    table (fun x => c (counterpart x)) = transposePair (table c) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem overwritten (s : Register) :
    (recordRefusal id (recordRefusal (fun _ => false) s)).flag =
    (recordRefusal id (recordRefusal id s)).flag := rfl

theorem bothOrbits (S : Pair → Prop) (e : ∀ p, S p → S (diagSwap p))
    (d : ∃ a, S (a, a)) (u : ∃ b, S (b, !b)) : ∀ p, S p := by
  obtain ⟨a, ha⟩ := d
  obtain ⟨b, hb⟩ := u
  have hd := e _ ha
  have hu := e _ hb
  rintro ⟨x,y⟩
  cases a <;> cases b <;> cases x <;> cases y <;>
    first | exact ha | exact hb | exact hd | exact hu

abbrev edge (p : Pair) : Prop := p.2 = !p.1
abbrev framed (f : Bool) (p : Pair) : Prop := p.1 = f

theorem edgesExchange : ∀ a b : Bool,
    edge (a,b) → edge (diagSwap (a,b)) := by decide

theorem edgesMissSelf : ¬ edge (false,false) := by decide

theorem frameControl :
    framed false (false,false) ∧ framed false (false,true) ∧
    ¬ framed false (diagSwap (false,false)) ∧
    (∀ f a b : Bool, framed f (a,b) ↔ framed (!f) (diagSwap (a,b))) := by decide

theorem noIdleExchange (p : Pair) : ¬ (p = diagSwap p) :=
  fun h => (diagSwap_involutive_and_free p).2.1 h.symm

#print axioms candidateTables
#print axioms overwritten
#print axioms bothOrbits
#print axioms edgesExchange
#print axioms edgesMissSelf
#print axioms frameControl
#print axioms noIdleExchange
end Owe10Paper
```
