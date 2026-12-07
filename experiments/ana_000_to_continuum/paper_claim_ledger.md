# Claim ledger for Finite to Continuum in Omega Codex

Each claim ID links to its argument in the [monograph](paper.md). P01–P24 preserve the identifiers of the OWE-10 manuscript. The source baseline is Omega Codex `81a3eaa6abf2066f7a0497afb35b0c51f3c00207`. A written proof is an argument in the paper. A source theorem is an existing named result. The draft preserved in `886686c7e08f86effe1ecff2a78a5eb4beb68b2f` records three Lean replays checking seven ordered-pair statements, three nested-fibre statements and six statements about the integer metric tests against the imported definitions.

[Finite and analytic results P25–P38](#edition-claims) · [DAG terms and edges](#graph-records) · [Named declarations and dependencies](#declarations) · [Edition & inventory summary](README.md)

| ID | Claim and terms | Proof, countermodel or remaining question |
|---|---|---|
| <a id="p01"></a>[P01](paper.md#witness) | `S2` supplies a unique counterpart for each endpoint and a common renaming. | `irrefl_witness_ne`, `counterpart_characterization` and `swap_preserves_relation`. A loop cannot witness an irreflexive difference. [N04–N05](../../../lean4/PrimitiveDifference.lean) |
| <a id="p02"></a>[P02](paper.md#comparison-history) | The N08 evaluator accepts both `AA` and `AB` as candidate tables. Its one-bit register loses the earlier comparison. | Constant and identity are explicit inputs. The two histories in §1 end in the same flag. Simultaneous recovery of both historical entries is still owed for that register. [Evaluator and update](../../../lean4/PrimitiveDifference.lean#L147) |
| <a id="p03"></a>[P03](paper.md#unnamed-endpoints) | On `U0` the diagonal and counterpart sections cover the host square. Availability of both sections as operations in one presentation suffices for all four rows. | One orbit and involutivity give the two cases for the second coordinate. The maps are natural under maps commuting with the counterpart. Written proof in §1. [Unnamed endpoints](../../../lean4/Research/UnnamedStructure/C2/UnnamedStructure.lean#L13) |
| <a id="p04"></a>[P04](paper.md#pair-readouts) | On a common readout, the nonzero outcomes of the two DER-29 columns individually isolate the four rows. Full image is equivalent to hitting those four outcomes. | Direct lookup in §1. Two identity readouts on `Fin 3` give the forbidden pair $(1,1)$ if one attempts to glue them. [Original columns](../../../lean4/TorsorAndOperations.lean#L474) |
| <a id="p05"></a>[P05](paper.md#two-orbits) | One realized member of each orbit and closure under simultaneous exchange force all four records. The two requirements are independent on the base terms. | Two-orbit proof. The edge-only readout keeps exchange and misses each diagonal. The fixed-frame readout keeps both sorts and misses their within-frame partners. Frame covariance is checked separately. See replay below. |
| <a id="p06"></a>[P06](paper.md#two-orbits) | Closure of the image is necessary for a performed exchange and insufficient to provide an allowed transition. | Applying the readout to an allowed exchange gives closure. The full-product identity readout with only idle transitions fails at all four rows. See §2 and `noIdleExchange` below. |
| <a id="p07"></a>[P07](paper.md#endpoint-handoff) | C4 implements simultaneous complement in two setting steps. G014's given transported record transposes the slots. | Substitute twice in `prNext`. Track $(0,0,1)$ on the original three loci. A common ordered `AB` on both adjacent sheets would require $A=B$ at their overlap. The handoff requires its stated readout equation. [C4](../../../lean4/Research/UnnamedStructure/C4/ContextualModels.lean#L8) · [G014 source and replay](../../../dag/derivations/06_wdp/owe_08_original_terms.md) |
| <a id="p08"></a>[P08](paper.md#owe-08-controls) | OWE-08 motivates OWE-10. Split lifts and overlapping probes preserve its cited stagewise arithmetic. | Separate substitutions in the [finite-terms audit](../../../dag/derivations/08_finite_to_continuum/owe_10_finite_terms.md). Neither substitution supplies an internally chosen vertex complex. |
| <a id="p09"></a>[P09](paper.md#refinement) | Strict growth of cyclic orders with the named generator-square inclusion forces doubling. Compatible refinements alone allow later tripling. | Divisibility and the mixed schedule in §3. [Original assumptions and Lean results](../../../dag/derivations/08_finite_to_continuum/owe_10_tower_selection.md) |
| <a id="p10"></a>[P10](paper.md#threads) | Compatible readings have a unique map into the full thread type. Prefix-density plus prefix-closed image gives realization. | Coordinatewise proof and nested fibres in §3. The Lean closure equivalence uses inclusion of the natural-number threads to obtain density. Integer threads contain them and omit the inverse of three. [Thread proof](../../../fm/lean/Math/FiniteToContinuum/Owe10FiniteTerms.lean) · [Closure theorem and countermodel](../../../fm/lean/Math/FiniteToContinuum/Owe10TowerSelection.lean#L129) |
| <a id="p11"></a>[P11](paper.md#probe-lifts) | At a fine mark $u$ the extensions of one coarse probe give $L/\gcd(u,L)$ values. | Image size of multiplication by $u$ on the cyclic group of order $L$. The saved Fugu audit distinguishes the written count from the Lean divisibility test. [Fugu review](../../../dag/derivations/08_finite_to_continuum/evidence/owe_10_fugu_ultra_v2/README.md) |
| <a id="p12"></a>[P12](paper.md#pontryagin) | Discrete dyadic $D$ has full thread dual. Circle-subspace $D$ has the integer characters. | Restriction and gluing of finite characters, then extension in the circle topology. Both models have identical finite stage pairings. Pontryagin evaluation applies under the locally compact Hausdorff abelian hypotheses. [Duality source](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md) |
| <a id="p13"></a>[P13](paper.md#pc-1) | A decoder error $e_n$ bounds same-cell gap by $2e_n$. For a complete metric target, PC-1 is equivalent to existence of a uniformly continuous extension from the completion of the presentation image recovering the query. Density gives uniqueness. | Triangle inequality and Cauchy extension. The square and threshold on the same dyadic sheet test shrinking separately. [CODA discussion with original terms](../../../dag/derivations/08_finite_to_continuum/owe_10_paper_zoom_conversation.md) |
| <a id="p14"></a>[P14](paper.md#linear-remainder) | On the round $S^n$, the question $x_1+x_{n+1}$ has differential $v\mapsto v_1$ at the north pole, with normalized prediction error at most $2\lVert v\rVert/3$ locally. Cell answer gap is at most $\sqrt2$ times geodesic diameter. | Written derivation in §6 from the geodesic and elementary integral inequalities. Illustrates a supplied smooth real geometry in every dimension $n\ge1$. |
| <a id="p15"></a>[P15](paper.md#owe-10) | Realization on the parties' actual carrier and an internally selected geometry remain open. | For realization, exhibit a common state in every nested family of compatible nonempty reading fibres. For an ordered real continuum, specify and justify the corresponding metric/order and completeness terms. [Original obligation](../../../dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md) |

## Nested reading fibres (paper §3.1)

| ID | Claim and terms | Evidence and scope |
|---|---|---|
| <a id="p16"></a>[P16](paper.md#nested-fibres) | For compatible readings the fibres are nested. Their intersection at $t$ is exactly the fibre of the joint readout over $t$. | Coordinate equality gives thread equality. The Lean replay below checks nesting and the existence equivalence for an arbitrary state type. Uniqueness additionally uses separation of states. |
| <a id="p17"></a>[P17](paper.md#nested-fibres) | All nonempty-prefix families have a common state exactly when the readout image is closed in the prefix topology. | Written proof using prefix cylinders. No density assumption is needed for this equivalence. Compactness of the actual space with continuous readings is sufficient. A single finite fibre suffices along one branch. |
| <a id="p18"></a>[P18](paper.md#recover-state) | PC-1 for the identity query on a complete metric state space with continuous finite readings gives a continuous state-valued inverse on the closure of the image. | Written specialization in §3.1. Each recovered coordinate equals the requested coordinate on a dense set, hence on the closure. [PC-1](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L17) |
| <a id="p19"></a>[P19](paper.md#integer-thread) | Integer threads separate states and meet every finite prefix but miss the inverse of three. Completeness of an answer space or of an unrelated state metric leaves this failure possible. | Lean checks the finite/all-level quantifiers below. The discrete integer metric fails identity-query PC on $0,2^N$. The inherited metric satisfies PC but is incomplete. The thread-valued query extends to the complete answer space. [Integer limit proof](../../../fm/lean/Math/FiniteToContinuum/Owe10TowerSelection.lean#L167) |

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
| <a id="p20"></a>[P20](paper.md#state-completeness) | Q-T1 embeds a metric state space densely and isometrically in its completion. The source is complete exactly when that embedding is onto. For an isometric embedding into a complete space, closed image suffices and is necessary. | Written sequence proof in §3.2. Q-T3 and PC-1 use completeness of the target. LE-4 uses the closure of its image. [Q-T1](../../../atlas/archive/001_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L109) · [Metric extension with its complete-target term](../../../atlas/archive/001_witnessed_difference_programme/lean4/WitnessedDifference/PresentationCompletion.lean#L120) |
| <a id="p21"></a>[P21](paper.md#state-recovery) | For prefix readings, identity-query PC is equivalent to uniformly small diameters of all occupied fibres at a sufficiently deep level. The separating pullback metric supplies this control. An arbitrarily accurate finite state decoder in a separately specified metric also supplies it. | The pullback is an isometry onto the image. CSQ-T2 gives the bound $2e$ for a decoder of error $e$. A representative in each occupied fibre gives the converse existence result. CSQ-T1 gives exact image recovery under fibre constancy, and CSQ-T3 controls the forward change in a query. [Pullback construction](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L322) · [CSQ-T2](../../../atlas/archive/001_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L156) |
| <a id="p22"></a>[P22](paper.md#two-integer-metrics) | The largest state gap at depth $n$ on translation-invariant integer metrics is the supremum of $d_X(0,2^n a)$. It equals $2^{-n}$ in the inherited metric and $1/2$ in the compact-set character metric $d_K$. | Subtract two integers in one fibre. For $d_2$ the pair $0,2^n$ attains the bound. For $d_K$, the mark at depth $v_2(m-l)+1$ achieves a half-turn for every distinct pair. The latter metric is complete and fails (R). The former satisfies (R) and the inverse-of-three sequence witnesses incompleteness. [LE-2 compact test](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L196) · [Inverse-of-three arithmetic](../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean#L110) |
| <a id="p23"></a>[P23](paper.md#compact-states) | For a metric state space with continuous, nested, jointly separating finite readings, actual-state compactness is equivalent to completeness together with (R). | Written proof using a finite net in one direction and a finite subcover of the separated pairs in the other. The finite readings make the net finite. The original compact group is the full inverse limit. [Full dyadic dual](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/dyadic_refinement_and_duality.md#L84) |
| <a id="p24"></a>[P24](paper.md#compact-states) | No metric on the actual integers makes every residue reading continuous and satisfies both completeness and (R). | (R) sends the inverse-of-three prefix Cauchy sequence to a state Cauchy sequence. Completeness would give an integer limit. Continuity would make it realize all prescribed residues. The replay below proves this for every countable family of closeness tests satisfying the three stated conditions. |

With the prefix topology fixed, every singleton in the integer image is closed and has empty interior. Baire therefore excludes a complete compatible metric. With LE-2's discrete dual topology fixed, translation invariance suffices for a compatible metric to be uniformly discrete. These written corollaries of P22 specify the role of the chosen metric. [Baire argument in the source](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L372)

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

<a id="edition-claims"></a>

## Finite and analytic results in the repository edition

Proof-source revision for these rows is `81a3eaa6abf2066f7a0497afb35b0c51f3c00207`. The manuscript contains the written deductions. The table of named declarations below gives the narrower statements and dependencies reported by their existing Lean receipts. The F1–F5 DAG entries describe formal correspondences. F6–F8 combine Lean algebra with computational checks. The historic intake terms and the later results can be compared in the graph records. [Eight-slice account](../../../dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md)

| ID | Claim and terms | Proof, evidence and remaining question |
|---|---|---|
| <a id="p25"></a>[P25](paper.md#cyclic-pairing) | F1. With $N>0$, an additive residue-valued probe on the finite cyclic group is multiplication by its value at 1. The family of index pairings separates points. | Induction in Part II and DER-174. A single even-frequency probe at order four can still lose the distinction between 0 and 2. [Finite cyclic duality](../../../fm/lean/Math/FiniteToContinuum/FiniteCyclicDuality.lean) |
| <a id="p26"></a>[P26](paper.md#finite-sums) | F2. A nontrivial finite cyclic character sums to zero over the stated commutative scalars without zero divisors. | Translation multiplies the same sum by a nontrivial value. The group ring of the two-element group defeats cancellation. DER-175 carries both results. [Character orthogonality](../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean) |
| <a id="p27"></a>[P27](paper.md#finite-sums) | F3. For a fixed integer frequency in a commutative scalar domain, primitive roots at each dyadic stage and a supplied inverse for the stage size give normalized sums equal to the zero-frequency indicator once the size exceeds the frequency magnitude. | Test divisibility by the stage size. At a smaller stage a nonzero multiple of the size aliases zero. Unnormalized trivial sums count the stage. DER-176. [Finite stabilization](../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean) |
| <a id="p28"></a>[P28](paper.md#root-tower) | DER-16216 constructs a domain without zero divisors, compatible roots, and the primitive orders required by DER-176. OWE-49 is discharged on these terms. | The start over a five-element field and the inclusions in the tower are specified constructions. The integral scalar ring fails the primitive fourth-root test. A complex circle and its Haar measure have separate terms. [Exact tower](../../../fm/lean/Math/FiniteToContinuum/DyadicTower.lean) |
| <a id="p29"></a>[P29](paper.md#integer-dual) | Selecting integer threads and giving them the discrete topology are independent choices in the discrete-$D$ route. The inherited topology permits the dyadic characters. The discrete topology permits every circle image of 1. | Written small-arc subgroup argument in Part IV. The mod-three probe distinguishes the two topologies. DER-14703 checks a finite-character distinction. DER-16110 checks the eventual-arc criterion and gives the circle-topology identification on its declared real-analysis host. [Discrete-route proof](../../../lean4/WitnessedDifference/DyadicThreadTopologyPrices.lean) · [Circle-route proof](../../../lean4/WitnessedDifference/DyadicCircleCharacters.lean) |
| <a id="p30"></a>[P30](paper.md#square-budget) | For the calibrated axis energy and a positive grid size $N$, the trapezoid error for the real unit-interval square integral is $1/(6N^2)$. Budget 2 is sharp in the convention $M_2/(12N^2)$. | DER-16203 proves the integer numerator identity and that budget 1 misses on every grid. Part V divides by the grid scale and identifies the real integral. OWE-50's discharge covers this named observable. Other observables require their own remainder control. [Axis-energy proof](../../../lean4/WitnessedDifference/ContractCorrespondence.lean#L26) |
| <a id="p31"></a>[P31](paper.md#cochain-symmetry) | F5. A triple of maps commuting with the two coboundaries preserves cocycles and coboundaries when the composite is constant at top zero and a bottom point is given. | Part VI derives preservation of the top zero. The triangle edge-erasing control breaks commutation. DER-178. [Cochain symmetry](../../../fm/lean/Math/FiniteToContinuum/CochainSymmetry.lean) |
| <a id="p32"></a>[P32](paper.md#enclosures) | F6. The stated enclosure operations preserve their bounds, including products of nonnegative intervals and outward rounding. | DER-179 verifies the integer inequalities. General signed intervals require all endpoint products. Transcendental function enclosures additionally use the written analytic certificates and rational implementation. [Enclosure algebra](../../../fm/lean/Math/FiniteToContinuum/EnclosureAlgebra.lean) · [Rust interval check](../../../code/rust/src/checks/checks_g08/src/bin/check_ftc_interval_calculus.rs) |
| <a id="p33"></a>[P33](paper.md#defect) | F7. A true error budget encloses its target. Intersecting two enclosures preserves a value common to both. | DER-180. Overlapping intervals about different observables can exclude both targets upon intersection. Part V supplies the square example. The Rust check exercises carriers and refinement. [Lean anchors](../../../fm/lean/Math/FiniteToContinuum/EnclosureAlgebra.lean#L61) · [Defect check](../../../code/rust/src/checks/checks_g03/src/bin/check_ftc_discretization_defect.rs) |
| <a id="p34"></a>[P34](paper.md#extrapolation) | F8. Interpolation at zero is exact for polynomial data in the chosen inverse power below the node count. Corners bound all interpolants of interval data. | Polynomial uniqueness and linearity give the written statement. DER-181's Lean anchor is the two-node identity and wrong-power control. Rust checks finite tables. A different true power gives the wrong limit in the two-length example. [Lean anchors](../../../fm/lean/Math/FiniteToContinuum/EnclosureAlgebra.lean#L105) · [Neville check](../../../code/rust/src/checks/checks_g08/src/bin/check_ftc_neville_extrapolation.rs) |
| <a id="p35"></a>[P35](paper.md#downstream) | On the supplied unit circle with normalized Haar measure, the Haar integral of a Fourier character agrees with the alias-free finite average. Finite linear combinations inherit convergence. | Translation invariance, normalization and Part II give the written proof. The Mathlib file contains `finiteCircleAverage_eq_haar`, `dyadic_character_haar_limit` and `polynomial_continuous_haar_limit`. These are source declarations on that host. OWE-48 remains open for a reconstruction on the original terms. [Mathlib source](circle_haar.lean) |
| <a id="p36"></a>[P36](paper.md#downstream) | Harmonic truncations are Cauchy in the squared-tail test for the Hilbert norm and fail to be Cauchy in the sum-of-absolute-values norm. | The block from $n+1$ to $2n$ has an absolute-value sum of at least one half. Part VI bounds the squared tail. DER-9700 checks both estimates in `harmonic_separates_uniformities`. The choice of scalar field, norm, and state representation remains consequential. [Hilbert lift](../../../lean4/WitnessedDifference/HilbertLiftCompletion.lean#L571) |
| <a id="p37"></a>[P37](paper.md#downstream) | Finite recoupling and finite history sums have specified finite carriers. An infinite probability extension from compatible laws has its own configuration space and measure terms. | The finite label census, the conditional spin-label measure argument, and the TFQM continuum interface name three different conclusions. Physical dynamics and a scale require further evidence. [Finite recoupling](../../../lean4/Tfqm/LqgContinuumLimitGap.lean) · [Measure construction and terms](../../../dag/derivations/tfqm/derivations/independent/lqg-projective-limit.md) · [TFQM interface](../../../dag/derivations/tfqm/derivations/20_continuum_interface/tfq_0085_open_finite_to_continuum_interface.md) |
| <a id="p38"></a>[P38](paper.md#four-completions) | The chosen metric and dense image identify the completion in each row of Part V. Interval, circle and prefix metrics yield different constructions. | Written density and completeness arguments. The sequence $2^n$ tends to zero in the integer prefix metric and is unbounded in ordinary distance. A completed answer becomes an actual state only on the realization terms of P16–P24. [Source crosswalk](../../../dag/derivations/08_finite_to_continuum/owe_10_paper_zoom_conversation.md) |

<a id="graph-records"></a>

## Graph records used by this edition

The two status columns and `holds_on` reproduce the graph fields verbatim. An OWED bucket can carry a scoped discharge in its status detail. For G3 and G4 see P28 and P30. Historical wording in the integration report records what was available at that date. [DAG JSON](../../../dag/derivation_dag.json) · [F1–F8 and G1–G4 identifiers](../../../dag/derivations/08_finite_to_continuum/integration_2026-11-11/ids.json)

| Node | Bucket | Status detail | Terms in `holds_on` |
|---|---|---|---|
| OWE-08 | OWED | OPEN_PROOF_OBLIGATION | ten_stick_carrier_and_period_four_necessity_terms |
| DER-30 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host, M1_carrier_multiplicity, S5_additive_cost_target |
| DER-55 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host, S5_additive_cost_target, M1_carrier_multiplicity, M3_step_history_dynamics |
| DER-56 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host, S4_retention_state_bit, S5_additive_cost_target, M1_carrier_multiplicity, M3_step_history_dynamics |
| DER-58 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host, S5_additive_cost_target, M1_carrier_multiplicity |
| DER-67 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host, M1_carrier_multiplicity, M3_step_history_dynamics |
| DER-163 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-174 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-175 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-176 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-177 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-178 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-179 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-180 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-181 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-9700 | DERIVED | LEAN4_AND_RUST_VERIFIED | S0_lean_core_host |
| DER-14703 | DERIVED | DERIVED_CONDITIONALLY | S0_lean_core_host, dyadic_integer_thread_selection_terms, integer_thread_discrete_topology_terms |
| DER-16110 | DERIVED | DERIVED_CONDITIONALLY | S0_lean_core_host, real_analysis_host_terms |
| DER-16203 | DERIVED | LEAN4_VERIFIED | S0_lean_core_host |
| DER-16216 | DERIVED | LEAN4_VERIFIED | S0_lean_core_host |
| OWE-47 | OWED | PRICED_PROOF_OBLIGATION | dyadic_integer_thread_selection_terms, integer_thread_discrete_topology_terms |
| OWE-48 | OWED | OPEN_PROOF_OBLIGATION | circle_haar_integral_terms |
| OWE-49 | OWED | DISCHARGED_PROOF_OBLIGATION | primitive_dyadic_root_tower_terms |
| OWE-50 | OWED | DISCHARGED_PROOF_OBLIGATION | declared_regularity_constant_terms |
| OWE-10 | OWED | OPEN_PROOF_OBLIGATION | infinite_completion_terms |

The following edges are the proof routes used in the manuscript and the complete incoming list for OWE-10 at this revision. `derives` connects derivations, `supplies_terms` supplies named terms, `extends_to` marks the documented extension, and `motivates_bridge` motivates another question.

| From | Relation | To |
|---|---|---|
| OWE-08 | motivates_bridge | OWE-10 |
| DER-30 | motivates_bridge | OWE-10 |
| DER-55 | motivates_bridge | OWE-10 |
| DER-56 | motivates_bridge | OWE-10 |
| DER-58 | motivates_bridge | OWE-10 |
| DER-56 | derives | DER-67 |
| DER-67 | motivates_bridge | OWE-10 |
| DER-175 | derives | DER-176 |
| DER-67 | derives | DER-177 |
| DER-179 | derives | DER-180 |
| DER-179 | derives | DER-181 |
| DER-177 | motivates_bridge | OWE-47 |
| DER-175 | motivates_bridge | OWE-48 |
| DER-176 | motivates_bridge | OWE-48 |
| DER-176 | motivates_bridge | OWE-49 |
| DER-180 | motivates_bridge | OWE-50 |
| DER-181 | motivates_bridge | OWE-50 |
| OWE-47 | motivates_bridge | OWE-10 |
| OWE-49 | motivates_bridge | OWE-48 |
| OWE-47 | motivates_bridge | OWE-48 |
| OWE-47 | supplies_terms | DER-14703 |
| DER-177 | derives | DER-14703 |
| DER-177 | derives | DER-16110 |
| DER-16110 | extends_to | OWE-47 |
| DER-179 | derives | DER-16203 |
| DER-16203 | extends_to | OWE-50 |
| DER-176 | derives | DER-16216 |
| DER-16216 | extends_to | OWE-49 |

<a id="declarations"></a>

## Named declarations and dependencies

These names and dependency sets come from each DAG node's existing source-bound Lean receipt. `none` denotes an empty dependency list for that declaration. P35 identifies its Mathlib host and source declarations in its own row. The index checker validates the cited names and dependencies against the receipts.

| Claim | Node | Declaration | Lean dependencies | Receipt |
|---|---|---|---|---|
| P12 | DER-16110 | `eventuallyInArc_iff_integer` | propext, Quot.sound | [Receipt](../../../dag/derivations/08_spine/evidence/lean_receipts/der_16110.json) |
| P19 | DER-177 | `third_thread_not_integer` | propext, Quot.sound | [Receipt](../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_dual_threads_verification.json) |
| P19 | DER-177 | `prefix_agrees_with_natural` | propext, Quot.sound | [Receipt](../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_dual_threads_verification.json) |
| P25 | DER-174 | `Character.eq_pair` | propext, Quot.sound | [Receipt](../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_finite_cyclic_duality_verification.json) |
| P25 | DER-174 | `points_separated` | propext | [Receipt](../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_finite_cyclic_duality_verification.json) |
| P26 | DER-175 | `nontrivial_sum_zero` | Quot.sound | [Receipt](../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_character_orthogonality_verification.json) |
| P26 | DER-175 | `group_ring_cancellation_fails` | propext, Quot.sound | [Receipt](../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_character_orthogonality_verification.json) |
| P27 | DER-176 | `dyadic_normalized_stabilization` | propext, Quot.sound | [Receipt](../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_character_stabilization_verification.json) |
| P27 | DER-176 | `no_integer_fourth_root` | propext | [Receipt](../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_character_stabilization_verification.json) |
| P28 | DER-16216 | `exact_tower` | propext, Quot.sound | [Receipt](../../../dag/derivations/08_spine/obligation_derivations/evidence/DyadicTower.json) |
| P29 | DER-14703 | `not_twoAdicContinuous_mod3Generator` | propext, Quot.sound | [Receipt](../../../dag/derivations/08_spine/evidence/lean_receipts/wdp_dyadic_thread_topology_prices_verification.json) |
| P30 | DER-16203 | `axis_energy_quadrature` | propext, Quot.sound | [Receipt](../../../dag/derivations/08_spine/obligation_derivations/evidence/ContractCorrespondence.json) |
| P31 | DER-178 | `symmetry_fixes_zero2` | none | [Receipt](../../../dag/derivations/integration/evidence/lean_receipts/ftc_cochain_symmetry_verification.json) |
| P31 | DER-178 | `symmetry_preserves_coboundaries` | none | [Receipt](../../../dag/derivations/integration/evidence/lean_receipts/ftc_cochain_symmetry_verification.json) |
| P31 | DER-178 | `noncommuting_map_breaks_cocycle` | propext, Quot.sound | [Receipt](../../../dag/derivations/integration/evidence/lean_receipts/ftc_cochain_symmetry_verification.json) |
| P32 | DER-179 | `mul_encloses_nonneg` | propext, Quot.sound | [Receipt](../../../dag/derivations/integration/evidence/lean_receipts/ftc_enclosure_algebra_verification.json) |
| P32 | DER-179 | `round_down_le` | propext, Quot.sound | [Receipt](../../../dag/derivations/integration/evidence/lean_receipts/ftc_enclosure_algebra_verification.json) |
| P33 | DER-180 | `carrier_encloses` | propext, Quot.sound | [Receipt](../../../dag/derivations/integration/evidence/lean_receipts/ftc_enclosure_algebra_verification.json) |
| P33 | DER-180 | `refinement_encloses` | propext | [Receipt](../../../dag/derivations/integration/evidence/lean_receipts/ftc_enclosure_algebra_verification.json) |
| P34 | DER-181 | `neville_two_node_exact` | propext, Quot.sound | [Receipt](../../../dag/derivations/integration/evidence/lean_receipts/ftc_enclosure_algebra_verification.json) |
| P34 | DER-181 | `neville_wrong_power` | propext, Quot.sound | [Receipt](../../../dag/derivations/integration/evidence/lean_receipts/ftc_enclosure_algebra_verification.json) |
| P36 | DER-9700 | `harmonic_separates_uniformities` | propext, Quot.sound | [Receipt](../../../dag/derivations/10_finite_qm_core/hilbert_lift_completion/evidence/lean.json) |
