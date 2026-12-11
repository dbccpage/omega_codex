import WitnessedDifference.BalancePreservingEdits
import WitnessedDifference.Obstruction
import WitnessedDifference.CycleL1Minimum

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ZeroObstructionWithoutFidelity.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Zero obstruction without proposal fidelity on a single triangle

Source: PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, read in the pinned checkout:
`papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/execution_machinery_affected_v4/aggregate_recreations.py`
(functions `geometry`, observation `native_zero_does_not_establish_shared_edge_fidelity`,
observation `original_shared_edge_K4_native_repair_and_projection`; `original_k4_sources`;
`replay_k4_rows` with the policies `CURRENT_COMPLETE_CUT` and
`DOCUMENTED_HISTORICAL_ZERO_FILL`), the governor
`papers/pfp/004_pfp_native_verification_and_evidence_custody/code/l1_symbol_game_governor.py`
(`L1SymbolGameGovernor.step_cut`, `primary_obstruction`, `compute_phi1`), and the recorded run
`papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/affected_v4/observations.jsonl`
(rows `actual_source_K4_fixture_and_native_report`,
`original_shared_edge_K4_native_repair_and_projection`,
`native_zero_does_not_establish_shared_edge_fidelity`). The legacy K4 specification file
(`k4_higher_rank_verification.py`, `TOPOLOGY_K4_STANDARD`) is not in the checkout; its
values are read from the recorded observation row only. This module is a Lean 4.33 core-only
reconstruction, not a copy.

Layer: formal distinction (a zero primary obstruction does not determine fidelity on declared
shared edges), with an operational specification of a relational repair step (the step
`cut`). It is not a performed witnessing and no run of the legacy governor is reproduced.

Model. The carrier is the directed triangle `0 → 1 → 2 → 0` with integer claims given as a
`BalancePreservingEdits.Table`; the holonomy is `BalancePreservingEdits.cycle c (0,1,2)`.
A potential is `f : Nat → Int` with coboundary `f u - f v` (the sign convention of
`BalancePreservingEdits.gradient_balanced`). The residual of a potential is the unit-weight
ℓ¹ sum `residual c f = Σ_e |c e - (f u - f v)|` over the three declared edges, built with
`Obstruction.sumOver` and `Obstruction.qabs`. `phi1 c` is `|cycle c (0,1,2)|`.

Minimum. `phi1_is_min` states that `phi1 c` is the minimum of the residual. TASK: repair the
claims of the triangle by a vertex potential. COMPARISON CLASS: every integer potential
`f : Nat → Int`. COST MEASURE: the unit-weight ℓ¹ residual over the three declared edges. The
lower bound comes from `Obstruction.dual_certificate_lower_bound` with the dual vectors
`(1,1,1)` and `(-1,-1,-1)`; the bound is attained by an explicit potential. The general form
is already on main: `CycleL1Minimum.cycle_unit_minimum` states the unit-weight minimum
`|holonomy|` on every `k`-cycle with claims indexed by edge (`Nat -> Int`), and
`CycleL1Minimum.cycle_minimum` the weighted version; `phi1_is_min` is its triangle instance
restated on the `Table` carrier read on `(0,1), (1,2), (2,0)`. The absolute-value facts
`CycleL1Minimum.qabs_nonneg` and `CycleL1Minimum.qabs_eq_zero` are imported, not restated. Integer data only;
rational claims are covered only after clearing denominators, no real-valued version is
claimed.

Repair step (operational specification). A proposal is `Nat → Nat → Option Int`, read on the
declared edges. `cut s p` refuses an incomplete proposal (a declared edge left `none`) and
keeps the state `s` (`Verdict.incomplete`); a complete proposal is admitted exactly when
`phi1` does not increase, otherwise refused with `Verdict.defectIncrease`. This mirrors the
order of the legacy completeness check and monotone-descent check of a relational CUT.
Fidelity on a declared set `S` of shared edges is `faithfulOn S g c`: `c` agrees with the
ground claims `g` on every edge of `S`. The declared shared set is `shared = [(0,1), (1,2)]`.
`admission_blind`, `incomplete_refused` and `zero_cut_admitted` hold by the definition of
`cut`, which was built to mirror the completeness check and then the `phi_after > phi_before`
refusal of the legacy `step_cut`; they are statements about this model step, not theorems
about `L1SymbolGameGovernor`.

Content.
`phi1_gauge_invariant` (adding a coboundary leaves `phi1` unchanged, from `cycle_add` and
`gradient_balanced`), `phi1_is_min`, `phi1_zero_iff_exact` (zero obstruction exactly when
the claims are a coboundary on the declared edges). `admission_blind`: the verdict of `cut`
depends only on completeness and the `phi1` values, so no admission decision reads the shared
edges. `zero_cut_admitted`: the all-zero complete proposal is admitted from every state with
`phi1 = 0`; `zero_cut_faithful_iff`: it is faithful exactly when the ground claims vanish on
both shared edges. `faithful_zero_repair_exists`: for every ground state the proposal that
keeps the shared edges and sets the unshared edge `2 → 0` to minus their sum is admitted,
reaches `phi1 = 0` and is faithful. `incomplete_refused`: an incomplete proposal is refused
from every state and `phi1` is unchanged. `fidelity_not_function_of_phi1`: no function of the
`phi1` value after an admitted step decides fidelity.

Fixture (`ground = (1, 2, 3)` on `01, 12, 20`, chosen to equal the legacy claims on the K4
face `a → b → c → a`; holonomy 6, `ground_phi1`): `faithful_fixture` (claims `(1, 2, -3)`,
admitted, `phi1 = 0`, faithful; the value `-3` on `c → a` equals the legacy repair claim on
that edge), `zeroed_fixture` (all-zero claims, admitted, `phi1 = 0`, not faithful),
`incomplete_fixture` (the faithful proposal with `0 → 1` omitted, refused, `phi1` stays 6).

Countermodels for hypotheses: `admission_needs_same_completeness` and
`admission_needs_same_phi1` (each hypothesis of `admission_blind` removed gives different
verdicts); `zero_fill_loses_fidelity` (the zero-fill policy that reads an omitted edge as 0
admits the incomplete fixture and breaks fidelity, so the completeness refusal is what blocks
it); `refusal_needs_incomplete` (a complete proposal is not refused as incomplete);
`keeps_phi1_needs_fidelity` (a claim set unfaithful on all three edges changes `phi1`);
`all_shared_keeps_phi1` with `all_shared_no_zero_repair` (if every declared edge is
shared, every faithful claim set keeps `phi1` of the ground, so for the fixture no faithful
repair reaches 0; the unshared edge is needed for `faithful_zero_repair_exists`).

Admissions: `S0_lean_core_host`; chosen carrier (vertices `Nat`, the directed triangle
`0 → 1 → 2 → 0`, claims `Nat → Nat → Int`, proposals `Nat → Nat → Option Int`); unit ℓ¹ weights;
`S5_additive_cost_target` (the additive unit-weight ℓ¹ residual as the repair cost);
supplied ground claims `(1, 2, 3)`; declared shared-edge set `[(0,1), (1,2)]`;
`DecidableEq` on `Nat` and `Int`; integer (cleared-denominator) data.

Differences from the legacy. The legacy result is a K4 instance (four vertices, six edges,
cycle rank 3) of `L1SymbolGameGovernor` with edge weights `1, 2, 3, 1, 2, 1` (inferred: the
third entry of each recorded edge triple in the observation row, read as the weight, because
the K4 script is absent at the pin; unit weights would give `Phi1 = 6`, not the recorded 8),
ground claims
`ab=1, bc=2, ca=3, bd=1, da=2, cd=1`, shared edges `ab, bc, da`, and `Phi1` from 8 to 0. This
module does NOT reproduce that governor, that graph, those weights or the value 8: it uses a
single triangle (cycle rank 1) with unit weights, where `Phi1` of the ground is 6, and a
two-edge shared set. Restated: (1) `Phi1` as a minimum over spanning-forest potentials in
`Fraction` is replaced by the closed form `|holonomy|` with a dual-certificate lower bound and
an attaining potential, for every integer claim set; (2) the governor's state machine (ASSERT,
VERIFY, RETRACT, history, section projection, idempotence, carrier and diagonal checks,
non-exact values) is reduced to one relational CUT step on a claim table; (3) the legacy
checks one fixture; here admission blindness, the faithful repair and the incomplete refusal
are stated for every ground state, and the fixtures are decided. Not carried: the K4 fixture,
the native executable, the retained model traces, the cycle-rank-3 holonomy basis, a weighted
fidelity fixture, idempotence of the projection.
-/

namespace WitnessedDifference.ZeroObstructionWithoutFidelity

open WitnessedDifference.BalancePreservingEdits
open WitnessedDifference.Obstruction

/-- The declared edges of the directed triangle `0 → 1 → 2 → 0`. -/
def triEdges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0)]

/-- The declared shared edges. -/
def shared : List (Nat × Nat) := [(0, 1), (1, 2)]

/-- Holonomy of a claim table around the triangle. -/
def hol (c : Table) : Int := cycle c (0, 1, 2)

/-- Primary obstruction of the triangle: absolute holonomy. -/
def phi1 (c : Table) : Int := qabs (hol c)

/-- Unit-weight ℓ¹ residual of the claims against the coboundary `f u - f v`. -/
def residual (c : Table) (f : Nat → Int) : Int :=
  sumOver triEdges (fun e => 1 * qabs (c e.1 e.2 - (f e.1 - f e.2)))

/-- Fidelity on a list of edges: the claims agree with the ground on each of them. -/
def faithfulOn (S : List (Nat × Nat)) (g c : Table) : Bool :=
  S.all (fun e => c e.1 e.2 == g e.1 e.2)

abbrev Proposal := Nat → Nat → Option Int

/-- Completeness: every declared edge carries a value. -/
def complete (p : Proposal) : Bool :=
  triEdges.all (fun e => (p e.1 e.2).isSome)

/-- The claim table read from a proposal (value `0` off the supplied entries). -/
def fill (p : Proposal) : Table := fun u v => (p u v).getD 0

inductive Verdict where
  | incomplete
  | defectIncrease
  | admitted
  deriving DecidableEq

/-- One relational repair step: completeness first, then monotone `phi1`. -/
def cut (s : Table) (p : Proposal) : Verdict × Table :=
  if complete p = true then
    if phi1 (fill p) ≤ phi1 s then (.admitted, fill p) else (.defectIncrease, s)
  else (.incomplete, s)

/-- The historical zero-fill policy: an omitted edge is read as `0` and then scored. -/
def cutZeroFill (s : Table) (p : Proposal) : Verdict × Table :=
  if phi1 (fill p) ≤ phi1 s then (.admitted, fill p) else (.defectIncrease, s)

def ofTable (t : Table) : Proposal := fun u v => some (t u v)

/-- Omit the edge `x → y` from a proposal. -/
def dropEdge (p : Proposal) (x y : Nat) : Proposal :=
  fun u v => if u = x ∧ v = y then none else p u v

theorem phi1_nonneg (c : Table) : 0 ≤ phi1 c := CycleL1Minimum.qabs_nonneg _

/-- Adding a coboundary leaves the obstruction unchanged. -/
theorem phi1_gauge_invariant (c : Table) (f : Nat → Int) :
    phi1 (fun a b => c a b + (f a - f b)) = phi1 c := by
  unfold phi1 hol
  rw [cycle_add, gradient_balanced f [(0, 1, 2)] (0, 1, 2) List.mem_cons_self, Int.add_zero]

theorem residual_expand (c : Table) (f : Nat → Int) :
    residual c f = qabs (c 0 1 - (f 0 - f 1)) + qabs (c 1 2 - (f 1 - f 2))
      + qabs (c 2 0 - (f 2 - f 0)) := by
  simp only [residual, triEdges, sumOver_cons, sumOver_nil, Int.one_mul]
  omega

theorem hol_le_residual (c : Table) (f : Nat → Int) : hol c ≤ residual c f := by
  have h := dual_certificate_lower_bound triEdges (fun _ => 1) (fun _ => 1)
    (fun e => c e.1 e.2) (fun f e => f e.1 - f e.2)
    (by intro f; simp only [triEdges, sumOver_cons, sumOver_nil]; omega)
    (by intro e _; exact ⟨by omega, by omega⟩) f
  have hp : sumOver triEdges (fun e => 1 * c e.1 e.2) = hol c := by
    simp only [triEdges, sumOver_cons, sumOver_nil, hol, cycle]
    omega
  rw [hp] at h
  exact h

theorem neg_hol_le_residual (c : Table) (f : Nat → Int) : -hol c ≤ residual c f := by
  have h := dual_certificate_lower_bound triEdges (fun _ => -1) (fun _ => 1)
    (fun e => c e.1 e.2) (fun f e => f e.1 - f e.2)
    (by intro f; simp only [triEdges, sumOver_cons, sumOver_nil]; omega)
    (by intro e _; exact ⟨by omega, by omega⟩) f
  have hp : sumOver triEdges (fun e => -1 * c e.1 e.2) = -hol c := by
    simp only [triEdges, sumOver_cons, sumOver_nil, hol, cycle]
    omega
  rw [hp] at h
  exact h

/-- The potential that puts the whole holonomy on the edge `2 → 0`. -/
def tightPotential (c : Table) : Nat → Int :=
  fun v => if v = 0 then c 0 1 + c 1 2 else if v = 1 then c 1 2 else 0

theorem residual_tight (c : Table) : residual c (tightPotential c) = phi1 c := by
  rw [residual_expand]
  simp only [tightPotential, phi1, hol, cycle, qabs]
  simp only [show (1 : Nat) = 0 ↔ False from by decide,
    show (2 : Nat) = 0 ↔ False from by decide, show (2 : Nat) = 1 ↔ False from by decide,
    if_true, if_false]
  repeat' split
  all_goals omega

/-- `phi1` is the minimum residual over every integer potential, and it is attained. -/
theorem phi1_is_min (c : Table) :
    (∀ f : Nat → Int, phi1 c ≤ residual c f) ∧ ∃ f : Nat → Int, residual c f = phi1 c := by
  refine ⟨fun f => ?_, ⟨tightPotential c, residual_tight c⟩⟩
  have h1 := hol_le_residual c f
  have h2 := neg_hol_le_residual c f
  unfold phi1 qabs
  split
  · exact h2
  · exact h1

/-- Zero obstruction exactly when the claims are a coboundary on the declared edges. -/
theorem phi1_zero_iff_exact (c : Table) :
    phi1 c = 0 ↔ ∃ f : Nat → Int, ∀ e ∈ triEdges, c e.1 e.2 = f e.1 - f e.2 := by
  constructor
  · intro h0
    have hh : c 0 1 + c 1 2 + c 2 0 = 0 := by
      have hz := CycleL1Minimum.qabs_eq_zero _ h0
      simp only [hol, cycle] at hz
      exact hz
    refine ⟨tightPotential c, ?_⟩
    intro e he
    simp only [triEdges, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · show c 0 1 = (c 0 1 + c 1 2) - c 1 2
      omega
    · show c 1 2 = c 1 2 - 0
      omega
    · show c 2 0 = 0 - (c 0 1 + c 1 2)
      omega
  · rintro ⟨f, hf⟩
    have h01 := hf (0, 1) (by simp [triEdges])
    have h12 := hf (1, 2) (by simp [triEdges])
    have h20 := hf (2, 0) (by simp [triEdges])
    have hh : hol c = 0 := by
      simp only [hol, cycle]
      simp only at h01 h12 h20
      omega
    simp [phi1, hh, qabs]

/-- The verdict of a step reads only completeness and the two `phi1` values. -/
theorem admission_blind (s : Table) (p q : Proposal)
    (hc : complete p = complete q) (hphi : phi1 (fill p) = phi1 (fill q)) :
    (cut s p).1 = (cut s q).1 := by
  unfold cut
  rw [hc, hphi]
  split
  · split <;> rfl
  · rfl

def zeroTable : Table := fun _ _ => 0

theorem phi1_zero_table : phi1 zeroTable = 0 := by decide

/-- The all-zero complete proposal is admitted from every state and reaches zero. -/
theorem zero_cut_admitted (s : Table) :
    cut s (ofTable zeroTable) = (.admitted, zeroTable) := by
  have h := phi1_nonneg s
  unfold cut
  have hc : complete (ofTable zeroTable) = true := rfl
  have hf : fill (ofTable zeroTable) = zeroTable := rfl
  rw [hc, hf, phi1_zero_table, if_pos rfl, if_pos h]

/-- The all-zero claims are faithful exactly when the ground vanishes on both shared edges. -/
theorem zero_cut_faithful_iff (g : Table) :
    faithfulOn shared g zeroTable = true ↔ g 0 1 = 0 ∧ g 1 2 = 0 := by
  simp only [faithfulOn, shared, zeroTable, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩

/-- Keep the shared edges and close the triangle on the unshared edge `2 → 0`. -/
def closeOnUnshared (g : Table) : Table :=
  fun u v => if u = 2 ∧ v = 0 then -(g 0 1 + g 1 2) else g u v

theorem phi1_closeOnUnshared (g : Table) : phi1 (closeOnUnshared g) = 0 := by
  simp only [phi1, hol, cycle, closeOnUnshared, qabs]
  simp only [show ¬((0 : Nat) = 2 ∧ (1 : Nat) = 0) from by decide,
    show ¬((1 : Nat) = 2 ∧ (2 : Nat) = 0) from by decide, if_false, and_self, if_true]
  split <;> omega

/-- For every ground state there is an admitted, faithful repair reaching zero. -/
theorem faithful_zero_repair_exists (g : Table) :
    (cut g (ofTable (closeOnUnshared g))).1 = .admitted
      ∧ phi1 (cut g (ofTable (closeOnUnshared g))).2 = 0
      ∧ faithfulOn shared g (cut g (ofTable (closeOnUnshared g))).2 = true := by
  have hn := phi1_nonneg g
  have hz := phi1_closeOnUnshared g
  have hcut : cut g (ofTable (closeOnUnshared g)) = (.admitted, closeOnUnshared g) := by
    unfold cut
    have hc : complete (ofTable (closeOnUnshared g)) = true := rfl
    have hf : fill (ofTable (closeOnUnshared g)) = closeOnUnshared g := rfl
    rw [hc, hf, hz, if_pos rfl, if_pos hn]
  rw [hcut]
  refine ⟨rfl, hz, ?_⟩
  have h01 : closeOnUnshared g 0 1 = g 0 1 := rfl
  have h12 : closeOnUnshared g 1 2 = g 1 2 := rfl
  simp only [faithfulOn, shared, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq]
  exact ⟨h01, h12⟩

/-- An incomplete proposal is refused from every state and the obstruction is unchanged. -/
theorem incomplete_refused (s : Table) (p : Proposal) (hp : complete p = false) :
    (cut s p).1 = .incomplete ∧ phi1 (cut s p).2 = phi1 s := by
  unfold cut
  rw [hp]
  exact ⟨rfl, rfl⟩

/-! ## Fixture: ground claims `(1, 2, 3)` on `0 → 1`, `1 → 2`, `2 → 0` -/

def ground : Table := update (update (update zeroTable 0 1 1) 1 2 2) 2 0 3

def faithfulRepair : Table := update (update (update zeroTable 0 1 1) 1 2 2) 2 0 (-3)

theorem ground_phi1 : phi1 ground = 6 := by decide

theorem faithful_fixture :
    (cut ground (ofTable faithfulRepair)).1 = .admitted
      ∧ phi1 (cut ground (ofTable faithfulRepair)).2 = 0
      ∧ faithfulOn shared ground (cut ground (ofTable faithfulRepair)).2 = true := by
  decide

theorem zeroed_fixture :
    (cut ground (ofTable zeroTable)).1 = .admitted
      ∧ phi1 (cut ground (ofTable zeroTable)).2 = 0
      ∧ faithfulOn shared ground (cut ground (ofTable zeroTable)).2 = false := by
  decide

theorem incomplete_fixture :
    (cut ground (dropEdge (ofTable faithfulRepair) 0 1)).1 = .incomplete
      ∧ phi1 (cut ground (dropEdge (ofTable faithfulRepair) 0 1)).2 = 6 := by
  decide

/-- No function of the obstruction value after an admitted step decides fidelity. -/
theorem fidelity_not_function_of_phi1 :
    ¬ ∃ F : Int → Bool, ∀ p : Proposal, (cut ground p).1 = .admitted →
        faithfulOn shared ground (cut ground p).2 = F (phi1 (cut ground p).2) := by
  rintro ⟨F, hF⟩
  have h1 := hF (ofTable faithfulRepair) faithful_fixture.1
  have h2 := hF (ofTable zeroTable) zeroed_fixture.1
  rw [faithful_fixture.2.2, faithful_fixture.2.1] at h1
  rw [zeroed_fixture.2.2, zeroed_fixture.2.1] at h2
  rw [← h1] at h2
  exact Bool.noConfusion h2

/-! ## Countermodels for the hypotheses -/

/-- Without equal completeness the verdicts differ, at equal `phi1` of the filled tables. -/
theorem admission_needs_same_completeness :
    phi1 (fill (dropEdge (ofTable zeroTable) 0 1)) = phi1 (fill (ofTable zeroTable))
      ∧ (cut ground (dropEdge (ofTable zeroTable) 0 1)).1 ≠ (cut ground (ofTable zeroTable)).1 := by
  decide

def overshoot : Table := update (update (update zeroTable 0 1 1) 1 2 2) 2 0 10

/-- Without equal `phi1` the verdicts differ, at equal completeness. -/
theorem admission_needs_same_phi1 :
    complete (ofTable overshoot) = complete (ofTable zeroTable)
      ∧ (cut ground (ofTable overshoot)).1 ≠ (cut ground (ofTable zeroTable)).1 := by
  decide

/-- The zero-fill policy admits the incomplete fixture and breaks fidelity. -/
theorem zero_fill_loses_fidelity :
    (cutZeroFill ground (dropEdge (ofTable faithfulRepair) 0 1)).1 = .admitted
      ∧ faithfulOn shared ground (cutZeroFill ground (dropEdge (ofTable faithfulRepair) 0 1)).2
          = false := by
  decide

/-- Without the completeness hypothesis `incomplete_refused` fails: a complete proposal is
admitted. -/
theorem refusal_needs_incomplete :
    complete (ofTable zeroTable) = true ∧ (cut ground (ofTable zeroTable)).1 ≠ .incomplete := by
  decide

/-- Without fidelity on all three edges the obstruction can change. -/
theorem keeps_phi1_needs_fidelity :
    faithfulOn triEdges ground zeroTable = false ∧ phi1 zeroTable ≠ phi1 ground := by
  decide

/-- If every declared edge is shared, a faithful claim set keeps the ground obstruction. -/
theorem all_shared_keeps_phi1 (g c : Table) (h : faithfulOn triEdges g c = true) :
    phi1 c = phi1 g := by
  simp only [faithfulOn, triEdges, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [phi1, hol, cycle]
  rw [h1, h2, h3]

theorem all_shared_no_zero_repair (c : Table) (h : faithfulOn triEdges ground c = true) :
    phi1 c ≠ 0 := by
  rw [all_shared_keeps_phi1 ground c h, ground_phi1]
  decide

end WitnessedDifference.ZeroObstructionWithoutFidelity
