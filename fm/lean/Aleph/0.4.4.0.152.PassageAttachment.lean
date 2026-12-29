import Aleph.«0.4.4.0.126.StableContent»
import Aleph.«0.4.4.0.58.GraphGenesis»
import Aleph.«0.4.4.0.63.Horizon»

/-!
# Aleph.«0.4.4.0.152.PassageAttachment»

AuthorityEffect: None.

Relocated from `0.2.4.0.9.PassageAttachment.lean`.

Restates `fm/lean/AnomalonCosmos/U0/PassageAttachment.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.1.3.0.1.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

set_option autoImplicit false

namespace OmegaCodexEschaton.PassageAttachment
open PrimitivePassage Attachment GraphGenesis

/-- A derivation records the menu membership or the live, in-range attachment
at its own state. The natural index counts supplied attachment blocks. -/
inductive PassageTrace : PState → Nat → PState → Prop where
  | idle (s) : PassageTrace s 0 s
  | respond {s t b k} (hb : b ∈ nextFamilyP s)
      (tail : PassageTrace (replayP b s) k t) : PassageTrace s k t
  | attach {s t p k} (hw : WFStores s) (hl : s.halted = false) (hp : p < s.occ.length)
      (tail : PassageTrace (replayP (upBlock s p) s) k t) : PassageTrace s (k+1) t

/-- All four graph-store lengths grow by precisely the number of attachments.
No schedule, parent selector, or existence of any positive-length trace is assumed. -/
theorem graph_growth_exact {s t : PState} {k} (h : PassageTrace s k t) :
    t.occ.length = s.occ.length + k ∧ t.asserted.length = s.asserted.length + k ∧
    t.wit.length = s.wit.length + k ∧ t.prot.length = s.prot.length + k := by
  induction h with
  | idle => simp
  | respond hb _ ih =>
    obtain ⟨ho, ha, hw, hp⟩ := nextFamilyP_block_fixes_graph _ _ hb
    simpa only [ho, ha, hw, hp] using ih
  | attach hw hl hp _ ih =>
    obtain ⟨_, ho, ha, hwit, hpr⟩ := graph_growth_is_supplied _ hw hl _ hp
    obtain ⟨a, b, c, d⟩ := ih
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- A trace containing no attachments preserves the four lists themselves. -/
theorem stores_fixed_of_zero {s t : PState} {k} (h : PassageTrace s k t) :
    k = 0 → GraphStoresFixed s t := by
  induction h with
  | idle => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | respond hb _ ih =>
    intro hk
    obtain ⟨a,b,c,d⟩ := nextFamilyP_block_fixes_graph _ _ hb
    obtain ⟨e,f,g,h⟩ := ih hk
    exact ⟨e.trans a, f.trans b, g.trans c, h.trans d⟩
  | attach => intro h; cases h

theorem stores_fixed_iff {s t : PState} {k} (h : PassageTrace s k t) :
    GraphStoresFixed s t ↔ k = 0 := by
  refine ⟨fun hf => ?_, stores_fixed_of_zero h⟩
  have hlen := (graph_growth_exact h).1
  rw [hf.1] at hlen
  omega

/-- Total Boolean gate readings; the undeclared case supplies a vacuously
true zero reading. The observation gates cannot both be false. -/
theorem passage_gates (s : PState) (i j : Nat) :
    obstP s i j = (retainedP s i j && protectedP s i j && declaredP s && zeroDeclP s i j) ∧
    (declaredP s || zeroDeclP s i j) = true :=
  ⟨obstP_factors s i j, obs_gates_not_both_false s i j⟩

/-- Every offered response to the concrete blind pair resolves its obstruction
with its exact four graph stores intact. The menu has two members. -/
theorem two_internal_repairs :
    obstP blindPair 0 1 = true ∧ (nextFamilyP blindPair).length = 2 ∧
    ∀ b ∈ nextFamilyP blindPair,
      obstP (replayP b blindPair) 0 1 = false ∧ GraphStoresFixed blindPair (replayP b blindPair) := by
  obtain ⟨active, menu, resolves, fixes, _⟩ := growth_demand_not_obstruction_consequence
  exact ⟨active, by rw [menu]; rfl, fun b hb => ⟨resolves b hb, fixes b hb⟩⟩

/-- The other archived generator supplies its own schedule at every horizon. -/
theorem represented_stages (k : Nat) :
    Represented.WF (Represented.worldAt k) ∧ Represented.quiescentB (Represented.worldAt k) = true :=
  ⟨Horizon.worldAt_wf k, Horizon.worldAt_quiescent k⟩

end OmegaCodexEschaton.PassageAttachment

#print axioms OmegaCodexEschaton.PassageAttachment.PassageTrace
#print axioms OmegaCodexEschaton.PassageAttachment.PassageTrace.idle
#print axioms OmegaCodexEschaton.PassageAttachment.PassageTrace.respond
#print axioms OmegaCodexEschaton.PassageAttachment.PassageTrace.attach
#print axioms OmegaCodexEschaton.PassageAttachment.graph_growth_exact
#print axioms OmegaCodexEschaton.PassageAttachment.stores_fixed_of_zero
#print axioms OmegaCodexEschaton.PassageAttachment.stores_fixed_iff
#print axioms OmegaCodexEschaton.PassageAttachment.passage_gates
#print axioms OmegaCodexEschaton.PassageAttachment.two_internal_repairs
#print axioms OmegaCodexEschaton.PassageAttachment.represented_stages
