import Aleph.«1.2.0.0.32.LocalStrategyCapacity»
import Aleph.«0.4.4.0.103.19L57G1Quot»
import Derivation.Counting
import Derivation.TransitionTransport
import Derivation.CapacityBound
import Derivation.ObserverInventory
import Derivation.IsoCollapse

/-!
# Aleph.«0.3.5.0.7.WindowCapacity»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/WindowCapacity.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. LocalStrategyCapacity is not a lake root. It also imports pfp Derivation modules, which declare the same Derivation names as Aleph.«0.0.2.3.3.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

namespace OmegaCodexEschaton.WindowCapacity
open Derivation
open OmegaCodex.LocalStrategyCapacity

/-- Both owners read precisely the same ordered string of colours. -/
theorem window_agreement (colour : Nat → Nat) (i d : Nat) :
    CapacityBound.colourBall colour i d = colourBall colour i d := rfl

/-- A global factor through the frozen window restricts to the maintained
deep-interior locality condition on each finite chain. -/
theorem restrict_local {v colour : Nat → Nat} {d : Nat}
    (h : CapacityBound.ViewLocal v colour d) (n : Nat) : ViewLocal v colour d n := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun i _ _ => hg i⟩

/-- The pair is chosen from windows alone. Every reader of that same window,
even in an infinite indexed family with different output types, agrees there. -/
theorem shared_blind_pair {A : Type} {Report : A → Type}
    (colour : Nat → Nat) (view : (a : A) → Nat → Report a) (k d n : Nat)
    (hc : ∀ x, x ≤ n → colour x < k) (hl : ∀ a, ViewLocal (view a) colour d n)
    (hn : k ^ (2*d+1) + 2*d + 2 ≤ n) :
    ∃ i j, i < j ∧ d < i ∧ j + d < n ∧
      colourBall colour i d = colourBall colour j d ∧ ∀ a, view a i = view a j := by
  obtain ⟨i, j, hij, hi, hj, he⟩ := colour_window_collision colour k d n hc hn
  exact ⟨i, j, hij, hi, hj, he, fun a => local_view_blind (hl a) hi (by omega) (by omega) hj he⟩

/-- At depth zero two colours suffice for two deep sites to disagree. -/
theorem below_threshold :
    CapacityBound.ViewLocal (fun x : Nat => x % 2) (fun x => x % 2) 0 ∧
    (1 : Nat) % 2 ≠ 2 % 2 := by
  refine ⟨⟨fun xs => xs.headD 0, ?_⟩, by decide⟩
  intro i
  simp [CapacityBound.colourBall, SeparationCapacity.ball, List.range_succ]

/-- Post-processing a collapsed pair keeps the two quotient reports equal. -/
theorem postprocess_seed {β : Sort u} (f : Quot (collapseRel R2L) → β) :
    f (Quot.mk _ 0) = f (Quot.mk _ 1) := barrier_R2L f

/-- Count sampled states including the initial one. The strict condition
only compares adjacent samples already present in the list of L positions. -/
theorem bounded_samples (f : Nat → Nat) (L B : Nat)
    (hs : ∀ i, i + 1 < L → f i < f (i+1)) (hb : ∀ i, i < L → f i ≤ B) :
    L ≤ B + 1 := strict_bounded_length f L B hs hb

/-- An isomorphism transports collapse on the bounded data fibre. -/
theorem iso_preserves_reports {r s : Regime} (h : Iso r s) {x y : Nat}
    (hx : x < r.data) (hy : y < r.data) :
    collapsed s (h.dmap x) (h.dmap y) ↔ collapsed r x y := h.collapsed_transport hx hy

/-- A constant renaming can erase a separation. Even a permutation
preserving the eligible class need not preserve the least labelled pair. -/
theorem transport_controls :
    (collapsed (renameRegime (fun _ => 0) cmRegime) 0 0 ∧ ¬ collapsed cmRegime 0 1) ∧
    (collapsed regRegime 0 1 ∧ collapsed (renameRegimeR regSwap.f regRegime) 0 1 ∧
      mapReq regSwap.f (0, 1) ≠ (0, 1)) :=
  ⟨non_injective_does_not_transport, least_pair_selection_not_congruent⟩

/-- The nine supplied slots allow distinct witnesses on the same Bool carrier. -/
theorem inventory_choices :
    ObserverInventory.slotList.length = 9 ∧ ObserverInventory.zeroW ≠ ObserverInventory.oneW :=
  ⟨ObserverInventory.slot_count, ObserverInventory.witnesses_are_data.1⟩

end OmegaCodexEschaton.WindowCapacity

#print axioms OmegaCodexEschaton.WindowCapacity.window_agreement
#print axioms OmegaCodexEschaton.WindowCapacity.restrict_local
#print axioms OmegaCodexEschaton.WindowCapacity.shared_blind_pair
#print axioms OmegaCodexEschaton.WindowCapacity.below_threshold
#print axioms OmegaCodexEschaton.WindowCapacity.postprocess_seed
#print axioms OmegaCodexEschaton.WindowCapacity.bounded_samples
#print axioms OmegaCodexEschaton.WindowCapacity.iso_preserves_reports
#print axioms OmegaCodexEschaton.WindowCapacity.transport_controls
#print axioms OmegaCodexEschaton.WindowCapacity.inventory_choices
