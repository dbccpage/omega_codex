import Aleph.«0.3.4.0.0.LearnerRun»

/-!
# Pool bounds through memory drills

The supplied finite pool covers every need-distinct pair. Its distinct used indices
bound the ledger throughout the actual memory run.
-/

namespace Aleph.PoolRunBounds

open Aleph.LearnerRun (initialState initialPool poolLive poolLive_ledger_le_pool PoolIdxInv poolIdxInv_start poolLearn_idxInv learn live drill drill_preserves Agent MemSound memSound_start ofPool_ledger_le_pool ofPool_never_refuses poolLive_eq_live_ofPool featureAt climbFromEmptyPool gaps practiceReceipt memoryReceipt twoPasses receipt_unified_modes receipt_climb_from_empty_pool)
open Aleph.PoolRefusal (PoolAleph PoolVerdict poolLearn poolVerdict)
open Aleph.SeparatingLessons (Terms)
open Aleph.ActivePairLedger (pairsWith)
open Aleph.NeedLabelLedger (nodup_length_le_of_subset)
open Aleph.FinitePractice (world4 parity)

/-- Transport `TheAleph.PoolIdxInv` across one refusal-free `Terms.ofPool` step. -/
theorem learn_ofPool_idxInv {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (σ : _root_.Aleph.PoolRefusal.Aleph H) (e : H × H) (hInv : PoolIdxInv pool ⟨σ, []⟩) :
    PoolIdxInv pool ⟨learn (Terms.ofPool need pool cover) σ e, []⟩ := by
  have heq :
      poolLive need pool ⟨σ, []⟩ [e] = ⟨live (Terms.ofPool need pool cover) σ [e], []⟩ :=
    poolLive_eq_live_ofPool need pool cover [e] σ []
  have hp : PoolIdxInv pool (poolLive need pool ⟨σ, []⟩ [e]) :=
    poolLearn_idxInv need pool hInv e
  rw [heq] at hp
  exact hp

/-- Memory-agent drill under `Terms.ofPool`: retained ledger is bounded by `pool.length`. -/
theorem drill_ofPool_ledger_le_pool {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (W : List H) (xs : List H) (hxs : ∀ x ∈ xs, x ∈ W) :
    (drill (Terms.ofPool need pool cover) Agent.start xs).self.ledger.length ≤ pool.length := by
  have hInv : PoolIdxInv pool ⟨(drill (Terms.ofPool need pool cover) Agent.start xs).self, []⟩ :=
    drill_preserves (Terms.ofPool need pool cover) W
      (fun σ => PoolIdxInv pool ⟨σ, []⟩)
      (fun σ e _ _ h => learn_ofPool_idxInv need pool cover σ e h)
      xs hxs Agent.start (memSound_start _ W) (poolIdxInv_start pool)
  obtain ⟨idxs, hlen, hnd, hlt, _⟩ := hInv
  have hsub : idxs ⊆ List.range pool.length := fun k hk => List.mem_range.mpr (hlt k hk)
  have hbound := nodup_length_le_of_subset hnd hsub
  rw [List.length_range] at hbound
  exact Nat.le_trans (Nat.le_of_eq hlen.symm) hbound

#print axioms learn_ofPool_idxInv
#print axioms drill_ofPool_ledger_le_pool

end Aleph.PoolRunBounds
