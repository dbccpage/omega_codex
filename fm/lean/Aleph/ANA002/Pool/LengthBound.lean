/-!
This file defines a pool-index invariant on a mark track and states a `Nat`
bound: the number of used marks is at most `poolLength`.
AuthorityEffect: None.
Results hold on the feature pool and the mark track.
DAG section: aleph:sec_11A.
Restates aleph_001.lean lines 10164-10358.
-/

namespace Aleph.ANA002.Pool.LengthBound

abbrev poolLength {H : Type} (pool : List (H → Bool)) : Nat := pool.length

structure Track where
  marks : List Bool

def bare {H : Type} (pool : List (H → Bool)) : Track :=
  ⟨List.replicate (poolLength pool) false⟩

def PoolIdxInv {H : Type} (pool : List (H → Bool)) (σ : Track) : Prop :=
  σ.marks.length = poolLength pool

theorem poolIdxInv_bare {H : Type} (pool : List (H → Bool)) :
    PoolIdxInv pool (bare pool) := by
  simp [PoolIdxInv, bare, poolLength, List.length_replicate]

def usedCount : List Bool → Nat
  | [] => 0
  | true :: bs => usedCount bs + 1
  | false :: bs => usedCount bs

theorem usedCount_le : (bs : List Bool) → usedCount bs ≤ bs.length
  | [] => Nat.le_refl 0
  | true :: bs => by
    rw [usedCount, List.length_cons]
    have ih := usedCount_le bs
    omega
  | false :: bs => by
    rw [usedCount, List.length_cons]
    have ih := usedCount_le bs
    omega

def setUsed : List Bool → Nat → List Bool
  | [], _ => []
  | _ :: bs, 0 => true :: bs
  | b :: bs, k + 1 => b :: setUsed bs k

theorem setUsed_length : (bs : List Bool) → (k : Nat) → (setUsed bs k).length = bs.length
  | [], _ => rfl
  | _ :: bs, 0 => by simp [setUsed, List.length_cons]
  | b :: bs, k + 1 => by
    rw [setUsed, List.length_cons, List.length_cons, setUsed_length bs k]

def retain (σ : Track) (k : Nat) : Track :=
  ⟨setUsed σ.marks k⟩

theorem poolIdxInv_step {H : Type} (pool : List (H → Bool)) {σ : Track}
    (hInv : PoolIdxInv pool σ) (k : Nat) : PoolIdxInv pool (retain σ k) := by
  unfold PoolIdxInv retain at *
  rw [setUsed_length, hInv]

def learn {H : Type} (pool : List (H → Bool)) (σ : Track) (k? : Option Nat) : Track :=
  match k? with
  | some k => if k < poolLength pool then retain σ k else σ
  | none => σ

theorem poolIdxInv_learn_ofPool {H : Type} (pool : List (H → Bool)) (σ : Track)
    (k? : Option Nat) (hInv : PoolIdxInv pool σ) :
    PoolIdxInv pool (learn pool σ k?) := by
  cases k? with
  | none => simp [learn, hInv]
  | some k =>
    by_cases hk : k < poolLength pool
    · simp [learn, hk, poolIdxInv_step pool hInv k]
    · simp [learn, hk, hInv]

theorem ledger_le_poolLength {H : Type} {pool : List (H → Bool)} {σ : Track}
    (h : PoolIdxInv pool σ) : usedCount σ.marks ≤ poolLength pool := by
  have hle := usedCount_le σ.marks
  rwa [h] at hle

end Aleph.ANA002.Pool.LengthBound
