import Computation.BinaryCoding
import Aleph.«1.2.0.0.32.LocalStrategyCapacity»

namespace WitnessedDifference.SymmetricRepairMemory
open OmegaCodex.Computation.BinaryCoding OmegaCodex.LocalStrategyCapacity

/-- An actual pair of distinct histories of the specified length collides for any
encoder taking fewer than 2^k values on those histories. -/
theorem history_collision (k bound : Nat) (enc : List Bool → Nat)
    (hb : ∀ w : List Bool, w.length=k → enc w < bound) (small : bound < 2^k) :
    ∃ u v : List Bool, u.length=k ∧ v.length=k ∧ u≠v ∧ enc u=enc v := by
  obtain ⟨p,q,pq,hq,eq⟩ := collision_of_lt (2^k) bound (fun j => enc (toBits k j))
    (fun i _ => hb _ (toBits_length k i)) small
  have hp := Nat.lt_trans pq hq
  exact ⟨_,_,toBits_length ..,toBits_length ..,
    fun e => Nat.ne_of_lt pq (toBits_injective hp hq e),eq⟩

theorem faithful_memory_iff (k bound : Nat) :
    (∃ enc : List Bool → Nat, (∀ w, w.length=k → enc w < bound) ∧
      ∀ u v, u.length=k → v.length=k → enc u=enc v → u=v) ↔ 2^k ≤ bound := by
  constructor
  · rintro ⟨enc,hb,inj⟩
    by_cases le : 2^k ≤ bound
    · exact le
    · obtain ⟨u,v,hu,hv,ne,e⟩ := history_collision k bound enc hb (by omega)
      exact False.elim (ne (inj u v hu hv e))
  · intro le
    refine ⟨ofBits,?_,?_⟩
    · intro w hw
      have h := ofBits_lt w
      rw [hw] at h
      exact Nat.lt_of_lt_of_le h le
    · intro u v hu hv e
      have a := toBits_ofBits u
      have b := toBits_ofBits v
      rw [hu,e] at a
      rw [hv] at b
      exact a.symm.trans b

def rounds {S : Type} (update : S → S) (s : S) : Nat → S
  | 0 => s
  | k+1 => update (rounds update s k)

/-- State may include the graph, landmark names and all retained memory. Any deterministic
equivariant update preserves an initial symmetry through every number of rounds. -/
theorem indistinguishable_after_repairs {S V R : Type} (update rename : S → S)
    (shift : V → V) (report : S → V → R) (s : S) (fixed : rename s=s)
    (equivariant : ∀ t, rename (update t)=update (rename t))
    (observation : ∀ t x, report (rename t) (shift x)=report t x) (k : Nat) (v : V) :
    report (rounds update s k) (shift v) = report (rounds update s k) v := by
  have h : rename (rounds update s k) = rounds update s k := by
    induction k with
    | zero => exact fixed
    | succ k ih => exact (equivariant _).trans (congrArg update ih)
  have out := observation (rounds update s k) v
  rwa [h] at out

/-- Three sites on a directed triangle, rotated by one position. An initially
rotation-invariant repair state cannot give different reports at vertices zero and one. -/
theorem triangle_collision {S R : Type} (update rename : S → S) (report : S → Fin 3 → R)
    (s : S) (fixed : rename s=s) (equivariant : ∀ t, rename (update t)=update (rename t))
    (observation : ∀ t x, report (rename t) (x+1)=report t x) (k : Nat) :
    (0 : Fin 3) ≠ 1 ∧ report (rounds update s k) 1 = report (rounds update s k) 0 := by
  exact ⟨by decide, indistinguishable_after_repairs update rename (·+1) report s
    fixed equivariant observation k 0⟩

end WitnessedDifference.SymmetricRepairMemory
