import Aleph.«0.2.3.1.1.TransformationDescent»
import Aleph.«0.8.1.0.7.LastLiteralAppend»

/-!
# Literal retention under word contexts

Campaign source: Discovery/PartitionAppendObstruction.lean at
a2c2f1b4a79d8e17366a97be9cce8bcc37ae1ebd.
The partition is the index word of the canonical last-literal certificate.
AuthorityEffect: None.
-/

namespace Aleph.FiniteReport.IR

open Aleph.Discovery.TransformationDescent

abbrev partitionWord (w : List Nat) := (normalizeColumn w).word

theorem partition_length (w : List Nat) : (partitionWord w).length = w.length := by
  simp [normalizeColumn_word]

/-- Positions have the same partition label exactly when their literals agree. -/
theorem partition_eq_iff_literal (w : List Nat) (i j : Nat)
    (hi : i < w.length) (hj : j < w.length) :
    (partitionWord w)[i]'(by simpa [partition_length] using hi) =
      (partitionWord w)[j]'(by simpa [partition_length] using hj) ↔ w[i] = w[j] := by
  generalize hd : (normalizeColumn w).dict = d
  have label (k : Nat) (hk : k < w.length) :
      (partitionWord w)[k]'(by simpa [partition_length] using hk) = d.idxOf w[k] := by
    simp [normalizeColumn_word, hd]
  rw [label i hi, label j hj]
  have mem (k : Nat) (hk : k < w.length) : w[k] ∈ d := by
    rw [← hd, normalizeColumn_dict, mem_lastOccurrences]
    exact List.getElem_mem hk
  constructor
  · intro h
    have read (k : Nat) (hk : k < w.length) : d[d.idxOf w[k]]? = some w[k] := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (mem k hk)),
        List.getElem_idxOf]
    exact Option.some.inj ((read i hi).symm.trans ((congrArg (fun k => d[k]?) h).trans (read j hj)))
  · exact congrArg d.idxOf

private theorem append_probe (w : List Nat) (a i : Nat) (hi : i < w.length) :
    (partitionWord (w ++ [a]))[i]'(by simp [partition_length]; omega) =
      (partitionWord (w ++ [a]))[w.length]'(by simp [partition_length]) ↔ w[i] = a := by
  have probe := partition_eq_iff_literal (w ++ [a]) i w.length
    (by simp; omega) (by simp)
  simpa [List.getElem_append_left hi] using probe

/-- The base partition and all one-literal append observations recover the word. -/
theorem append_observations_eq_iff (u v : List Nat) :
    (partitionWord u = partitionWord v ∧
      ∀ a, partitionWord (u ++ [a]) = partitionWord (v ++ [a])) ↔ u = v := by
  constructor
  · rintro ⟨base, reports⟩
    have len : u.length = v.length := by simpa [partition_length] using congrArg List.length base
    apply List.ext_getElem len
    intro i hi hj
    have hu := (append_probe u u[i] i hi).mpr rfl
    have eqAt (l : List Nat) (j : Nat) (h : j < l.length) : l[j]? = some l[j] :=
      List.getElem?_eq_getElem h
    have obs := congrArg (fun l : List Nat => l[i]? = l[u.length]?) (reports u[i])
    have hu' : (partitionWord (u ++ [u[i]]))[i]? =
        (partitionWord (u ++ [u[i]]))[u.length]? := by
      rw [eqAt _ _ (by simp [partition_length]; omega), eqAt _ _ (by simp [partition_length]), hu]
    rw [obs, len] at hu'
    rw [eqAt _ _ (by simp [partition_length]; omega), eqAt _ _ (by simp [partition_length])] at hu'
    exact ((append_probe v u[i] i hj).mp (Option.some.inj hu')).symm
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

theorem word_context_equiv_iff (u v : List Nat) :
    BehavioralEquiv partitionWord WordContextFamily u v ↔ u = v := by
  constructor
  · intro h
    apply (append_observations_eq_iff u v).mp
    exact ⟨h id wordContext_id, fun a => h _ ⟨[], [a], rfl⟩⟩
  · rintro rfl
    exact fun _ _ => rfl

/-- An adequate refinement retains literal identity without assuming a storage model. -/
theorem adequate_partition_refinement_injective {R : Type} (report : List Nat → R)
    (refines : ∀ u v, report u = report v → partitionWord u = partitionWord v)
    (append : ∀ a : Nat, Adequate report (· ++ [a])) {u v : List Nat}
    (eq : report u = report v) : u = v :=
  (append_observations_eq_iff u v).mp ⟨refines _ _ eq, fun a => refines _ _ (append a _ _ eq)⟩

theorem partition_append_obstruction :
    O partitionWord (fun w => partitionWord (w ++ [7])) [7] [8] := ⟨rfl, by decide⟩

theorem partition_prepend_obstruction :
    O partitionWord (fun w => partitionWord (7 :: w)) [7] [8] := ⟨rfl, by decide⟩

theorem no_partition_append_decoder :
    ¬ Descends partitionWord (· ++ [7]) :=
  obstruction_blocks_descent _ _ partition_append_obstruction

theorem no_partition_prepend_decoder :
    ¬ Descends partitionWord (7 :: ·) :=
  obstruction_blocks_descent _ _ partition_prepend_obstruction

#print axioms partition_append_obstruction
#print axioms partition_prepend_obstruction
#print axioms no_partition_append_decoder
#print axioms no_partition_prepend_decoder
#print axioms combine_normalizeColumn
#print axioms combine_reconstructs
#print axioms partition_eq_iff_literal
#print axioms append_observations_eq_iff
#print axioms word_context_equiv_iff
#print axioms adequate_partition_refinement_injective

end Aleph.FiniteReport.IR
