import Aleph.«1.2.0.0.47.TorsorAndOperations»
import Aleph.«1.1.0.0.4.BridgeObligationReductions»

namespace WitnessedDifference.BinaryWindowCost
open OmegaCodex.TorsorAndOperations WitnessedDifference.BridgeObligationReductions

def ThreeReadings (n : Nat) := ∃ read : List Bool → Fin 3,
  ∀ t, ∃ w, w.length=n ∧ read w=t

theorem minimum_two_fields (n : Nat) : ThreeReadings n ↔ 2 ≤ n := by
  constructor
  · rintro ⟨read, covers⟩
    cases n with
    | zero =>
      have all (t : Fin 3) : read [] = t := by
        obtain ⟨w,len,h⟩ := covers t
        exact List.length_eq_zero_iff.mp len ▸ h
      exact False.elim ((by decide : (0 : Fin 3) ≠ 1) ((all 0).symm.trans (all 1)))
    | succ k =>
      cases k with
      | zero =>
        have no := (pair_quotient_fin3_uniqueness_vs_single_bool_surjection_obstruction
          (fun b => read [b]) 0 0 0 0).1
        apply False.elim
        apply no
        intro t
        obtain ⟨w,len,h⟩ := covers t
        cases w with
        | nil => contradiction
        | cons b tail =>
          have nil := List.length_eq_zero_iff.mp (Nat.succ.inj len)
          subst tail
          cases b with
          | false => exact Or.inl h
          | true => exact Or.inr h
      | succ k => omega
  · intro hn
    let read : List Bool → Fin 3
      | a::b::_ => pairToFin3 (a,b)
      | _ => 0
    refine ⟨read, fun t => ?_⟩
    obtain ⟨⟨a,b⟩,h⟩ := pairToFin3_surjective t
    exact ⟨a::b::List.replicate (n-2) false,by simp only [List.length_cons,List.length_replicate]; omega,h⟩

/-- A reflection-invariant ordered face value that changes sign on the same reflection
must vanish. A nonzero alternating sign therefore chooses orientation information. -/
theorem invariant_alternating_face_zero {V : Type} (read : V → V → V → Int) (a b c : V)
    (inv : read b a c = read a b c) (alt : read b a c = -read a b c) : read a b c=0 := by omega

end WitnessedDifference.BinaryWindowCost
