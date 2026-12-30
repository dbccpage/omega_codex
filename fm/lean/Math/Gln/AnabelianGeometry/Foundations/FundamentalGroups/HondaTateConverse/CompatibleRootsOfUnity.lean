import Mathlib

namespace PadicSections
namespace G

theorem exists_isPrimitiveRoot_pow_of_isAlgClosed {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl0 : (l : k) ≠ 0)
    (c : ℕ) : ∃ z : k, IsPrimitiveRoot z (l ^ c) := by
  have : NeZero (l : k) := ⟨hl0⟩
  have : IsSepClosed k := inferInstance
  exact HasEnoughRootsOfUnity.exists_primitiveRoot k (l ^ c)

theorem exists_primitiveRoot_succ_pow_prime_eq {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl : l.Prime)
    (hl0 : (l : k) ≠ 0) (c : ℕ) (z : k) (hz : IsPrimitiveRoot z (l ^ (c + 1))) :
    ∃ z' : k, IsPrimitiveRoot z' (l ^ (c + 2)) ∧ z' ^ l = z := by
  obtain ⟨w, hw⟩ := exists_isPrimitiveRoot_pow_of_isAlgClosed hl0 (c + 2)
  have hwl : IsPrimitiveRoot (w ^ l) (l ^ (c + 1)) := hw.pow (pow_pos hl.pos _) (by ring)
  have : NeZero (l ^ (c + 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨i, -, hi⟩ := hwl.eq_pow_of_pow_eq_one hz.pow_eq_one
  have hcop : Nat.Coprime i (l ^ (c + 1)) := by
    rw [← pow_mul] at hi
    have := hz
    rw [← hi, pow_mul] at this
    exact (hwl.pow_iff_coprime (pow_pos hl.pos _) i).1 this
  have hcop1 : Nat.Coprime i l := Nat.Coprime.coprime_dvd_right (dvd_pow_self l (by omega)) hcop
  refine ⟨w ^ i, hw.pow_of_coprime i (Nat.Coprime.pow_right _ hcop1), ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, hi]

theorem exists_compatible_primitiveRoots₃ {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl : l.Prime)
    (hl0 : (l : k) ≠ 0) : ∃ ζ : ℕ → k, (∀ c, IsPrimitiveRoot (ζ c) (l ^ c)) ∧
      ∀ c, ζ (c + 1) ^ l = ζ c := by
  let z1 : {z : k // IsPrimitiveRoot z (l ^ (0 + 1))} :=
    ⟨Classical.choose (exists_isPrimitiveRoot_pow_of_isAlgClosed hl0 (0 + 1)),
      Classical.choose_spec (exists_isPrimitiveRoot_pow_of_isAlgClosed hl0 (0 + 1))⟩
  let f : (c : ℕ) → {z : k // IsPrimitiveRoot z (l ^ (c + 1))} := fun c =>
    Nat.rec z1 (fun c z => ⟨Classical.choose (exists_primitiveRoot_succ_pow_prime_eq hl hl0 c z.1 z.2),
      (Classical.choose_spec (exists_primitiveRoot_succ_pow_prime_eq hl hl0 c z.1 z.2)).1⟩) c
  refine ⟨fun c => Nat.casesOn c 1 (fun c => (f c).1), ?_, ?_⟩
  · intro c
    cases c with
    | zero => simpa using IsPrimitiveRoot.one
    | succ c => exact (f c).2
  · intro c
    cases c with
    | zero =>
      show (f 0).1 ^ l = 1
      have := (f 0).2
      simpa using this.pow_eq_one
    | succ c =>
      show (f (c + 1)).1 ^ l = (f c).1
      exact (Classical.choose_spec (exists_primitiveRoot_succ_pow_prime_eq hl hl0 c (f c).1 (f c).2)).2

end G
end PadicSections
