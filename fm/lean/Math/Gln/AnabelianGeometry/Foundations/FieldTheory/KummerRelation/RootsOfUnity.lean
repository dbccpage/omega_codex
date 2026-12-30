import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Statements

namespace PadicSections
namespace G

theorem card_coprime_prime_of_cast_ne_zero {ka : Type} [Field ka] [Finite ka] {l : ℕ} (hl : l.Prime)
    (hl0 : (l : ka) ≠ 0) : Nat.Coprime (Nat.card ka) l := by
  have := Fintype.ofFinite ka
  obtain ⟨n, hp, hq⟩ := FiniteField.card ka (ringChar ka)
  rw [Nat.card_eq_fintype_card, hq]
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
  intro h
  have : l = ringChar ka := (Nat.prime_dvd_prime_iff_eq hl hp).1 h
  exact hl0 (by rw [this]; exact ringChar.Nat.cast_ringChar)

theorem mem_constSet_of_pow_prime_pow_eq_one {ka L : Type} [Field ka] [Finite ka] [Field L] {l : ℕ} (hl : l.Prime)
    (hl0 : (l : ka) ≠ 0) {x : L} {a : ℕ} (hx : x ^ (l ^ a) = 1) : x ∈ constSet ka L := by
  refine ⟨Nat.totient (l ^ a), Nat.totient_pos.2 (pow_pos hl.pos a), ?_⟩
  have hc : Nat.Coprime (Nat.card ka) (l ^ a) := (card_coprime_prime_of_cast_ne_zero hl hl0).pow_right a
  have hm : Nat.card ka ^ Nat.totient (l ^ a) % (l ^ a) = 1 % (l ^ a) :=
    Nat.ModEq.pow_totient hc
  rw [← Nat.div_add_mod (Nat.card ka ^ Nat.totient (l ^ a)) (l ^ a), pow_add, pow_mul, hx,
    one_pow, one_mul, hm]
  rcases Nat.lt_or_ge 1 (l ^ a) with h | h
  · rw [Nat.mod_eq_of_lt h, pow_one]
  · have h1 : l ^ a = 1 := le_antisymm h (Nat.one_le_pow _ _ hl.pos)
    rw [h1, pow_one] at hx
    rw [h1, hx]
    simp

theorem mem_constantExtension_of_mem_constSet {ka K : Type} [Finite ka] [Field K] {x : AlgebraicClosure K}
    (hx : x ∈ constSet ka (AlgebraicClosure K)) : x ∈ ConstantFieldCompositum₃ ka K :=
  IntermediateField.subset_adjoin K _ hx

theorem mem_proL_of_mem_constantFieldCompositum {ka K : Type} [Finite ka] [Field K] (l : ℕ) {x : AlgebraicClosure K}
    (hx : x ∈ ConstantFieldCompositum₃ ka K) : x ∈ M ka K l := by
  rw [IntermediateField.mem_restrictScalars]
  simpa using (proL ka K l).algebraMap_mem ⟨x, hx⟩

theorem isPrimitiveRoot_pow_succ_of_pow_eq₂ {L : Type} [Field L] {l : ℕ} (hl : l.Prime) {u w : L} {a : ℕ}
    (ha : 1 ≤ a) (hu : IsPrimitiveRoot u (l ^ a)) (hw : w ^ l = u) :
    IsPrimitiveRoot w (l ^ (a + 1)) := by
  have := Fact.mk hl
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_prime_pow
  · intro h
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h2 : u ^ (l ^ b) = 1 := by rw [← hw, ← pow_mul, ← pow_succ']; exact h
    exact absurd (hu.dvd_of_pow_eq_one _ h2)
      ((Nat.pow_dvd_pow_iff_le_right hl.one_lt).not.2 (by omega))
  · rw [pow_succ', pow_mul, hw, hu.pow_eq_one]

theorem ksRoots : MaxProLCompatibleRootsOfUnityExist := by
  intro l ka K _ _ _ _ hl hl0
  have : NeZero (l : K) :=
    ⟨by rw [← map_natCast (algebraMap ka K)]; exact (map_ne_zero _).2 hl0⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) l
  let w : ℕ → AlgebraicClosure K := fun n =>
    Nat.rec (motive := fun _ => AlgebraicClosure K) ξ
      (fun _ v => Classical.choose (IsAlgClosed.exists_pow_nat_eq v hl.pos)) n
  have hws : ∀ n, w (n + 1) ^ l = w n := fun n =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (w n) hl.pos)
  have hwp : ∀ n, IsPrimitiveRoot (w n) (l ^ (n + 1)) := by
    intro n
    induction n with
    | zero => show IsPrimitiveRoot ξ (l ^ (0 + 1)); simpa using hξ
    | succ n ih => exact isPrimitiveRoot_pow_succ_of_pow_eq₂ hl (by omega) ih (hws n)
  let zL : ℕ → AlgebraicClosure K := fun a => match a with
    | 0 => 1
    | n + 1 => w n
  have hz : ∀ a, IsPrimitiveRoot (zL a) (l ^ a) := by
    intro a
    cases a with
    | zero => simp [zL]
    | succ n => exact hwp n
  have hzs : ∀ a, zL (a + 1) ^ l = zL a := by
    intro a
    cases a with
    | zero => simpa [zL, w] using hξ.pow_eq_one
    | succ n => exact hws n
  refine ⟨fun a => ⟨zL a, mem_proL_of_mem_constantFieldCompositum l (mem_constantExtension_of_mem_constSet (mem_constSet_of_pow_prime_pow_eq_one hl hl0
    (hz a).pow_eq_one))⟩, fun a => ⟨?_, ?_⟩⟩
  · exact IsPrimitiveRoot.of_map_of_injective (f := (M ka K l).val) (hz a)
      (M ka K l).val.injective
  · exact Subtype.ext (hzs a)

end G
end PadicSections
