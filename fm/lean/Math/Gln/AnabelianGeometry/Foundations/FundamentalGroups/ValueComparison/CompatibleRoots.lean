import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.InertiaFixesRoots

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleRootSystems

variable {A : Type} [Field A] [IsAlgClosed A]

theorem primStep {l : ℕ} (hl : l.Prime) {c : ℕ} {x y : A} (hy : IsPrimitiveRoot y (l ^ (c + 1)))
    (hxy : x ^ l = y) : IsPrimitiveRoot x (l ^ (c + 2)) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  have h1 : x ^ (l ^ (c + 2)) = 1 := by
    rw [pow_succ' l (c + 1), pow_mul, hxy]; exact hy.pow_eq_one
  obtain ⟨j, hj, hord⟩ := (Nat.dvd_prime_pow hl).1 (orderOf_dvd_of_pow_eq_one h1)
  rw [hord]
  by_contra hne
  have hjle : j ≤ c + 1 := by
    rcases Nat.lt_or_ge j (c + 2) with h | h
    · omega
    · exact absurd (by rw [le_antisymm hj h]) hne
  have h2 : x ^ (l ^ (c + 1)) = 1 := by
    have hd : orderOf x ∣ l ^ (c + 1) := hord ▸ pow_dvd_pow l hjle
    exact orderOf_dvd_iff_pow_eq_one.1 hd
  have h3 : y ^ (l ^ c) = 1 := by rw [← hxy, ← pow_mul, ← pow_succ']; exact h2
  have h4 := (hy.pow_eq_one_iff_dvd (l ^ c)).1 h3
  have h5 := Nat.le_of_dvd (pow_pos hl.pos _) h4
  have h6 := Nat.pow_lt_pow_right hl.one_lt (by omega : c < c + 1)
  omega

noncomputable def seq {l : ℕ} (hl : 0 < l) (z1 : A) : ℕ → A
  | 0 => 1
  | 1 => z1
  | c + 2 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (seq hl z1 (c + 1)) hl)

theorem seq_spec {l : ℕ} (hl : l.Prime) (z1 : A) (hz1 : IsPrimitiveRoot z1 l) :
    ∀ c, IsPrimitiveRoot (seq hl.pos z1 c) (l ^ c) ∧ seq hl.pos z1 (c + 1) ^ l = seq hl.pos z1 c
  | 0 => ⟨by simpa [seq] using IsPrimitiveRoot.one, by simpa [seq] using hz1.pow_eq_one⟩
  | 1 => ⟨by simpa [seq] using hz1,
      Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (seq hl.pos z1 1) hl.pos)⟩
  | c + 2 => ⟨primStep hl (seq_spec hl z1 hz1 (c + 1)).1 (seq_spec hl z1 hz1 (c + 1)).2,
      Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (seq hl.pos z1 (c + 2)) hl.pos)⟩

theorem compat (p l : ℕ) [Fact p.Prime] [CharP A p] (hl : l.Prime) (hpl : p ≠ l) :
    ∃ ζ : ℕ → A, ∀ c, IsPrimitiveRoot (ζ c) (l ^ c) ∧ ζ (c + 1) ^ l = ζ c := by
  haveI : NeZero (l : A) := ⟨fun h => hpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1
    ((CharP.cast_eq_zero_iff A p l).1 h))⟩
  obtain ⟨z1, hz1⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A l
  exact ⟨seq hl.pos z1, seq_spec hl z1 hz1⟩

noncomputable def compatibleRoots {l : ℕ} (hl : 0 < l) (h : A) : ℕ → A
  | 0 => h
  | c + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (compatibleRoots hl h c) hl)

theorem compatibleRoots_succ_pow {l : ℕ} (hl : 0 < l) (h : A) (c : ℕ) : compatibleRoots hl h (c + 1) ^ l = compatibleRoots hl h c :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (compatibleRoots hl h c) hl)

theorem compatibleRoots_pow {l : ℕ} (hl : 0 < l) (h : A) : ∀ c, compatibleRoots hl h c ^ (l ^ c) = h
  | 0 => by simp [compatibleRoots]
  | c + 1 => by rw [pow_succ', pow_mul, compatibleRoots_succ_pow, compatibleRoots_pow hl h c]

end CompatibleRootSystems
end G
end PadicSections
