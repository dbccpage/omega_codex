import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G

theorem exists_isPrimitiveRoot_of_isAlgClosed₄ {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n)
    (h : (n : k) ≠ 0) : ∃ ζ : k, IsPrimitiveRoot ζ n := by
  haveI : NeZero (n : k) := ⟨h⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n k) (by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 hn).ne')
  exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.1 hζ⟩

def iteratedRootSeq {k : Type} [Field k] (ζ : k) (r : k → k) : ℕ → k
  | 0 => 1
  | 1 => ζ
  | (a + 2) => r (iteratedRootSeq ζ r (a + 1))

theorem exists_compatible_roots_of_unity₂ {k : Type} [Field k] [IsAlgClosed k] (l : ℕ) (hl : l.Prime)
    (h : (l : k) ≠ 0) : ∃ z : ℕ → k, twRoots k l z := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed₄ hl.pos (by simpa using h)
  have hr : ∀ x : k, ∃ y, y ^ l = x := fun x => IsAlgClosed.exists_pow_nat_eq x hl.pos
  choose r hr using hr
  haveI := Fact.mk hl
  refine ⟨iteratedRootSeq ζ r, ?_⟩
  have key : ∀ a : ℕ, IsPrimitiveRoot (iteratedRootSeq ζ r (a + 1)) (l ^ (a + 1)) ∧
      iteratedRootSeq ζ r (a + 1) ^ l = iteratedRootSeq ζ r a := by
    intro a
    induction a with
    | zero => exact ⟨by simpa [iteratedRootSeq] using hζ, by simpa [iteratedRootSeq] using hζ.pow_eq_one⟩
    | succ a ih =>
      have e : iteratedRootSeq ζ r (a + 2) ^ l = iteratedRootSeq ζ r (a + 1) := hr _
      refine ⟨?_, e⟩
      rw [IsPrimitiveRoot.iff_orderOf]
      apply orderOf_eq_prime_pow
      · rw [pow_succ' l a, pow_mul, e]
        exact ih.1.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hl.ne_zero)
          (pow_lt_pow_right₀ hl.one_lt (Nat.lt_succ_self a))
      · rw [pow_succ' l (a + 1), pow_mul, e]; exact ih.1.pow_eq_one
  intro a
  cases a with
  | zero => exact ⟨by simpa [iteratedRootSeq] using (IsPrimitiveRoot.one : IsPrimitiveRoot (1 : k) 1),
      (key 0).2⟩
  | succ a => exact ⟨(key a).1, (key (a + 1)).2⟩

end G
end PadicSections

end
