import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.CorollaryStatements

noncomputable section

namespace PadicSections
namespace G
namespace CompatiblePrimitiveRootsExistence

variable {F : Type} [Field F] [IsAlgClosed F]

private lemma step (l : ℕ) (hl : l.Prime) (m : ℕ) (x : F) (hx : IsPrimitiveRoot x (l ^ (m + 1))) :
    ∃ z : F, IsPrimitiveRoot z (l ^ (m + 2)) ∧ z ^ l = x := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x hl.pos
  refine ⟨z, ?_, hz⟩
  have h1 : z ^ l ^ (m + 1 + 1) = 1 := by
    rw [pow_succ', pow_mul, hz, hx.pow_eq_one]
  have h2 : ¬ z ^ l ^ (m + 1) = 1 := by
    rw [pow_succ', pow_mul, hz]
    exact hx.pow_ne_one_of_pos_of_lt (pow_pos hl.pos m).ne' (Nat.pow_lt_pow_right hl.one_lt (Nat.lt_succ_self m))
  have ho := orderOf_eq_prime_pow h2 h1
  have := IsPrimitiveRoot.orderOf z
  rw [ho] at this
  exact this

private lemma first (l : ℕ) (hl : l.Prime) [CharZero F] : ∃ z : F, IsPrimitiveRoot z (l ^ (0 + 1)) := by
  have : NeZero (l : F) := ⟨by exact_mod_cast hl.ne_zero⟩
  have hd : (Polynomial.cyclotomic l F).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 hl.pos).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨z, ?_⟩
  rw [zero_add, pow_one]
  exact (Polynomial.isRoot_cyclotomic_iff).1 hz

end CompatiblePrimitiveRootsExistence

open CompatiblePrimitiveRootsExistence in
theorem existsCompatiblePrimitiveRoots_holds : ExistsCompatiblePrimitiveRoots := by
  intro l hl K _ _
  have : CharZero (HE.Cl K) := inferInstance
  let F := HE.Cl K
  let seq : (m : ℕ) → {x : F // IsPrimitiveRoot x (l ^ (m + 1))} := fun m =>
    Nat.rec (motive := fun m => {x : F // IsPrimitiveRoot x (l ^ (m + 1))})
      ⟨Classical.choose (first (F := F) l hl), Classical.choose_spec (first (F := F) l hl)⟩
      (fun k y => ⟨Classical.choose (step l hl k y.1 y.2), (Classical.choose_spec (step l hl k y.1 y.2)).1⟩) m
  let ze : ℕ → F := fun m => Nat.casesOn m 1 (fun k => (seq k).1)
  refine ⟨ze, ?_⟩
  intro b
  cases b with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [ze]
    · show (seq 0).1 ^ l = 1
      have h0 : (seq 0).1 ^ (l ^ (0 + 1)) = 1 := (seq 0).2.pow_eq_one
      simpa using h0
  | succ k =>
    refine ⟨(seq k).2, ?_⟩
    show (seq (k + 1)).1 ^ l = (seq k).1
    exact (Classical.choose_spec (step l hl k (seq k).1 (seq k).2)).2

end G
end PadicSections
