import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G
namespace HE

theorem exists_pow_eq_self_on_rootsField {F : Type} [Field F] (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    [CharP F p] (b : ℕ) : ∃ N, 1 ≤ N ∧ ∀ x ∈ rootsField F l b, x ^ (p ^ N) = x := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨Nat.totient (l ^ b), Nat.totient_pos.mpr (pow_pos hl.pos b), ?_⟩
  have hmod : p ^ Nat.totient (l ^ b) ≡ 1 [MOD l ^ b] :=
    Nat.ModEq.pow_totient (Nat.Coprime.pow_right b ((Nat.coprime_primes hp hl).mpr hpl))
  have hle : rootsField F l b ≤ (iterateFrobenius F p (Nat.totient (l ^ b))).eqLocusField
      (RingHom.id F) := by
    rw [rootsField, Subfield.closure_le]
    intro r hr
    simp only [Set.mem_setOf_eq] at hr
    show iterateFrobenius F p _ r = r
    rw [iterateFrobenius_def, pow_eq_pow_mod _ hr, hmod, ← pow_eq_pow_mod _ hr, pow_one]
  intro x hx
  have := hle hx
  exact this

theorem rootsField_finite {F : Type} [Field F] (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    [CharP F p] (b : ℕ) : (rootsField F l b : Set F).Finite := by
  obtain ⟨N, hN, h⟩ := exists_pow_eq_self_on_rootsField p l hp hl hpl b (F := F)
  have h1 : 1 < p ^ N := Nat.one_lt_pow (by omega) hp.one_lt
  refine (Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero F h1)).subset ?_
  intro x hx
  simp [h x hx]

variable {K : Type} [Field K] (p : ℕ) (D : Datum K)

theorem rootsField_mem_constants (l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] (b : ℕ) :
    ∀ x ∈ rootsField D.Om l b, x ∈ algebraicConstants p D := by
  obtain ⟨N, hN, h⟩ := exists_pow_eq_self_on_rootsField p l hp hl hpl b (F := D.Om)
  exact fun x hx => ⟨N, hN, h x hx⟩

variable {p D}

theorem exists_level_ring_containing_finite (hE : EvAx p D) {S : Set D.Om} (hS : S.Finite) (i0 : ℕ) :
    ∃ j, i0 ≤ j ∧ ∀ x ∈ S, x ∈ D.R j := by
  classical
  choose f hf using hE.2.1
  refine ⟨max i0 (hS.toFinset.sup f), le_max_left _ _, fun x hx => ?_⟩
  have h1 : f x ≤ hS.toFinset.sup f := Finset.le_sup (hS.mem_toFinset.mpr hx)
  exact hE.1 (h1.trans (le_max_right _ _)) (hf x)

end HE
end G
end PadicSections
