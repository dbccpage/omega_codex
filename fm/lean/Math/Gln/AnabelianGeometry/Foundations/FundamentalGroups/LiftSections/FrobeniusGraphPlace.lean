import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem ringChar_prime_of_twFrob {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph) :
    (ringChar k).Prime := by
  obtain ⟨⟨d, hd, hQ⟩, -, -, hc, -⟩ := hph
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h | h
  · exact h
  · exfalso
    have h0 := hc 0
    rw [h, zero_pow (by omega)] at hQ
    subst hQ
    simp at h0

theorem two_le_frobenius_exponent {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph) :
    2 ≤ Q := by
  obtain ⟨d, hd, hQ⟩ := hph.1
  have hp := (ringChar_prime_of_twFrob hph).two_le
  rw [hQ]
  calc 2 ≤ ringChar k := hp
    _ = ringChar k ^ 1 := (pow_one _).symm
    _ ≤ ringChar k ^ d := Nat.pow_le_pow_right (by omega) hd

variable [Algebra k A] [IsScalarTower k L A]

theorem exists_ringHom_eq_frobenius_symm_pow (hk : IsAlgClosed k) {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    (hph : twFrob Q ph) :
    ∃ xi : twT k L A l S →+* A, (∀ y, xi y = ((ph.symm y : twT k L A l S) : A) ^ Q) ∧
      ∀ c : k, xi (algebraMap L _ (algebraMap k L c)) = algebraMap k A c := by
  have hp := ringChar_prime_of_twFrob hph
  obtain ⟨⟨d, hd, hQ⟩, -, -, hc, -⟩ := hph
  haveI : CharP k (ringChar k) := ringChar.charP k
  haveI : CharP A (ringChar k) := charP_of_injective_algebraMap (algebraMap k A).injective _
  haveI : ExpChar A (ringChar k) := ExpChar.prime hp
  let xi : twT k L A l S →+* A := (iterateFrobenius A (ringChar k) d).comp
    ((algebraMap (twT k L A l S) A).comp (ph.symm : twT k L A l S →+* twT k L A l S))
  have hxi : ∀ y, xi y = ((ph.symm y : twT k L A l S) : A) ^ Q := by
    intro y
    simp [xi, iterateFrobenius_def, hQ]
  refine ⟨xi, hxi, fun c => ?_⟩
  have hQ0 : Q ≠ 0 := by rw [hQ]; exact pow_ne_zero _ hp.ne_zero
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hQ0)
  have e : ph.symm (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c') := by
    rw [RingEquiv.symm_apply_eq, hc c', ← map_pow, ← map_pow, hc']
  rw [hxi, e, ← hc', map_pow]
  simp [IsScalarTower.algebraMap_apply k L A]

end

end G
end PadicSections

end
