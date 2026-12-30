import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionPsiAdditivity

open PsiSemilinearData

section Gen

variable {A : Type} [CommRing A] {q : ℕ} [NeZero q]

theorem psi_rep (D : Dat A q) (c : Fin q → A) :
    psi D (∑ i, D.si (c i) * D.y ^ (i : ℕ)) = c ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩ := by
  unfold psi
  have h := (Equiv.ofBijective _ D.dec).symm_apply_apply c
  simp only [Equiv.ofBijective_apply] at h
  rw [h]

theorem psi_add (D : Dat A q) (a a' : A) : psi D (a + a') = psi D a + psi D a' :=
  (SemilinearSection.semi_holds A q D a a' 0).1

theorem psi_frobenius_mul₂ (D : Dat A q) (a b : A) : psi D (D.si b * a) = b * psi D a :=
  (SemilinearSection.semi_holds A q D a a b).2

theorem psi_zero (D : Dat A q) : psi D 0 = 0 := by
  have h := psi_frobenius_mul₂ D 0 0
  simpa using h

theorem psi_sum {ι : Type} (D : Dat A q) (s : Finset ι) (g : ι → A) :
    psi D (∑ i ∈ s, g i) = ∑ i ∈ s, psi D (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, psi_add, ih]

end Gen

variable {k0 : Type} [Field k0] {q : ℕ} [NeZero q]

theorem psi_X (D : Dat (RatFunc k0) q) (hF : AddL.IsRatFuncFrobeniusDecomposition D) (k e : ℕ) (he : e < q) :
    psi D (RatFunc.X ^ k / RatFunc.X ^ e) =
      if (k + q - e) % q = 0 then RatFunc.X ^ ((k + q - e) / q - 1) else 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set m := k + q - e with hm
  have hX : (RatFunc.X : RatFunc k0) ≠ 0 := RatFunc.X_ne_zero
  have hs : m % q < q := Nat.mod_lt _ hq
  have h1 : (RatFunc.X : RatFunc k0) ^ k / RatFunc.X ^ e =
      D.si (RatFunc.X ^ (m / q) / RatFunc.X) * D.y ^ (m % q) := by
    rw [hF.1, hF.2, div_pow, ← pow_mul]
    have hkm : k + q = m + e := by omega
    rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hX) (pow_ne_zero _ hX),
      ← pow_add, ← pow_add, ← pow_add, Nat.div_add_mod', hkm]
  have h2 : D.si (RatFunc.X ^ (m / q) / RatFunc.X) * D.y ^ (m % q) =
      ∑ i : Fin q, D.si ((Pi.single (⟨m % q, hs⟩ : Fin q) (RatFunc.X ^ (m / q) / RatFunc.X) :
        Fin q → RatFunc k0) i) * D.y ^ (i : ℕ) := by
    rw [Finset.sum_eq_single (⟨m % q, hs⟩ : Fin q)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, psi_rep]
  by_cases h0 : m % q = 0
  · rw [if_pos h0]
    have hi : 1 ≤ m / q := by
      have hdm : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
      rw [h0, add_zero] at hdm
      rcases Nat.eq_zero_or_pos (m / q) with h | h
      · rw [h, mul_zero] at hdm; omega
      · exact h
    have : (⟨0, hq⟩ : Fin q) = ⟨m % q, hs⟩ := Fin.ext h0.symm
    rw [this, Pi.single_eq_same]
    rw [div_eq_iff hX, ← pow_succ, Nat.sub_add_cancel hi]
  · rw [if_neg h0]
    have : (⟨0, hq⟩ : Fin q) ≠ ⟨m % q, hs⟩ := fun h => h0 (congrArg Fin.val h).symm
    rw [Pi.single_apply, if_neg this]

end DecompositionPsiAdditivity
end G
end PadicSections
