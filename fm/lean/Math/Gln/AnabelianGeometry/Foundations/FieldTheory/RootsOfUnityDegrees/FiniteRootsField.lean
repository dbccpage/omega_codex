import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open Polynomial in
theorem finite_setOf_pow_eq_self₂ {F : Type} [Field F] (q : ℕ) (hq : 1 < q) :
    {x : F | x ^ q = x}.Finite := by
  classical
  have hne : (X ^ q - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq
  refine ((X ^ q - X : F[X]).roots.toFinset.finite_toSet).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx
  simp [Multiset.mem_toFinset, mem_roots hne, hx]

theorem card_rootsField_eq_pow_and_dvd_sub_one (F : Type) [Field F] (p l b : ℕ) [hp : Fact p.Prime] [CharP F p]
    (hl : l.Prime) (hpl : p ≠ l) (z : F) (hz : IsPrimitiveRoot z (l ^ b)) :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.card (HE.rootsField F l b) = p ^ n ∧ l ^ b ∣ p ^ n - 1 := by
  set N := Nat.totient (l ^ b)
  have hcop : Nat.Coprime p (l ^ b) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hp.out hl).2 hpl)
  have hE : l ^ b ∣ p ^ N - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1 (Nat.ModEq.pow_totient hcop).symm
  have hle : HE.rootsField F l b ≤ RingHom.eqLocusField (iterateFrobenius F p N) (RingHom.id F) := by
    refine Subfield.closure_le.2 fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    show iterateFrobenius F p N x = x
    rw [iterateFrobenius_def]
    obtain ⟨c, hc⟩ := hE
    have h1 : 1 ≤ p ^ N := Nat.one_le_pow _ _ hp.out.pos
    calc x ^ p ^ N = x ^ (p ^ N - 1) * x := by
          rw [← pow_succ]; congr 1; omega
      _ = x := by rw [hc, pow_mul, hx, one_pow, one_mul]
  have hq : 1 < p ^ N := Nat.one_lt_pow (Nat.totient_pos.2 (pow_pos hl.pos _)).ne' hp.out.one_lt
  have hfin : (HE.rootsField F l b : Set F).Finite :=
    (finite_setOf_pow_eq_self₂ (F := F) (p ^ N) hq).subset fun x hx => by
      have := hle hx
      simpa [RingHom.eqLocusField, iterateFrobenius_def] using this
  have : Finite (HE.rootsField F l b) := hfin.to_subtype
  let _ : Fintype (HE.rootsField F l b) := Fintype.ofFinite _
  obtain ⟨n, -, hn⟩ := FiniteField.card (HE.rootsField F l b) p
  have hzm : z ∈ HE.rootsField F l b := Subfield.subset_closure hz.pow_eq_one
  set y : HE.rootsField F l b := ⟨z, hzm⟩
  have hy0 : y ≠ 0 := fun h => hz.ne_zero (pow_ne_zero _ hl.ne_zero) (congrArg Subtype.val h)
  have hyo : orderOf y = l ^ b := by
    rw [← orderOf_injective (HE.rootsField F l b).subtype.toMonoidHom Subtype.val_injective y]
    exact hz.eq_orderOf.symm
  have hdvd : l ^ b ∣ Fintype.card (HE.rootsField F l b) - 1 := by
    rw [← hyo]; exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one y hy0)
  refine ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn], by rwa [hn] at hdvd⟩

end G
end PadicSections

end
