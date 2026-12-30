import Gln.AnabelianGeometry.Foundations.Parts.Part03
import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.WordCharacter

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {A : Type} [CommRing A] {q : ℕ} [NeZero q] {ι : Type} [Fintype ι]

def DigitWordValue (q : ℕ) : List (ι → ℕ) → ι → ℕ
  | [] => 0
  | d :: u => d + q • DigitWordValue q u

theorem foldl_psi_eq_iterate_digitWordValue (D : PsiSemilinearData.Dat A q) (H : ι → A) (hH : ∀ j, D.si (H j) = H j ^ q)
    (u : List (ι → ℕ)) (a : A) :
    u.foldl (fun c d => PsiSemilinearData.psi D ((∏ j, H j ^ d j) * c)) a =
      (PsiSemilinearData.psi D)^[u.length] ((∏ j, H j ^ DigitWordValue q u j) * a) := by
  have hs := SemilinearSection.semi_holds
  unfold PsiSemilinearData.Semi at hs
  induction u generalizing a with
  | nil => simp [DigitWordValue]
  | cons d u ih =>
    rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]
    congr 1
    have e : (∏ j, H j ^ DigitWordValue q (d :: u) j) = D.si (∏ j, H j ^ DigitWordValue q u j) * ∏ j, H j ^ d j := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, hH j, ← pow_mul, ← pow_add]
      congr 1
      show d j + q * DigitWordValue q u j = q * DigitWordValue q u j + d j
      ring
    rw [e, mul_assoc, (hs _ _ D _ 0 _).2]

theorem digitWordValue_eq (u : List (ι → ℕ)) (i : ι) :
    DigitWordValue q u i = ∑ pos : Fin u.length, u.get pos i * q ^ (pos : ℕ) := by
  induction u with
  | nil => simp [DigitWordValue]
  | cons d u ih =>
    show DigitWordValue q (d :: u) i = ∑ pos : Fin (u.length + 1), (d :: u).get pos i * q ^ (pos : ℕ)
    rw [Fin.sum_univ_succ]
    simp only [DigitWordValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, List.get_eq_getElem,
      Fin.val_zero, pow_zero, mul_one, Fin.val_succ, List.getElem_cons_succ, List.getElem_cons_zero,
      Finset.mul_sum, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun pos _ => ?_
    ring

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))

def ToModelLevel (κ : ℕ) (x : Gt.A κ) : Gt.toModel.A κ := x

end

end Hzk
end G
end PadicSections
