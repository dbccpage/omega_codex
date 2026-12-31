import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.LetterOperators

namespace PadicSections
namespace MagnusRankThree
namespace LetterOperatorRelation

open PadicSections.MagnusFiltration PadicSections.MagnusRankThree.LetterLeftMultiplication

variable {g : ℕ} (hg : 1 ≤ g) (C : SL g → SL g → ℤ)

theorem ab_term (hC : ∀ a b, C a b ≠ 0 → a.1 ≠ ⟨0, hg⟩ ∧ b.1 ≠ ⟨0, hg⟩) (a b : SL g)
    (w : List (SL g)) (c : ℤ) :
    (C a b • (L hg C a * L hg C b)) (Finsupp.single w c) =
      Finsupp.single (a :: b :: w) (C a b * c) := by
  by_cases h : C a b = 0
  · simp [h]
  · obtain ⟨ha, hb⟩ := hC a b h
    have ha' : a ≠ xf hg := fun e => ha (by rw [e]; rfl)
    have hb' : b ≠ xf hg := fun e => hb (by rw [e]; rfl)
    rw [LinearMap.smul_apply, Module.End.mul_apply, L_ne hg C ha', L_ne hg C hb',
      Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul]

theorem rel (hC : ∀ a b, C a b ≠ 0 → a.1 ≠ ⟨0, hg⟩ ∧ b.1 ≠ ⟨0, hg⟩) :
    L hg C (xt hg) * L hg C (xf hg) - L hg C (xf hg) * L hg C (xt hg) +
      ∑ a : SL g, ∑ b : SL g, C a b • (L hg C a * L hg C b) = 0 := by
  apply Finsupp.lhom_ext
  intro w c
  have h1 : (L hg C (xt hg) * L hg C (xf hg)) (Finsupp.single w c) =
      c • Finsupp.mapDomain (List.cons (xt hg)) (F hg C w) := by
    rw [Module.End.mul_apply, L_single, Lw, if_pos rfl, L_ne hg C (xt_ne_xf hg), map_zsmul,
      Finsupp.lmapDomain_apply]
  have h2 : (L hg C (xf hg) * L hg C (xt hg)) (Finsupp.single w c) =
      c • (Finsupp.mapDomain (List.cons (xt hg)) (F hg C w) +
        ∑ a : SL g, ∑ b : SL g, Finsupp.single (a :: b :: w) (C a b)) := by
    rw [Module.End.mul_apply, L_ne hg C (xt_ne_xf hg), Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, L_single, Lw, if_pos rfl, F, if_pos rfl]
  have h3 : (∑ a : SL g, ∑ b : SL g, C a b • (L hg C a * L hg C b)) (Finsupp.single w c) =
      ∑ a : SL g, ∑ b : SL g, Finsupp.single (a :: b :: w) (C a b * c) := by
    simp only [LinearMap.sum_apply, ab_term hg C hC]
  rw [LinearMap.add_apply, LinearMap.sub_apply, h1, h2, h3, LinearMap.zero_apply, smul_add,
    Finset.smul_sum]
  simp only [Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, mul_comm c]
  abel

end LetterOperatorRelation
end MagnusRankThree
end PadicSections
