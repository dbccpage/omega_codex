import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeNormalFormStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.WordCoefficients

namespace PadicSections
namespace MagnusRankThree
namespace LetterLeftMultiplication

open PadicSections.MagnusFiltration

variable {g : ℕ} (hg : 1 ≤ g) (C : SL g → SL g → ℤ)

def xf : SL g := (⟨0, hg⟩, false)

def xt : SL g := (⟨0, hg⟩, true)

noncomputable def F : List (SL g) → IntWordComb (SL g)
  | [] => Finsupp.single [xf hg] 1
  | c :: w => if c = xt hg then
      Finsupp.mapDomain (List.cons (xt hg)) (F w) +
        ∑ a : SL g, ∑ b : SL g, Finsupp.single (a :: b :: w) (C a b)
    else Finsupp.single (xf hg :: c :: w) 1

noncomputable def Lw (a : SL g) (w : List (SL g)) : IntWordComb (SL g) :=
  if a = xf hg then F hg C w else Finsupp.single (a :: w) 1

noncomputable def L (a : SL g) : Module.End ℤ (IntWordComb (SL g)) :=
  Finsupp.linearCombination ℤ (Lw hg C a)

theorem L_single (a : SL g) (w : List (SL g)) (c : ℤ) :
    L hg C a (Finsupp.single w c) = c • Lw hg C a w := by
  simp [L, Finsupp.linearCombination_single]

theorem L_ne {a : SL g} (ha : a ≠ xf hg) : L hg C a = Finsupp.lmapDomain ℤ ℤ (List.cons a) := by
  apply Finsupp.lhom_ext
  intro w c
  rw [L_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Lw, if_neg ha,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem xt_ne_xf : xt hg ≠ xf hg := by simp [xt, xf]

end LetterLeftMultiplication
end MagnusRankThree
end PadicSections
