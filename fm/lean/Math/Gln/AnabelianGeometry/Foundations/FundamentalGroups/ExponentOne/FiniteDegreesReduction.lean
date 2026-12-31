import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.RamifiedCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.DegreeExistence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.FrobeniusDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.UnramifiedPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameRelation.Reduction

noncomputable section

namespace PadicSections
namespace G

def FinitePointsOverConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : HE.Cl (RatFunc (ZMod p))), c ∈ HE.kSet (K := RatFunc (ZMod p)) p →
    {w : ValuationSubring (HE.kz (F := ZMod p) p) | ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w ∧
        W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c) < 1}.Finite

def FinitePointsOverInfinity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    {w : ValuationSubring (HE.kz (F := ZMod p) p) | ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w ∧
        1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p))}.Finite

def FrobeniusOfResidueDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ v : ValuationSubring K', ∃ n : ℕ, 1 ≤ n ∧
      ∀ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ → HE.below s = v → ∃ ph : HE.GK K', HE.Fr p ph s n

theorem iterate_on_constants_of_actsOnConstantsWithDegree {p : ℕ} [Fact p.Prime] (g : HE.GK (RatFunc (ZMod p))) (e : ProfiniteInteger)
    (he : ActsOnConstantsWithDegree p g e) (L : ℕ) (hL : 0 < L) (c : HE.Cl (RatFunc (ZMod p)))
    (hck : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hc : c ^ (p ^ L) = c) : (g ^ L) c = c := by
  have h1 : g c = c ^ (p ^ (e.1 ⟨L, hL⟩).val) := he ⟨L, hL⟩ c hck hc
  have h2 : ∀ j : ℕ, (g ^ j) c = c ^ (p ^ ((e.1 ⟨L, hL⟩).val * j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h1, ← pow_mul, ← pow_add]
      congr 2; ring
  rw [h2 L, mul_comm]
  exact pow_pow_mul_eq_self₅ p L c hc _

end G
end PadicSections
