import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.ChebotarevWeilReciprocity

noncomputable section

namespace PadicSections
namespace G
namespace LineArithmeticStep

open HE

variable (p : ℕ) [Fact p.Prime]

abbrev kA : Set (RatFuncZModClosure p) := kSet (K := RatFunc (ZMod p)) p

def Conj (k' : Subfield (RatFuncZModClosure p)) (w₀ w : RatFuncZModClosure p) : Prop :=
  ∀ P : Polynomial (RatFuncZModClosure p), (∀ n, P.coeff n ∈ k') → P.eval w₀ = 0 → P.eval w = 0

def hv (g g' : Polynomial (RatFuncZModClosure p)) (z : RatFuncZModClosure p) : RatFuncZModClosure p :=
  g.eval z ^ g'.natDegree / g'.eval z ^ g.natDegree

def HasSplitMonicPair (l : ℕ) (k' : Subfield (RatFuncZModClosure p)) (N : Subgroup (RatFuncZModGaloisGroup p))
    (Si : Set (ValuationSubring (RatFunc (ZMod p)))) (w₀ : RatFuncZModClosure p) (w₁ : Option (RatFuncZModClosure p)) : Prop :=
  ∃ g g' : Polynomial (RatFuncZModClosure p), g.Monic ∧ g'.Monic ∧ 0 < g.natDegree ∧ 0 < g'.natDegree ∧
    (∀ n, g.coeff n ∈ k' ∧ g'.coeff n ∈ k') ∧
    (∀ c, (g * g').eval c = 0 → ∀ W : ValuationSubring (RatFuncZModClosure p), W.valuation (cX p - c) < 1 →
      W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) ∉ Si ∧
      DecompositionGroupsClosure p (W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))) ≤ N) ∧
    g.eval w₀ ≠ 0 ∧ g'.eval w₀ ≠ 0 ∧
    (∀ w ∈ w₁, g.eval w ≠ 0 ∧ g'.eval w ≠ 0) ∧
    ¬ COneLPart l (hv p g g' w₀) ((w₁.map (hv p g g')).getD 1)

def SplitMonicPairOfChebotarev : Prop :=
  WeakChebotarevFunctionField → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
    ∀ k' : Subfield (RatFuncZModClosure p), (k' : Set (RatFuncZModClosure p)) ⊆ kA p →
    (∀ a : ℕ, ∃ z ∈ k', IsPrimitiveRoot z (l ^ a)) →
    ∀ N : Subgroup (RatFuncZModGaloisGroup p), IsOpenNormalSubgroup N →
    ∀ Si : Set (ValuationSubring (RatFunc (ZMod p))), Si.Finite →
    ∀ w₀ ∈ kA p, ∀ w₁ : Option (RatFuncZModClosure p), (∀ w ∈ w₁, w ∈ kA p ∧ ¬ Conj p k' w₀ w) →
      HasSplitMonicPair p l k' N Si w₀ w₁

end LineArithmeticStep
end G
end PadicSections
