import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G

open Polynomial

open Classical in
noncomputable def UnitCharExtendZero {k : Type} [Field k] (te : kˣ →* ℂˣ) (x : k) : ℂ :=
  if h : x = 0 then 0 else ((te (Units.mk0 x h) : ℂˣ) : ℂ)

def CharSumOverBinomialRoots : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (te : kˣ →* ℂˣ), Function.Injective te →
    ∀ (a Q D d e : ℕ), 1 ≤ a → Q = p ^ a → 1 ≤ d → d ≤ D → HE.IsFactorialSplittingExponent p D Q e →
    ∀ c : kˣ, c ^ (Q - 1) = 1 →
      (((X ^ d - C (c : k)).roots.map (UnitCharExtendZero te)).sum =
        if d ∣ e then (d : ℂ) * ((te c : ℂˣ) : ℂ) ^ (e / d) else 0)

end G
end PadicSections
