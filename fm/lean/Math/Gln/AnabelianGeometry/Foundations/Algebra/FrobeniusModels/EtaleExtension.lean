import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator

noncomputable section

namespace PadicSections
namespace G
namespace StableImageTrace

open Polynomial

def EtaleExtensionFrobeniusDecomposition : Prop :=
  ∀ (A0 : Type) [CommRing A0] (p f : ℕ) [NeZero (p ^ f)], p.Prime → 1 ≤ f → IsNilpotent (p : A0) →
    ∀ D : PsiSemilinearData.Dat A0 (p ^ f), (∀ a, ∃ b, D.si a - a ^ (p ^ f) = p * b) →
    ∀ F : A0[X], F.Monic → IsUnit (aeval (AdjoinRoot.root F) (derivative F)) →
    ∃ si' : AdjoinRoot F →+* AdjoinRoot F,
      (∀ a, si' (AdjoinRoot.of F a) = AdjoinRoot.of F (D.si a)) ∧
      (∃ b, si' (AdjoinRoot.root F) - AdjoinRoot.root F ^ (p ^ f) = p * b) ∧
      Function.Bijective (fun b : Fin (p ^ f) → AdjoinRoot F =>
        ∑ i, si' (b i) * AdjoinRoot.of F D.y ^ (i : ℕ)) ∧
      ∀ n : ℕ, LinearIndependent A0 (fun l : Fin F.natDegree => si'^[n] (AdjoinRoot.root F ^ (l : ℕ))) ∧
        Submodule.span A0 (Set.range fun l : Fin F.natDegree =>
          si'^[n] (AdjoinRoot.root F ^ (l : ℕ))) = ⊤

end StableImageTrace
end G
end PadicSections
