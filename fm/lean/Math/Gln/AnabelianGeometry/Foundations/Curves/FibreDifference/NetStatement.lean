import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.BihomogeneousPrime

noncomputable section

namespace PadicSections
namespace G

def NetLevelSubgroupLemma : Prop :=
  ∀ (k : Type) [Field k] [Infinite k] (A' : Type) [AddCommGroup A'] (A0 : AddSubgroup A')
    (cc : A' → Prop) (t : (Fin 3 → k) → A') (N : VectorNetData k), (∀ s, t s ∈ A0) →
    (∀ c ∈ A0, ∃ T : Set (MvPolynomial (Fin 3) k),
      ∀ s, N.Red s → (cc (c + t s) ↔ ∀ h ∈ T, MvPolynomial.eval s h = 0)) →
    {de : A' | de ∈ A0 ∧ ∀ c ∈ A0, cc c → cc (c + de)}.Finite →
    (∃ (q : MvPolynomial (Fin 3) k) (Sg : Set A'), q ≠ 0 ∧ Sg.Finite ∧
      ∀ s, MvPolynomial.eval s q ≠ 0 → t s ∈ Sg) →
    {c : k | ¬ N.Red ![-c, 1, 0]}.Finite →
    ∃ c c' : k, c ≠ c' ∧ N.Red ![-c, 1, 0] ∧ N.Red ![-c', 1, 0] ∧ t ![-c, 1, 0] = t ![-c', 1, 0]

end G
end PadicSections

end
