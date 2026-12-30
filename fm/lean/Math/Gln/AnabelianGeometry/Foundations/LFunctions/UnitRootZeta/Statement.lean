import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Defs
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.FunctionFieldStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements

namespace PadicSections
namespace G

open PadicSections.B

def ZetaProductOverUnits : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p al e : ℕ), p.Prime →
    CharP k p → 1 ≤ al → 1 ≤ e → IsFunField k F →
    ∀ (s : ConstantPreservingAut₃ k F), (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ (al * e)))) →
    (∀ r : ℕ, 1 ≤ r → {P : HPlace k F | (HPlace.push s)^[r] P = P}.Finite) →
    ∀ C : Set (HPlace k F), C.Finite → C.Nonempty → (∀ P, HPlace.push s P ∈ C ↔ P ∈ C) →
    ∀ D S : HDiv k F, (∀ V, S V = 0 ∨ S V = 1) → S ≠ 0 → (∀ V, S V = 0 → D V = 0) →
      (∀ P, S (HPlace.push s P) = S P) → (∀ P, D (HPlace.push s P) = D P) → 0 < D.deg →
    ∀ H : F, H ∈ LSp (((p ^ al - 1 : ℕ) : ℤ) • D - S) → s.σ H = H →
    ∀ (T : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D) (r : ℕ), IsFrobeniusPowerOperator C D (p ^ al) H T → stableRank k T = r →
    (∃ α : Multiset kˣ, Multiset.card α = r ∧ α.prod ^ (p ^ al - 1) = 1 ∧
      ∀ (j : ℕ) (sj : ConstantPreservingAut₃ k F), 1 ≤ j → sj.σ = s.σ ^ j →
        grdZeta sj S (H ^ ((p ^ (al * e * j) - 1) / (p ^ al - 1))) =
          (α.map (fun a => (1 : PowerSeries k) - PowerSeries.C ((a : k) ^ j) * PowerSeries.X)).prod) ∧
    ∀ (Phi : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D) (ι : Type) (b : Module.Basis ι k (DualCohomologyQuotient k C D)) (i0 : ι),
      (∀ f : F, Phi (Submodule.Quotient.mk f) = Submodule.Quotient.mk (s.σ f)) →
      (∀ i, Phi (b i) = b i) → T (b i0) = b i0 → (∀ i, i ≠ i0 → T (b i) = 0) →
      grdZeta s S (H ^ ((p ^ (al * e) - 1) / (p ^ al - 1))) = 1 - PowerSeries.X

end G
end PadicSections
