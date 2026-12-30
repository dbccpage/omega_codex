import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Defs
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.CartierOperatorDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def DualTraceFormulaSetting (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ)
    (s : ConstantPreservingAut₃ k F) (C : Set (HPlace k F)) : Prop :=
  p.Prime ∧ CharP k p ∧ 1 ≤ a ∧ IsFunField k F ∧
    (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ a))) ∧
    (∀ r : ℕ, 1 ≤ r → {P : HPlace k F | (HPlace.push s)^[r] P = P}.Finite) ∧
    C.Finite ∧ C.Nonempty ∧ (∀ P, HPlace.push s P ∈ C ↔ P ∈ C)

def grdFr {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (Q : ℕ) (H f : F) : F :=
  H * (s.σ.symm f) ^ Q

def grdDet2 {k F : Type} [Field k] [Field F] [Algebra k F] (C : Set (HPlace k F)) (D : HDiv k F)
    (op : F → F) : PowerSeries k :=
  open Classical in
  if h : FiniteDimensional k (DualCohomologyQuotient k C D) ∧ ∃ A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D,
      ∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (op f) then
    haveI := h.1
    ((LinearMap.charpoly h.2.choose).reverse : PowerSeries k)
  else 0

def AddOrbitPreservesAdmissible : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ (P : HPlace k F) (n : ℕ),
      GrdIsOrb s S P n → CartierTraceAdmissible p a s (S + grdOrb s P n) (D + grdOrb s P n) H ∧
        (D + grdOrb s P n).deg = D.deg + n

def ZetaAddOrbit : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ (P : HPlace k F) (n : ℕ),
      GrdIsOrb s S P n →
      grdZeta s S H * (1 - PowerSeries.C (grdOrbC s P n H) * PowerSeries.X ^ n) =
        grdZeta s (S + grdOrb s P n) H

def ZetaTrivialOfNoFixedPlace : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ M : ℕ,
      (∀ P : HPlace k F, S P = 0 → ∀ r, 1 ≤ r → r ≤ M → (HPlace.push s)^[r] P ≠ P) →
      PowerSeries.trunc (M + 1) (grdZeta s S H) = 1

def DeterminantAddOrbit : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → 0 < D.deg → ∀ (P : HPlace k F) (n : ℕ),
      GrdIsOrb s S P n →
      grdDet2 C (D + grdOrb s P n) (grdFr s (p ^ a) H) =
        grdDet2 C D (grdFr s (p ^ a) H) * (1 - PowerSeries.C (grdOrbC s P n H) * PowerSeries.X ^ n)

def DeterminantTrivialOfNoFixedPlace : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → 0 < D.deg → ∀ M : ℕ,
      (∀ P : HPlace k F, S P = 0 → ∀ r, 1 ≤ r → r ≤ M → (HPlace.push s)^[r] P ≠ P) →
      PowerSeries.trunc (M + 1) (grdDet2 C D (grdFr s (p ^ a) H)) = 1

end G
end PadicSections
