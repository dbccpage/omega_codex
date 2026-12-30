import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.FunctionFieldStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def CartierTraceSetting (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ)
    (s : ConstantPreservingAut₃ k F) (φ C : KaehlerDifferential k F →+ KaehlerDifferential k F) : Prop :=
  p.Prime ∧ CharP k p ∧ 1 ≤ a ∧ IsFunField k F ∧
    (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ a))) ∧
    (∀ r : ℕ, 1 ≤ r → {P : HPlace k F | (HPlace.push s)^[r] P = P}.Finite) ∧
    (∀ f g : F, φ (f • dd (k := k) g) = s.σ f • dd (k := k) (s.σ g)) ∧ IsCartier p C

def CartierTraceAdmissible {k F : Type} [Field k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (S D : HDiv k F) (H : F) : Prop :=
  (∀ V, S V = 0 ∨ S V = 1) ∧ S ≠ 0 ∧ (∀ V, S V = 0 → D V = 0) ∧
    (∀ P, S (HPlace.push s P) = S P) ∧ (∀ P, D (HPlace.push s P) = D P) ∧
    H ∈ LSp (((p ^ a - 1 : ℕ) : ℤ) • D - S) ∧ s.σ H = H

def grdOp {k F : Type} [Field k] [Field F] [Algebra k F] (a : ℕ)
    (φ C : KaehlerDifferential k F →+ KaehlerDifferential k F) (H : F)
    (ω : KaehlerDifferential k F) : KaehlerDifferential k F :=
  φ ((⇑C)^[a] (H • ω))

def grdDet {k F : Type} [Field k] [Field F] [Algebra k F] (E : HDiv k F)
    (f : KaehlerDifferential k F → KaehlerDifferential k F) : PowerSeries k :=
  open Classical in
  if h : FiniteDimensional k (BoundedPoleForms k F E) ∧ ∃ A : BoundedPoleForms k F E →ₗ[k] BoundedPoleForms k F E,
      ∀ ω : BoundedPoleForms k F E, (A ω : KaehlerDifferential k F) = f ω then
    haveI := h.1
    ((LinearMap.charpoly h.2.choose).reverse : PowerSeries k)
  else 0

def grdOrb {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (P : HPlace k F)
    (n : ℕ) : HDiv k F :=
  ∑ j ∈ Finset.range n, Finsupp.single ((HPlace.push s)^[j] P) 1

def grdOrbC {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (P : HPlace k F)
    (n : ℕ) (H : F) : k :=
  ∏ j ∈ Finset.range n, grdVal ((HPlace.push s)^[j] P) H

def GrdIsOrb {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (S : HDiv k F)
    (P : HPlace k F) (n : ℕ) : Prop :=
  1 ≤ n ∧ (HPlace.push s)^[n] P = P ∧ (∀ j, 0 < j → j < n → (HPlace.push s)^[j] P ≠ P) ∧ S P = 0

def TwistedDifferentialsFiniteDimensional : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ E : HDiv k F, FiniteDimensional k (BoundedPoleForms k F E)

def CartierOperatorPreservesSections : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (φ C : KaehlerDifferential k F →+ KaehlerDifferential k F), CartierTraceSetting k F p a s φ C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H →
    ∀ ω ∈ BoundedPoleForms k F D, grdOp a φ C H ω ∈ BoundedPoleForms k F D

def ZetaFactorOfOrbit : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (φ C : KaehlerDifferential k F →+ KaehlerDifferential k F), CartierTraceSetting k F p a s φ C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ (P : HPlace k F) (n : ℕ),
      GrdIsOrb s S P n →
      grdZeta s S H * (1 - PowerSeries.C (grdOrbC s P n H) * PowerSeries.X ^ n) =
        grdZeta s (S + grdOrb s P n) H

def AdmissibleAddOrbit : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (φ C : KaehlerDifferential k F →+ KaehlerDifferential k F), CartierTraceSetting k F p a s φ C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ (P : HPlace k F) (n : ℕ),
      GrdIsOrb s S P n → CartierTraceAdmissible p a s (S + grdOrb s P n) (D + grdOrb s P n) H

def DeterminantFactorOfOrbit : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (φ C : KaehlerDifferential k F →+ KaehlerDifferential k F), CartierTraceSetting k F p a s φ C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ (P : HPlace k F) (n : ℕ),
      GrdIsOrb s S P n →
      grdDet (D + grdOrb s P n) (grdOp a φ C H) =
        grdDet D (grdOp a φ C H) * (1 - PowerSeries.C (grdOrbC s P n H) * PowerSeries.X ^ n)

def CartierDeterminantTrivialOfNoFixedPlace : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (φ C : KaehlerDifferential k F →+ KaehlerDifferential k F), CartierTraceSetting k F p a s φ C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ M : ℕ,
      (∀ P : HPlace k F, S P = 0 → ∀ r, 1 ≤ r → r ≤ M → (HPlace.push s)^[r] P ≠ P) →
      PowerSeries.trunc (M + 1) (grdDet D (grdOp a φ C H)) = 1

def CartierZetaTrivialOfNoFixedPlace : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (φ C : KaehlerDifferential k F →+ KaehlerDifferential k F), CartierTraceSetting k F p a s φ C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ M : ℕ,
      (∀ P : HPlace k F, S P = 0 → ∀ r, 1 ≤ r → r ≤ M → (HPlace.push s)^[r] P ≠ P) →
      PowerSeries.trunc (M + 1) (grdZeta s S H) = 1

end G
end PadicSections
