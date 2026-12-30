import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def FrobeniusSurjectivityLargePrimePower : Prop :=
  ∀ g e : ℕ, ∃ q0 : ℕ, ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (p a : ℕ), p.Prime → CharP k p → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → IsGenus k F g →
    q0 ≤ p ^ a →
    ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier p C →
    ∀ D S : HDiv k F, (∀ V, S V = 0 ∨ S V = 1) → S ≠ 0 → (∀ V, S V = 0 → D V = 0) →
      (2 * (g : ℤ) - 2 < (p : ℤ) * D.deg) → 0 < D.deg → D.deg ≤ e → S.deg ≤ e →
      ∀ T : BoundedPoleForms k F D →+ BoundedPoleForms k F D,
        (∀ (c : k) (ω : BoundedPoleForms k F D), T ((c ^ (p ^ a)) • ω) = c • T ω) →
        ∃ h ∈ LSp (((p ^ a - 1 : ℕ) : ℤ) • D - S), ∀ ω : BoundedPoleForms k F D,
          (T ω : KaehlerDifferential k F) = (⇑C)^[a] (h • (ω : KaehlerDifferential k F))

def grdVal {k F : Type} [Field k] [Field F] [Algebra k F] (P : HPlace k F) (f : F) : k :=
  open Classical in
  if h : ∃ c : k, P.1.valuation (f - algebraMap k F c) < 1 then h.choose else 0

def grdEff {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (S : HDiv k F)
    (m : ℕ) : Set (HDiv k F) :=
  {E | (∀ P, 0 ≤ E P) ∧ (∀ P, E (HPlace.push s P) = E P) ∧ (∀ P, S P ≠ 0 → E P = 0) ∧
    E.deg = m}

def grdZeta {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (S : HDiv k F)
    (H : F) : PowerSeries k :=
  PowerSeries.mk fun m => ∑ᶠ (E : HDiv k F) (_ : E ∈ grdEff s S m),
    E.prod fun P n => grdVal P H ^ n.toNat

def SemilinearTraceFormula : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ), p.Prime →
    CharP k p → 1 ≤ a → IsFunField k F →
    ∀ (s : ConstantPreservingAut₃ k F), (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ a))) →
    (∀ r : ℕ, 1 ≤ r → {P : HPlace k F | (HPlace.push s)^[r] P = P}.Finite) →
    ∀ φ : KaehlerDifferential k F →+ KaehlerDifferential k F,
    (∀ f g : F, φ (f • dd (k := k) g) = s.σ f • dd (k := k) (s.σ g)) →
    ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier p C →
    ∀ D S : HDiv k F, (∀ V, S V = 0 ∨ S V = 1) → S ≠ 0 → (∀ V, S V = 0 → D V = 0) →
      (∀ P, S (HPlace.push s P) = S P) → (∀ P, D (HPlace.push s P) = D P) →
    ∀ H : F, H ∈ LSp (((p ^ a - 1 : ℕ) : ℤ) • D - S) → s.σ H = H →
    ∀ [FiniteDimensional k (BoundedPoleForms k F D)] (A : BoundedPoleForms k F D →ₗ[k] BoundedPoleForms k F D),
      (∀ ω : BoundedPoleForms k F D, (A ω : KaehlerDifferential k F) = φ ((⇑C)^[a] (H • (ω : KaehlerDifferential k F)))) →
      ((LinearMap.charpoly A).reverse : PowerSeries k) = grdZeta s S H

end G
end PadicSections
