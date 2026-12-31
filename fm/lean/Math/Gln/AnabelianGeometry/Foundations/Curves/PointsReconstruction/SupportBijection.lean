import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G
open B

noncomputable def SumZeroFinsupp (X Fl : Type) [AddCommGroup Fl] : AddSubgroup (X →₀ Fl) :=
  (Finsupp.liftAddHom (α := X) fun _ => AddMonoidHom.id Fl).ker

noncomputable def DivisorReductionMod (k F : Type) [Field k] [Field F] [Algebra k F] (l : ℕ) (D : HDiv k F) :
    HPlace k F →₀ ZMod l :=
  Finsupp.mapRange (fun n : ℤ => (n : ZMod l)) Int.cast_zero D

def AUl (k F : Type) [Field k] [Field F] [Algebra k F] (n : ℕ) : Set F :=
  {f | f ≠ 0 ∧ ∃ D : HDiv k F, IsDivOf k F f ((n : ℤ) • D)}

def SupportPreservingIsoMonomial : Prop :=
  ∀ (X X' Fl : Type) [Infinite X] [Infinite X'] [Field Fl] (ab : SumZeroFinsupp X Fl ≃+ SumZeroFinsupp X' Fl),
    (∀ v w : SumZeroFinsupp X Fl, (v : X →₀ Fl).support ⊆ (w : X →₀ Fl).support ↔
        (ab v : X' →₀ Fl).support ⊆ (ab w : X' →₀ Fl).support) →
    ∃ (be : X ≃ X') (u : Fl), u ≠ 0 ∧
      ∀ v : SumZeroFinsupp X Fl, (ab v : X' →₀ Fl) = u • Finsupp.mapDomain be (v : X →₀ Fl)

section Lev
variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F']

def ACarries (l : ℕ) [Fact l.Prime] (R : F → F' → Prop)
    (ab : SumZeroFinsupp (HPlace k F) (ZMod l) ≃+ SumZeroFinsupp (HPlace k' F') (ZMod l)) : Prop :=
  ∀ (f : F) (f' : F') (D : HDiv k F) (D' : HDiv k' F'), R f f' → IsDivOf k F f D →
    IsDivOf k' F' f' D' → ∃ v : SumZeroFinsupp (HPlace k F) (ZMod l),
      (v : HPlace k F →₀ ZMod l) = DivisorReductionMod k F l D ∧
        (ab v : HPlace k' F' →₀ ZMod l) = DivisorReductionMod k' F' l D'

def ConditionAtPrimeL (l : ℕ) (R : F → F' → Prop) : Prop :=
  ∀ (f : F) (f' : F'), R f f' → (f ∈ AUl k F l ↔ f' ∈ AUl k' F' l)

def DegreeZeroDivisorModIso (l : ℕ) [Fact l.Prime] (R : F → F' → Prop) : Prop :=
  ∃ ab : SumZeroFinsupp (HPlace k F) (ZMod l) ≃+ SumZeroFinsupp (HPlace k' F') (ZMod l), ACarries l R ab

def DivisorIsoKeepsSupports (l : ℕ) [Fact l.Prime] (R : F → F' → Prop) : Prop :=
  ∀ ab : SumZeroFinsupp (HPlace k F) (ZMod l) ≃+ SumZeroFinsupp (HPlace k' F') (ZMod l), ACarries l R ab →
    ∀ v w : SumZeroFinsupp (HPlace k F) (ZMod l),
      (v : HPlace k F →₀ ZMod l).support ⊆ (w : HPlace k F →₀ ZMod l).support ↔
        (ab v : HPlace k' F' →₀ ZMod l).support ⊆ (ab w : HPlace k' F' →₀ ZMod l).support

def PlaceBijectionDivisorUnit (l : ℕ) (R : F → F' → Prop) : Prop :=
  ∃ (be : HPlace k F ≃ HPlace k' F') (u : ZMod l), u ≠ 0 ∧
    ∀ (f : F) (f' : F') (D : HDiv k F) (D' : HDiv k' F'), R f f' → IsDivOf k F f D →
      IsDivOf k' F' f' D' → DivisorReductionMod k' F' l D' = u • Finsupp.mapDomain be (DivisorReductionMod k F l D)

theorem aOut_of (l : ℕ) [Fact l.Prime] (R : F → F' → Prop) (h5 : SupportPreservingIsoMonomial)
    [Infinite (HPlace k F)] [Infinite (HPlace k' F')]
    (hL : DegreeZeroDivisorModIso (k := k) (k' := k') l R) (hS : DivisorIsoKeepsSupports (k := k) (k' := k') l R) :
    PlaceBijectionDivisorUnit (k := k) (k' := k') l R := by
  obtain ⟨ab, hab⟩ := hL
  obtain ⟨be, u, hu, hbe⟩ := h5 _ _ _ ab (hS ab hab)
  refine ⟨be, u, hu, fun f f' D D' hR hD hD' => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hab f f' D D' hR hD hD'
  rw [← hv', hbe v, hv]

end Lev
end G
end PadicSections
