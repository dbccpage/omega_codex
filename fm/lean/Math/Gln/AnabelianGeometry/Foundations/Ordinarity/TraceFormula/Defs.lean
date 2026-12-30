import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

structure IsAutActionOnForms (σ : ConstantPreservingAut₃ k F) (P : KaehlerDifferential k F →+ KaehlerDifferential k F) :
    Prop where
  smul : ∀ (f : F) (ω : KaehlerDifferential k F), P (f • ω) = σ.σ f • P ω
  d : ∀ f : F, P (dd (k := k) f) = dd (k := k) (σ.σ f)

def TwistedCartierOperator (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ) (a : F)
    (ω : KaehlerDifferential k F) : KaehlerDifferential k F :=
  (⇑C)^[s] (P (a • ω))

open Classical in
def DifferentialSpaceTrace (U : KaehlerDifferential k F → KaehlerDifferential k F) (E : HDiv k F) : k :=
  if h : ∃ L : BoundedPoleForms k F E →ₗ[k] BoundedPoleForms k F E, ∀ ω, (L ω : KaehlerDifferential k F) = U ω then
    LinearMap.trace k (BoundedPoleForms k F E) h.choose
  else 0

def PlaceOrbitSum (σ : ConstantPreservingAut₃ k F) (i : ℕ) (V : HPlace k F) : HDiv k F :=
  ∑ j ∈ Finset.range i, Finsupp.single ((HPlace.push σ)^[j] V) 1

open Classical in
def FixedPlacesDivisor (σ : ConstantPreservingAut₃ k F) : HDiv k F :=
  if h : {V : HPlace k F | HPlace.push σ V = V}.Finite then
    ∑ V ∈ h.toFinset, Finsupp.single V 1
  else 0

def DivisorCeilDiv (Q : ℕ) (E : HDiv k F) : HDiv k F :=
  Finsupp.mapRange (fun e : ℤ => -((-e) / (Q : ℤ))) (by simp) E

def IsRegularOffDivisor (S : HDiv k F) (b : F) : Prop := ∃ n : ℕ, InL ((n : ℤ) • S) b


def ReducedDivisorOfFinset₃ (S : Finset (HPlace k F)) : HDiv k F := ∑ V ∈ S, Finsupp.single V 1

namespace FrobeniusModel

variable {q : ℕ} (m : FrobeniusModel q k F)

def InverseAutPow (b : F) : F := m.pi.σ.symm b ^ m.Q

def powFn (a : F) (i : ℕ) : F :=
  ∏ j ∈ Finset.range i, ((⇑m.pi.σ.symm)^[j] a) ^ (m.Q ^ j)

structure IsTraceFormulaDatum (g : ℤ) (M D : HDiv k F) (a : F) : Prop where
  cls : D - M ∈ Prin k F
  ne : a ≠ 0
  div : IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D)
  off : ∀ (i : ℕ) (V : HPlace k F), 0 < i → (i : ℤ) < g → (HPlace.push m.pi)^[i] V = V → D V = 0
  norm : PlaceValue₂ m.P0 a = 1

end FrobeniusModel

end

end O
end PadicSections
