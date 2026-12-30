import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

structure FrobeniusModel (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] where
  s : ℕ
  s_pos : 0 < s
  pi : ConstantPreservingAut₃ k F
  const : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s))
  gen : IntermediateField.adjoin k {x : F | pi.σ x = x} = ⊤
  P0 : HPlace k F
  P0_rat : HPlace.push pi P0 = P0

def PlaceValue₂ (V : HPlace k F) (h : F) : k :=
  Classical.epsilon fun c : k => V.1.valuation (h - algebraMap k F c) < 1

def DivisorValue (h : F) (E : HDiv k F) : k := E.prod fun V n => PlaceValue₂ V h ^ n

namespace FrobeniusModel

variable {q : ℕ} (m : FrobeniusModel q k F)

def Q : ℕ := q ^ m.s

def IsRationalPlace₂ (V : HPlace k F) : Prop := HPlace.push m.pi V = V

def IsRat (D : HDiv k F) : Prop := HDiv.push m.pi D = D

def IsRat0 (D : HDiv k F) : Prop := m.IsRat D ∧ D.deg = 0

def IsRatFn (f : F) : Prop := m.pi.σ f = f

def InKer (M : HDiv k F) : Prop := HDiv.push m.pi M - m.Q • M ∈ Prin k F

structure IsRatChar (N : ℕ) (χ : HDiv k F → k) : Prop where
  mul : ∀ D E : HDiv k F, m.IsRat0 D → m.IsRat0 E → χ (D + E) = χ D * χ E
  eqOneOfPrincipal : ∀ f : F, f ≠ 0 → m.IsRatFn f → ∀ D : HDiv k F, IsDivOf k F f D → χ D = 1
  ord : ∀ D : HDiv k F, m.IsRat0 D → χ D ^ N = 1

def IsCharDatum (M E D : HDiv k F) (h : F) : Prop :=
  D - M ∈ Prin k F ∧ h ≠ 0 ∧ IsDivOf k F h (m.Q • D - HDiv.push m.pi D) ∧
    ∀ V : HPlace k F, E V ≠ 0 → D V = 0 ∧ HDiv.push m.pi D V = 0

open Classical in
def ch (M E : HDiv k F) : k :=
  if hx : ∃ p : HDiv k F × F, m.IsCharDatum M E p.1 p.2 then DivisorValue hx.choose.2 E else 1

def cCoef (g : ℤ) (χ : HDiv k F → k) : k :=
  ∑ᶠ E ∈ {E : HDiv k F | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E.deg = g - 1},
    χ (E - (g - 1) • Finsupp.single m.P0 1)

end FrobeniusModel

end

end O
end PadicSections
