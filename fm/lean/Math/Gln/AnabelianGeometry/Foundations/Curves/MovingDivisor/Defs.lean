import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.KeyRelation
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Statement02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

def MovingDivisor {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ} (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F)
    (P : HPlace k K₁) : HDiv k F :=
  ∑ j, VPt (z j) P - W₁

def MovingDivisorClass {K₁' : Type} [Field K₁'] [Algebra k' K₁'] {N : ℕ} (c₀ : HDiv k' F')
    (z : Fin N → F' →ₐ[k'] K₁') (W₁ : HDiv k' F') (P : HPlace k' K₁') : Pic k' F' :=
  QuotientAddGroup.mk (c₀ + MovingDivisor z W₁ P)

open Classical in
def MovingDivisorTorsionImage {K₁ ι : Type} [Field K₁] [Algebra k K₁] {N : ℕ} (n : ℕ) (mp : WGa k F n →+ Pic k' F')
    (X₀ : WGa k F n) (Y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F) (y₀ : HPlace k F)
    (Dr : ι → HDiv k F) (P : HPlace k K₁) (T : ι) : Pic k' F' :=
  if h : (VPt Y P - Finsupp.single y₀ 1, MovingDivisor z W₁ P + Dr T) ∈ WGa k F n then
    mp (X₀ + ⟨_, h⟩) else 0

open Classical in
def EvaluationFormAtPlace {K₁ : Type} [Field K₁] [Algebra k K₁] (Y : F →ₐ[k] K₁) (y g : F) (P : HPlace k K₁) :
    MvPolynomial (Fin 3) k :=
  if h : ∃ a b : k, VValAt P (Y y) a ∧ VValAt P (Y g) b then
    MvPolynomial.X 0 + MvPolynomial.C h.choose * MvPolynomial.X 1 +
      MvPolynomial.C h.choose_spec.choose * MvPolynomial.X 2
  else 0

def IsPicTorsionRepresentatives {ι : Type} (n : ℕ) (Dr : ι → HDiv k F) : Prop :=
  (∀ T, Dr T ∈ DegreeZeroDivisors k F ∧ (n : ℤ) • Dr T ∈ Prin k F) ∧
    ∀ D ∈ DegreeZeroDivisors k F, (n : ℤ) • D ∈ Prin k F → ∃ T, D - Dr T ∈ Prin k F

end G
end PadicSections

end
