import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.RamificationIndex
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DegreesAndAutomorphisms

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotA5

open PadicSections.B PadicSections.H.YFixQuotA

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]

open Classical in
def chosenDivisor₂ (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D) (f : FY) : HDiv K FY :=
  if hf : f = 0 then 0 else Classical.choose (hD f hf)

theorem isDivOf_chosenDivisor₂ (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D) {f : FY}
    (hf : f ≠ 0) : IsDivOf K FY f (chosenDivisor₂ hD f) := by
  unfold chosenDivisor₂
  rw [dif_neg hf]
  exact Classical.choose_spec (hD f hf)

def chosenBaseUniformizer (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t) (P : HPlace K F') : F' :=
  Classical.choose (hU' P)

theorem isUnif_chosenBaseUniformizer (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t) (P : HPlace K F') :
    IsUnif P (chosenBaseUniformizer hU' P) := Classical.choose_spec (hU' P)

theorem chosenBaseUniformizer_ne_zero (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t) (P : HPlace K F') :
    chosenBaseUniformizer hU' P ≠ 0 := fun h => Voc_unif_ne_zero P (isUnif_chosenBaseUniformizer hU' P) (by rw [h, map_zero])

variable (hint : ∀ x : FY, IsIntegral F' x)
  (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t)
  (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D)

def ram (Q : HPlace K FY) : ℤ :=
  chosenDivisor₂ hD (algebraMap F' FY (chosenBaseUniformizer hU' (res hint Q))) Q

open Classical in
def pb1 (P : HPlace K F') : HDiv K FY :=
  (chosenDivisor₂ hD (algebraMap F' FY (chosenBaseUniformizer hU' P))).filter (fun Q => res hint Q = P)

def pb : HDiv K F' →+ HDiv K FY :=
  Finsupp.liftAddHom fun P => zmultiplesHom (HDiv K FY) (pb1 hint hU' hD P)

open Classical in
theorem pb1_apply (P : HPlace K F') (Q : HPlace K FY) :
    pb1 hint hU' hD P Q = if res hint Q = P then ram hint hU' hD Q else 0 := by
  classical
  unfold pb1 ram
  rw [Finsupp.filter_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem divisorPullback_apply₃ (D' : HDiv K F') (Q : HPlace K FY) :
    pb hint hU' hD D' Q = ram hint hU' hD Q * D' (res hint Q) := by
  classical
  unfold pb
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [zmultiplesHom_apply, Finsupp.smul_apply, pb1_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (res hint Q)]
  · simp [mul_comm]
  · intro P _ hP
    simp [Ne.symm hP]
  · intro hP
    simp [Finsupp.notMem_support_iff.1 hP]

end YFixQuotA5
end H
end PadicSections
