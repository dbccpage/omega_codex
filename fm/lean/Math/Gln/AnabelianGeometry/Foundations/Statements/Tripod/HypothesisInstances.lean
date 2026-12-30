import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Hypotheses
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.SmallImage
import Gln.AnabelianGeometry.Foundations.Statements.Places.RationalSubfield
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Determinant
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def RatFuncHypothesesSatisfied : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → IsFunField (ZMod p) (RatFunc (ZMod p)) ∧ ∃ om S, IsOpenUnramifiedTowerMap (K := RatFunc (ZMod p)) p l om S
def SysInst : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => p ≠ 2 → ∃ (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)) (L : Type) (_ : Field L) (_ : Algebra ℚ_[l] L)
  (_ : TopologicalSpace L) (j : L →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : F.fixingSubgroup →* Matrix.GeneralLinearGroup (Fin 2) L) (𝒪 : ValuationSubring (EllAdicAlgClosure l))
  (r₀ : 𝒪 →+* kF (K := K) p), FiniteDimensional K F ∧ S.Finite ∧ FiniteDimensional ℚ_[l] L ∧ IsModuleTopology ℚ_[l] L ∧ IsLocalHom r₀ ∧ Sys p l j F S W ∧
    (∃ w g n, Gd F S w ∧ HE.Fr p g.1 w n ∧ 𝒪.valuation (j (W g).val.trace) = 1) ∧ ∃ w g n, Gd F S w ∧ HE.Fr p g.1 w n ∧ 𝒪.valuation (j (W g).val.trace) < 1
def MdE : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (E : Polynomial ℤ) (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (y : HE.Cl K), Eis p E →
  FiniteDimensional K F₁ → S₁.Finite → IsPBasis₂ p F₁.toSubfield y → ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ (a₁ : ℕ) (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)), a₀ ∣ a₁ →
    IsWittFrame p E (SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) a₁) y a₁ A ι → ∃ (Y : Finset (kF (K := K) p)) (C r : ℕ) (m : Fin r → A.Γ), IsFiniteEtaleModel p E a₁ ι y Y C m ∧ ∀ w, Off p y Y w → Gd F₁ S₁ w
def OutInst : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)) (𝒪 : ValuationSubring (EllAdicAlgClosure l))
  (r₀ : 𝒪 →+* kF (K := K) p), FiniteDimensional K F → IsLocalHom r₀ → ∃ (d : F.fixingSubgroup → EllAdicAlgClosure l) (E : Polynomial ℤ) (a : ℕ) (Fd : _) (em : _),
    (∀ w g n, HE.Fr p g.1 w n → d g = (p : EllAdicAlgClosure l) ^ n) ∧ OutM p l E a F S (fun _ : Fin 1 => fun g => 1 + d g) (fun _ => d) 𝒪 r₀ Fd em
def ConditionalRatFuncHypotheses : Prop := Br → RatFuncHypothesesSatisfied
def SysInstOf : Prop := ExistsResidueMapAndLift → R1 → TripodSystemKummerElement → R3 → FrobeniusElementsExist₃ → MoreConstantsStatement → SysInst
def OutInstOf : Prop := MdE → OutInst

def TripodModelOnProjectiveLine : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (E : Polynomial ℤ) (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (y : HE.Cl K), Eis p E →
  FiniteDimensional K F₁ → S₁.Finite → IsPBasis₂ p F₁.toSubfield y → (∃ a, 1 ≤ a ∧ F₁.toSubfield = SubfieldWithFiniteConstants p {y} a) → ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ (a₁ : ℕ) (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)), a₀ ∣ a₁ →
    IsWittFrame p E (SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) a₁) y a₁ A ι → ∃ (Y : Finset (kF (K := K) p)) (C r : ℕ) (m : Fin r → A.Γ), IsFiniteEtaleModel p E a₁ ι y Y C m ∧ ∀ w, Off p y Y w → Gd F₁ S₁ w
def RatFuncHypothesesOfTransfer : Prop := TowerInRationalClosure → TripodIsCurve → RatFuncHypothesesSatisfied
def SysInstOf2 : Prop := TraceModP → PlacesBasicProperties → PlacesOverSetAndGoodFrobenius → ExistsResidueMapAndLift → R1 → TripodSystemKummerElement → R3 → FrobeniusElementsExist₃ → MoreConstantsStatement → SysInst

end AffineCurveCorrespondences
end G
end PadicSections
