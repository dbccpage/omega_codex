import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.InvariantFunctionFixedPoint

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def WordLengthSubmodule {l m : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra ℤ_[l] A] (q : FreeAlgebra ℤ_[l] (Fin m) →ₐ[ℤ_[l]] A) (n : ℕ) : Submodule ℤ_[l] A :=
  Submodule.span ℤ_[l] {v : A | ∃ L : List (Fin m), n ≤ L.length ∧ v = q (L.map (FreeAlgebra.ι ℤ_[l])).prod}
def IdealDivision : Prop := ∀ (l m R : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra ℤ_[l] A] (q : FreeAlgebra ℤ_[l] (Fin m) →ₐ[ℤ_[l]] A) (J : Set (Fin m)) (κ φ : A →ₐ[ℤ_[l]] A)
    (u : Fin m → Aˣ) (b : Fin m → Fin m → ℤ_[l]) (la : Fin m → ZMod l), Function.Surjective q →
  (∀ w : FreeAlgebra ℤ_[l] (Fin m), q w = 0 ↔ w ∈ Submodule.span ℤ_[l] {w : FreeAlgebra ℤ_[l] (Fin m) | ∃ L : List (Fin m), R < L.length ∧ w = (L.map (FreeAlgebra.ι ℤ_[l])).prod}) →
  (∀ i, (i ∈ J → κ (q (FreeAlgebra.ι ℤ_[l] i)) = 0) ∧ (i ∉ J → κ (q (FreeAlgebra.ι ℤ_[l] i)) = q (FreeAlgebra.ι ℤ_[l] i)) ∧
    φ (q (FreeAlgebra.ι ℤ_[l] i)) = (u i : A) * q (FreeAlgebra.ι ℤ_[l] i) * ((u i)⁻¹ : Aˣ) ∧ (u i : A) - 1 - ∑ j, b i j • q (FreeAlgebra.ι ℤ_[l] j) ∈ WordLengthSubmodule q 2) →
  (∀ j ∈ J, la j = 0 ∧ ∑ i, PadicInt.toZMod (b j i) * la i ≠ 0) → ∀ (n : ℕ) (v w : A) (z : ℤ_[l]), n + 1 ≤ R → z ≠ 0 → v ∈ WordLengthSubmodule q n → κ v = 0 →
    φ v - v - z • w ∈ WordLengthSubmodule q (n + 2) → ∃ a ∈ WordLengthSubmodule q n, κ a = 0 ∧ v - z • a ∈ WordLengthSubmodule q (n + 1)
def WeightsOnOpenSubgroup : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ Γ : Subgroup (HE.GK K), IsOpen (Γ : Set (HE.GK K)) → (∃ (F : Γ) (d : ℕ), 1 ≤ d ∧ HasFrobeniusDegree₃ p F.1 d ∧ l ∣ p ^ d - 1) ∧
  ∀ (F : Γ) (d r : ℕ) (e : Γ → ℤ_[l]), 1 ≤ d → HasFrobeniusDegree₃ p F.1 d → 2 ≤ r → ContinuousOn e {γ : Γ | HasFrobeniusDegree₃ p γ.1 0} →
    (∀ γ : Γ, HasFrobeniusDegree₃ p γ.1 0 → (∀ δ : Γ, HasFrobeniusDegree₃ p δ.1 0 → e (γ * δ) = e γ + e δ) ∧ e (F * γ * F⁻¹) = ((p ^ d : ℕ) : ℤ_[l]) ^ r * e γ) → ∀ γ : Γ, HasFrobeniusDegree₃ p γ.1 0 → e γ = 0
def IdealDivisionOfInjDerivation : Prop := InjectivityProperty → IdealDivision
def IntOf3 : Prop := IdealDivision → TruncatedMagnusAlgebra → FixedPointOfInvariantSumOne → AuxiliaryPrimeStatement₃
def OpenSubgroupWeightsReduction : Prop := MoreConstantsStatement → CoversAndCorrespondences → WeightedCharacterStatement → WeightsOnOpenSubgroup

end

end PuncturedLineSections
end G
end PadicSections
