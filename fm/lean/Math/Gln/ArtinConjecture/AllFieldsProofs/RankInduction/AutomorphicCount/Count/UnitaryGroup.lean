import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open NumberField
open scoped Classical

section ub
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

def IsConstituentWithLocalComponents {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra k 𝔅] [StarRing 𝔅]
    [StarModule k 𝔅] [FiniteDimensional k 𝔅] (Z : Fr k n 𝔅) (M : Rp (FiniteAdelicUnitaryGroup₃ k 𝔅)) (N : Submodule ℂ M.Y)
    (σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) : Prop :=
  IsIrreducibleSubrepresentation M N ∧ ∀ w (hw : w ∉ Z.SB), cP w ≠ w → IsSplitLocalComponent₂ M N w (Z.pull hw (σ w))

def LiesOverPlaceIn {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {k : Type} [Field k] [NumberField k] (W : Finset (Pl k))
    (τ : k →+* ℂ) : Prop :=
  ∃ w ∈ W, ∀ x : 𝓞 k, x ∈ w.asIdeal ↔ ‖ι.symm (τ x)‖ < 1

def trivialSatakeParameters {k : Type} [Field k] [NumberField k] (n : ℕ) (w : Pl k) : Multiset ℂ :=
  (Multiset.range (2 * n + 1)).map fun j => ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ ((n : ℤ) - j)
def AtLev {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra k 𝔅] [StarRing 𝔅]
    [StarModule k 𝔅] [FiniteDimensional k 𝔅] (w₁ : Pl k) (σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) : Prop :=
  AutomorphicRepresentationsGL.Fixes (σ w₁) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2) ∧ ∀ w, cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ → (σ w).Sph

def FixLev {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra k 𝔅] [StarRing 𝔅]
    [StarModule k 𝔅] [FiniteDimensional k 𝔅] (Z : Fr k n 𝔅) (M : Rp (FiniteAdelicUnitaryGroup₃ k 𝔅)) (w₁ : Pl k) (N : Submodule ℂ M.Y) : Prop :=
  ∀ h₁ : w₁ ∉ Z.SB, ∃ y₀ ∈ N, y₀ ≠ 0 ∧ ∀ u : FiniteAdelicUnitaryGroup₃ k 𝔅, (∀ w, w ≠ w₁ → w ≠ cP w₁ → prW w u.1 ∈ Z.K w) →
    Z.gl h₁ (prW w₁ u.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2 → M.π u y₀ = y₀

def Lem2 : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k)),
  1 ≤ n → IsAlgebraicAutomorphicSpace l M i → IsSmoothAdmissibleUnitarisable M → p - 1 ∣ 2 * n → p < 2 * n + 1 → 0 < κ → 2 * (p ^ 2 - 1) ∣ κ →
  (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w ∧ (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ 2 ∧ ∃ ζ : Fv k w, IsPrimitiveRoot ζ p) →
  (∃ a : k, a * IsCMField.complexConj k a = p ∧ ∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → Valued.v (a : Fv k w) = 1) →
  (∀ τ j, ((p : ℤ) ^ 2 - 1) ∣ l.a τ j + ((n : ℤ) - j.val)) →
  (∀ τ j, LiesOverPlaceIn ι W₀ τ → l.a τ j = ((κ : ℤ) - 1) * ((n : ℤ) - j.val)) →
  (p : 𝓞 k) ∈ w₁.asIdeal → w₁ ∉ W₀ → cP w₁ ∉ W₀ → (∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal ∧ cP w ∉ W₀) →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2, IsOfFinOrder g → g = 1) →
  ∃ (N : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
    IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N σ₀ ∧ IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N ∧ AtLev (n := n) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w₁ σ₀ ∧
    FixLev (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ N ∧
    (∀ w, cP w ≠ w → (p : 𝓞 k) ∉ w.asIdeal → ∀ j, ‖ι.symm ((AutomorphicTensorProduct.sat (σ₀ w)).esymm j - (trivialSatakeParameters n w).esymm j)‖ < 1) ∧
    ∀ w ∈ W₀, ∀ f : ℕ, (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ f → ∀ j, 0 < j → j < 2 * n + 1 →
      ‖(p : AutomorphyLiftingStatement.Ql p) ^ (f * (κ * j * (2 * n + 1 - j) / 2)) * ι.symm (((AutomorphicTensorProduct.sat (σ₀ w)).map (·⁻¹)).esymm j)‖ = 1

def DefiniteUnitaryFormCount : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  1 ≤ n → IsAlgebraicAutomorphicSpace l M i → IsSmoothAdmissibleUnitarisable M → 0 < κ →
  (∀ τ j, LiesOverPlaceIn ι W₀ τ → l.a τ j = ((κ : ℤ) - 1) * ((n : ℤ) - j.val)) →
  (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w) →
  (p : 𝓞 k) ∈ w₁.asIdeal → w₁ ∉ W₀ → cP w₁ ∉ W₀ → (∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal) →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2, IsOfFinOrder g → g = 1) →
  IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N₀ σ₀ → IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N₀ → AtLev (n := n) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w₁ σ₀ →
  FixLev (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ N₀ →
  ∃ c : ℕ, ∀ (m m' : ℕ) (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ), 2 ≤ m → m ≤ m' →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, θ (g * h) = θ g * θ h) →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m', θ g = 1) →
  ∃ (r : ℕ) (Ny : Fin r → Submodule ℂ M.Y) (σ : Fin r → ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)), iSupIndep Ny ∧
    (∀ y, IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M (Ny y) (σ y) ∧ IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M (Ny y) ∧
      ArtinGalois.UnitaryFormCount.mlt m θ (σ y w₁) ≠ 0 ∧
      (∀ w, cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ → (σ y w).Sph ∧ ((p : 𝓞 k) ∉ w.asIdeal →
        ∀ j, ‖ι.symm ((AutomorphicTensorProduct.sat (σ y w)).esymm j - (AutomorphicTensorProduct.sat (σ₀ w)).esymm j)‖ < 1)) ∧
      ∀ w ∈ W₀, ∀ f : ℕ, (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ f → ∀ j ≤ 2 * n + 1,
        ‖(p : AutomorphyLiftingStatement.Ql p) ^ (f * (κ * j * (2 * n + 1 - j) / 2)) *
          ι.symm (((AutomorphicTensorProduct.sat (σ y w)).map (·⁻¹)).esymm j - ((AutomorphicTensorProduct.sat (σ₀ w)).map (·⁻¹)).esymm j)‖ < 1) ∧
    (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2) ≤ c * ∑ y, ArtinGalois.UnitaryFormCount.mlt m θ (σ y w₁)
end ub

end ArtinAllFieldsProofs.EligibleFormCount.Count
