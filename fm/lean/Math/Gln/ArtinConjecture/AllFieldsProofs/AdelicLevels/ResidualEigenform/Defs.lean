import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.EigenformStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

structure IsHalf (p : ℕ) (W₀ P : Finset (Pl k)) : Prop where
  mem : ∀ w ∈ P, (p : 𝓞 k) ∈ w.asIdeal ∧ cP w ∉ P
  tot : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → w ∈ P ∨ cP w ∈ P
  sub : W₀ ⊆ P

def Up (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (P : Finset (Pl k)) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Prop :=
  ∀ w ∈ P, ∀ hw : w ∉ Z.SB, (Z.gl hw (prW w g.1)).val.BlockTriangular id

def IsDiagonalAboveP (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (p : ℕ) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Prop :=
  ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → ∀ hw : w ∉ Z.SB, ∀ i j, i ≠ j → (Z.gl hw (prW w g.1)).val i j = 0

def IsIntegralAboveP₂ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (p : ℕ) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Prop :=
  ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w g.1 ∈ Z.K w

def sc {p : ℕ} [Fact p.Prime] (n κ : ℕ) (W₀ : Finset (Pl k)) (w : Pl k) (i : ℕ) : AutomorphyLiftingStatement.Ql p :=
  if w ∈ W₀ then (Ideal.absNorm w.asIdeal : AutomorphyLiftingStatement.Ql p) ^ ((κ - 1) * i * (2 * n + 1 - i) / 2) else 1

structure IntegralHighestWeightModel (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {p : ℕ} [Fact p.Prime] (κ : ℕ) (W₀ P : Finset (Pl k)) {dξ : ℕ}
    (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) where
  Zm : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p)
  ξ0 : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)
  v : Fin dξ → AutomorphyLiftingStatement.Ql p
  φ : Fin dξ → AutomorphyLiftingStatement.Ql p
  χ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → AutomorphyLiftingStatement.Ql p
  conj : ∀ g, ξ g = Zm.val * ξ0 g * (Zm⁻¹).val
  intK : ∀ g, IsIntegralAboveP₂ Z p g → ∀ r s, ‖ξ0 g r s‖ ≤ 1
  intW : ∀ w ∈ W₀, ∀ (hw : w ∉ Z.SB) (i : ℕ), i ≤ 2 * n + 1 → ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)),
    ∀ y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), ∀ r s,
      ‖sc (p := p) n κ W₀ w i * ξ0 (unitaryElementAtSplitPlace Z w hw (x * (UnitaryTraceFormula.tk w (2 * n + 1) i)⁻¹ * y)) r s‖ ≤ 1
  v_le : ∀ r, ‖v r‖ ≤ 1
  φ_le : ∀ r, ‖φ r‖ ≤ 1
  φv : φ ⬝ᵥ v = 1
  hv : ∀ g, Up Z P g → ξ0 g *ᵥ v = χ g • v
  hφ : ∀ g, IsDiagonalAboveP Z p g → φ ᵥ* ξ0 g = χ g • φ
  χ_one : ∀ g, Up Z P g → IsIntegralAboveP₂ Z p g → ‖χ g - 1‖ < 1
  χ_w0 : ∀ w ∈ W₀, ∀ (hw : w ∉ Z.SB) (b : GLv (Fin (2 * n + 1)) w), b.val.BlockTriangular id →
    ‖χ (unitaryElementAtSplitPlace Z w hw b)‖ = ∏ j : Fin (2 * n + 1), ‖b.val j j‖ ^ (((κ : ℤ) - 1) * ((n : ℤ) - j.val))
  character_padic_blockTriangular : ∀ w ∈ W₀, ∀ (hw : w ∉ Z.SB) (b : GLv (Fin (2 * n + 1)) w), b.val.BlockTriangular id →
    ∃ c : ℚ_[p], χ (unitaryElementAtSplitPlace Z w hw b) = algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) c

def HasFinitelyManyLevelClasses (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) : Prop :=
  ∃ X : Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), ∀ g, ∃ γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), ∃ x ∈ X, ∃ u, IsInUnitaryLevel Z w₁ h₁ u ∧ g = rationalUnitaryInclusion γ * x * u

def RationalPointsActFreely (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) : Prop :=
  ∀ (γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) g u, IsInUnitaryLevel Z w₁ h₁ u → rationalUnitaryInclusion γ * g * u = g → γ = 1 ∧ u = 1

def TopEq (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {p : ℕ} [Fact p.Prime] (κ : ℕ) (W₀ : Finset (Pl k)) {dξ : ℕ}
    (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) : Prop :=
  ∀ (b : Pl k × ℕ) (hb : b.1 ∉ Z.SB) J, cP b.1 ≠ b.1 → IsHeckeCosetRepresentatives W₀ b.1 b.2 J →
  ∀ (S : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p),
  (∀ x ∈ SymplecticTransfer.IntegralGLSubgroup b.1 (Fin (2 * n + 1)), unitaryElementAtSplitPlace Z b.1 hb x ∈ S) → (∀ u ∈ S, prW b.1 u.1 ∈ Z.K b.1) →
  (∀ u ∈ S, ∀ g, f (g * u) = ξ u⁻¹ *ᵥ f g) →
    ∀ u ∈ S, ∀ g, PadicHeckeOperator₂ Z κ W₀ ξ b hb J f (g * u) = ξ u⁻¹ *ᵥ PadicHeckeOperator₂ Z κ W₀ ξ b hb J f g

def TopComm (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) {p : ℕ} [Fact p.Prime] (κ : ℕ)
    (W₀ : Finset (Pl k)) {dξ : ℕ} (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) : Prop :=
  ∀ (b b' : Pl k × ℕ) (hb : b.1 ∉ Z.SB) (hb' : b'.1 ∉ Z.SB) J J', OkD (n := n) p W₀ w₁ b → OkD (n := n) p W₀ w₁ b' →
  IsHeckeCosetRepresentatives W₀ b.1 b.2 J → IsHeckeCosetRepresentatives W₀ b'.1 b'.2 J' → ∀ f, IsPadicFormOfLevel Z w₁ h₁ ξ f → ∀ g,
    PadicHeckeOperator₂ Z κ W₀ ξ b hb J (PadicHeckeOperator₂ Z κ W₀ ξ b' hb' J' f) g = PadicHeckeOperator₂ Z κ W₀ ξ b' hb' J' (PadicHeckeOperator₂ Z κ W₀ ξ b hb J f) g

def HasIwasawaDecomposition (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (p : ℕ) (P : Finset (Pl k)) : Prop :=
  ∀ g, ∃ β u, Up Z P β ∧ IsIntegralAboveP₂ Z p u ∧ g = β * u

end ArtinAllFieldsProofs.ResidualEigenfunction
