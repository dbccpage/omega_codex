import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section defs
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

def IsInUnitaryLevel (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) (u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Prop :=
  (∀ w, w ≠ w₁ → w ≠ cP w₁ → prW w u.1 ∈ Z.K w) ∧ Z.gl h₁ (prW w₁ u.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2

def IsPadicFormOfLevel (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) {p : ℕ} [Fact p.Prime] {dξ : ℕ}
    (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) (f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p) : Prop :=
  (∀ (γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) g, f (rationalUnitaryInclusion γ * g) = f g) ∧ ∀ u, IsInUnitaryLevel Z w₁ h₁ u → ∀ g, f (g * u) = ξ u⁻¹ *ᵥ f g

def PadicHeckeOperator₂ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {p : ℕ} [Fact p.Prime] (κ : ℕ) (W₀ : Finset (Pl k)) {dξ : ℕ}
    (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) (b : Pl k × ℕ) (hb : b.1 ∉ Z.SB)
    (J : Finset (GLv (Fin (2 * n + 1)) b.1)) (f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    Fin dξ → AutomorphyLiftingStatement.Ql p :=
  ∑ c ∈ J, (if b.1 ∈ W₀ then (Ideal.absNorm b.1.asIdeal : AutomorphyLiftingStatement.Ql p) ^ ((κ - 1) * b.2 * (2 * n + 1 - b.2) / 2) else 1) •
    (ξ (unitaryElementAtSplitPlace Z b.1 hb c) *ᵥ f (g * unitaryElementAtSplitPlace Z b.1 hb c))

structure RationalAbelianPGroupData (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (p : ℕ) (Δ : Subgroup (UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (g₀ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Prop where
  fin : Finite Δ
  pGroup₂ : IsPGroup p Δ
  comm : ∀ x ∈ Δ, ∀ y ∈ Δ, x * y = y * x
  intg : ∀ δ ∈ Δ, ∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → prW w (rationalUnitaryInclusion δ).1 ∈ Z.K w
  g0 : ∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → prW w g₀.1 = 1
  diag : ∀ γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), (∀ δ ∈ Δ, γ * δ = δ * γ) → ∀ w (hw : w ∉ Z.SB), (p : 𝓞 k) ∈ w.asIdeal →
    ∀ i j, i ≠ j → (Z.gl hw (prW w (g₀⁻¹ * rationalUnitaryInclusion γ * g₀).1)).val i j = 0
  dist : ∀ w (hw : w ∉ Z.SB), (p : 𝓞 k) ∈ w.asIdeal → ∀ i j, i ≠ j → ∃ δ ∈ Δ,
    (Z.gl hw (prW w (g₀⁻¹ * rationalUnitaryInclusion δ * g₀).1)).val i i ≠ (Z.gl hw (prW w (g₀⁻¹ * rationalUnitaryInclusion δ * g₀).1)).val j j
end defs

def PGroupP : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime], 1 ≤ n → p - 1 ∣ 2 * n →
  (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w ∧ ∃ ζ : Fv k w, IsPrimitiveRoot ζ p) →
  (∃ a : k, a * IsCMField.complexConj k a = p ∧ ∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → Valued.v (a : Fv k w) = 1) →
  ∃ (Δ : Subgroup (UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (g₀ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), RationalAbelianPGroupData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p Δ g₀

def ModEigP : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (E : LocalLiftingRing.Cf p) (dξ : ℕ) (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p))
  (e : Fin dξ ≃ (∀ j, Fin (l.d j))) (Y : GL (∀ j, Fin (l.d j)) ℂ) (Δ : Subgroup (UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (g₀ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)),
  1 ≤ n → p - 1 ∣ 2 * n → p < 2 * n + 1 → 0 < κ → 2 * (p ^ 2 - 1) ∣ κ →
  (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w ∧ (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ 2 ∧ ∃ ζ : Fv k w, IsPrimitiveRoot ζ p) →
  (∀ τ j, ((p : ℤ) ^ 2 - 1) ∣ l.a τ j + ((n : ℤ) - j.val)) →
  (∀ τ j, LiesOverPlaceIn ι W₀ τ → l.a τ j = ((κ : ℤ) - 1) * ((n : ℤ) - j.val)) →
  (p : 𝓞 k) ∈ w₁.asIdeal → w₁ ∉ W₀ → cP w₁ ∉ W₀ → (∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal ∧ cP w ∉ W₀) →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2, IsOfFinOrder g → g = 1) →
  IsPadicCoefficientSystem unr so ι κ l W₀ E ξ e Y → RationalAbelianPGroupData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p Δ g₀ →
  ∃ f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p, IsPadicFormOfLevel (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ ξ f ∧ (∀ g r, f g r ∈ LocalLiftingRing.OE E) ∧
    (∃ g r, ‖f g r‖ = 1) ∧
    ∀ (b : Pl k × ℕ) (hb : b.1 ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (J : Finset (GLv (Fin (2 * n + 1)) b.1)),
      OkD (n := n) p W₀ w₁ b → IsHeckeCosetRepresentatives W₀ b.1 b.2 J →
      ∃ c : AutomorphyLiftingStatement.Ql p, (b.1 ∉ W₀ → c = J.card) ∧ (b.1 ∈ W₀ → ‖c‖ = 1) ∧
        ∀ g r, ‖PadicHeckeOperator₂ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) κ W₀ ξ b hb J f g r - c * f g r‖ < 1

def LiftP : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (E : LocalLiftingRing.Cf p) (dξ : ℕ) (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p))
  (e : Fin dξ ≃ (∀ j, Fin (l.d j))) (Y : GL (∀ j, Fin (l.d j)) ℂ) (f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p),
  1 ≤ n → IsAlgebraicAutomorphicSpace l M i → IsSmoothAdmissibleUnitarisable M → 0 < κ →
  (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w ∧ (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ 2) →
  (∀ τ j, LiesOverPlaceIn ι W₀ τ → l.a τ j = ((κ : ℤ) - 1) * ((n : ℤ) - j.val)) →
  (p : 𝓞 k) ∈ w₁.asIdeal → w₁ ∉ W₀ → cP w₁ ∉ W₀ → (∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal ∧ cP w ∉ W₀) →
  IsPadicCoefficientSystem unr so ι κ l W₀ E ξ e Y → IsPadicFormOfLevel (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ ξ f → (∀ g r, f g r ∈ LocalLiftingRing.OE E) → (∃ g r, ‖f g r‖ = 1) →
  (∀ (b : Pl k × ℕ) (hb : b.1 ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (J : Finset (GLv (Fin (2 * n + 1)) b.1)),
      OkD (n := n) p W₀ w₁ b → IsHeckeCosetRepresentatives W₀ b.1 b.2 J →
      ∃ c : AutomorphyLiftingStatement.Ql p, (b.1 ∉ W₀ → c = J.card) ∧ (b.1 ∈ W₀ → ‖c‖ = 1) ∧
        ∀ g r, ‖PadicHeckeOperator₂ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) κ W₀ ξ b hb J f g r - c * f g r‖ < 1) →
  ∃ (N : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
    IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N σ₀ ∧ IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N ∧ AtLev (n := n) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w₁ σ₀ ∧
    FixLev (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ N ∧
    (∀ w, cP w ≠ w → (p : 𝓞 k) ∉ w.asIdeal → ∀ j, ‖ι.symm ((AutomorphicTensorProduct.sat (σ₀ w)).esymm j - (trivialSatakeParameters n w).esymm j)‖ < 1) ∧
    ∀ w ∈ W₀, ∀ f' : ℕ, (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ f' → ∀ j, 0 < j → j < 2 * n + 1 →
      ‖(p : AutomorphyLiftingStatement.Ql p) ^ (f' * (κ * j * (2 * n + 1 - j) / 2)) * ι.symm (((AutomorphicTensorProduct.sat (σ₀ w)).map (·⁻¹)).esymm j)‖ = 1
end ArtinAllFieldsProofs.EligibleFormCount.Count
