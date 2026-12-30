import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MinimalModels
import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

def OpPin : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ),
  OpHyp D c W0 n 𝔞 cc →
  (∀ (w : RamanujanSelberg.Pl D.K) (i : ℕ) (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → 1 ≤ i → i ≤ D.N →
    IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i ψ → IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i ψ' → ψ = ψ') ∧
  (∀ (w : RamanujanSelberg.Pl D.K) (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w →
    IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w ψ → IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w ψ' → ψ = ψ') ∧
  (∀ (hh : RamifiedHeckeFunction D c W0) (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ → IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ' → ψ = ψ') ∧
  (∀ (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K)
    (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)), D.LiesAbovePlaceSet₂ D.P w →
    IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ →
    IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ' → ψ = ψ') ∧
  (∀ (w : RamanujanSelberg.Pl D.K) (i : ℕ)
    (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)), D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
    IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ →
    IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ' → ψ = ψ') ∧
  (∀ (w : RamanujanSelberg.Pl D.K) (i : ℕ)
    (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)), D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
    IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ →
    IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ' → ψ = ψ') ∧
  (∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (φ φ' : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ → IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ' → φ = φ')

def SumAlg : Prop := ∀ (R : Type) [CommRing R] [Finite R] (X : CochainComplex (ModuleCat R) ℕ) (rk : ℕ → ℕ)
  (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (dd : ∀ i, d (i + 1) * d i = 0),
  (∃ m, ∀ i, m < i → rk i = 0) → Nonempty (HomotopyEquiv (toCC rk d dd) X) →
  ∀ (ι κ Ω : Type) (Uops : ι → (X ⟶ X)) (Nops : κ → (X ⟶ X)) (opX : Ω → (X ⟶ X)),
  (∀ a b : ι ⊕ κ, Sum.elim Uops Nops a ≫ Sum.elim Uops Nops b = Sum.elim Uops Nops b ≫ Sum.elim Uops Nops a) →
  (∀ ω, ∃ σ : Equiv.Perm (ι ⊕ κ), (∀ a, (σ a).isLeft = a.isLeft) ∧
    ∀ a, ∃ s : Rˣ, opX ω ≫ Sum.elim Uops Nops (σ a) = (s : R) • (Sum.elim Uops Nops a ≫ opX ω)) →
  ∃ (rk' : ℕ → ℕ) (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R) (dd' : ∀ i, d' (i + 1) * d' i = 0)
    (_ : ∃ m, ∀ i, m < i → rk' i = 0) (t : Ω → ∀ i, Matrix (Fin (rk' i)) (Fin (rk' i)) R) (ht : ∀ ω, IsChain d' (t ω)),
    Matches (toCC rk' d' dd') X ι κ Uops Nops Ω (fun ω => toCCHom rk' d' dd' (t ω) (ht ω)) opX

def Sum3N2 : Prop := OpsIn2 → GalStabIn → OpenFin → FinCc → OpPin → SumAlg → Sum3
end ArtinGalois.Fam
