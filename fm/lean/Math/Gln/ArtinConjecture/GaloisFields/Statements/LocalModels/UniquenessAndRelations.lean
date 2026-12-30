import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MatrixModels
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelInclusion
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B}

abbrev OpenIwasawaIdeal (D : Datum B) (c : Coef B) (n : ℕ) : Type := {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n) // IsOpenLevelIdeal n 𝔞}

def gω {W0 : BasicWeightData D} {n : ℕ} : Gen D n → OmT D c W0 n
  | Sum.inl p => Sum.inl p
  | Sum.inr w => Sum.inr (Sum.inl w)

def ModelReductionIso {W0 : BasicWeightData D} {n : ℕ} {𝔞' 𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞' ≤ 𝔞)
    (P' : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞')) (t' : OmT D c W0 n → ∀ i, Matrix (Fin (P'.rk i)) (Fin (P'.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞'))
    (P : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (t : OmT D c W0 n → ∀ i, Matrix (Fin (P.rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) : Prop :=
  ∃ (g : ∀ i, Matrix (Fin (P.rk i)) (Fin (P'.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
    (g' : ∀ i, Matrix (Fin (P'.rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)),
    (∀ i, g' i * g i = 1) ∧ (∀ i, g i * g' i = 1) ∧
    (∀ i, P.d i * g i = g (i + 1) * (P'.d i).map (Ideal.Quotient.factor h)) ∧
    ∀ ω, ChainHomotopic (fun i => (P'.d i).map (Ideal.Quotient.factor h)) (fun i => g' i * t ω i * g i)
      (fun i => (t' ω i).map (Ideal.Quotient.factor h))

def LocalModelHeckeRelations {A : Type} [CommRing A] {W0 : BasicWeightData D} {n : ℕ} (P : MinimalMatrixComplex A)
    (t : OmT D c W0 n → ∀ i, Matrix (Fin (P.rk i)) (Fin (P.rk i)) A) : Prop :=
  (∀ x y : Gen D n, ChainHomotopic P.d (fun i => t (gω x) i * t (gω y) i) (fun i => t (gω y) i * t (gω x) i)) ∧
  (∀ w : PlaceOutsideLevel D n, ChainHomotopic P.d (fun i => t (gω (Sum.inl (w, lastIndex₂ D))) i * t (gω (Sum.inr w)) i) 1) ∧
  (∀ (h : RamifiedHeckeFunction D c W0) (x : Gen D n), ChainHomotopic P.d (fun i => t (Sum.inr (Sum.inr (Sum.inl h))) i * t (gω x) i)
    (fun i => t (gω x) i * t (Sum.inr (Sum.inr (Sum.inl h))) i))

def MinimalModelUnique : Prop := OpsIn2 → GalStabIn → OpenFin → FinCc →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞' 𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h : 𝔞' ≤ 𝔞), IsOpenLevelIdeal n 𝔞' → IsOpenLevelIdeal n 𝔞 →
  ∀ (P' : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞')) (t' : OmT D c W0 n → ∀ i, Matrix (Fin (P'.rk i)) (Fin (P'.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞'))
    (ht' : ∀ ω, IsChain P'.d (t' ω)), SpecAtL W0 πU n 𝔞' P' t' ht' →
  ∀ (P : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (t : OmT D c W0 n → ∀ i, Matrix (Fin (P.rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
    (ht : ∀ ω, IsChain P.d (t ω)), SpecAtL W0 πU n 𝔞 P t ht →
  ModelReductionIso h P' t' P t

def MinimalModelDegreeBound : Prop := OpsIn2 → GalStabIn → OpenFin → FinCc →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  ∃ m : ℕ, ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → 𝔞 ≠ ⊤ →
  ∀ (P : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (t : OmT D c W0 n → ∀ i, Matrix (Fin (P.rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
    (ht : ∀ ω, IsChain P.d (t ω)), SpecAtL W0 πU n 𝔞 P t ht → ∀ i, m < i → P.rk i = 0

def MinimalModelHeckeRelations : Prop := OpsIn2 → GalStabIn → OpenFin → FinCc →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 →
  ∀ (P : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (t : OmT D c W0 n → ∀ i, Matrix (Fin (P.rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
    (ht : ∀ ω, IsChain P.d (t ω)), SpecAtL W0 πU n 𝔞 P t ht → LocalModelHeckeRelations P t

set_option maxHeartbeats 800000 in
def MinimalModelInverseLimit : Prop := IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (P : ∀ n (𝔞 : OpenIwasawaIdeal D c n), MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1))
    (t : ∀ n (𝔞 : OpenIwasawaIdeal D c n), OmT D c W0 n → ∀ i, Matrix (Fin ((P n 𝔞).rk i)) (Fin ((P n 𝔞).rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1))
    (ht : ∀ (n : ℕ) (𝔞 : OpenIwasawaIdeal D c n) (ω : OmT D c W0 n), IsChain (P n 𝔞).d (t n 𝔞 ω)),
    (∀ (n : ℕ) (𝔞 : OpenIwasawaIdeal D c n), SpecAtL W0 πU n 𝔞.1 (P n 𝔞) (t n 𝔞) (ht n 𝔞)) →
    (∀ (n : ℕ) (𝔞' 𝔞 : OpenIwasawaIdeal D c n) (h : 𝔞'.1 ≤ 𝔞.1), ModelReductionIso h (P n 𝔞') (t n 𝔞') (P n 𝔞) (t n 𝔞)) →
    (∃ m : ℕ, ∀ (n : ℕ) (𝔞 : OpenIwasawaIdeal D c n), 𝔞.1 ≠ ⊤ → ∀ i, m < i → (P n 𝔞).rk i = 0) →
    (∀ (n : ℕ) (𝔞 : OpenIwasawaIdeal D c n), LocalModelHeckeRelations (P n 𝔞) (t n 𝔞)) →
    ∃ C : Cx D c (RamifiedHeckeFunction D c W0), ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → C.SpecAt W0 πU n 𝔞


def LimitModelOfUniqueBounded : Prop := MinimalModelUnique → MinimalModelDegreeBound → MinimalModelHeckeRelations → MinimalModelInverseLimit → LimitModelOfCompleteness
end ArtinGalois.Fam
