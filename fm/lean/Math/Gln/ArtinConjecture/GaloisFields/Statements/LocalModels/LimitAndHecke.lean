import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.UniquenessAndRelations
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

def OperatorMatrixHomotopyRelations {B : Base} {D : Datum B} {c : Coef B} {A : Type} [CommRing A] {W0 : BasicWeightData D} {n : ℕ} {rk : ℕ → ℕ}
    (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A) (τ : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) :
    Prop :=
  (∀ x y : Gen D n, ChainHomotopic d (fun i => τ (gω x) i * τ (gω y) i) (fun i => τ (gω y) i * τ (gω x) i)) ∧
  (∀ w : PlaceOutsideLevel D n, ChainHomotopic d (fun i => τ (gω (Sum.inl (w, lastIndex₂ D))) i * τ (gω (Sum.inr w)) i) 1) ∧
  (∀ (h : RamifiedHeckeFunction D c W0) (x : Gen D n), ChainHomotopic d (fun i => τ (Sum.inr (Sum.inr (Sum.inl h))) i * τ (gω x) i)
    (fun i => τ (gω x) i * τ (Sum.inr (Sum.inr (Sum.inl h))) i))

def IsoMod {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {rk : ℕ → ℕ} (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n))
    (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n))
    (τ : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n)) (P : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
    (t : OmT D c W0 n → ∀ i, Matrix (Fin (P.rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) : Prop :=
  ∃ (g : ∀ i, Matrix (Fin (P.rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
    (g' : ∀ i, Matrix (Fin (rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)),
    (∀ i, g' i * g i = 1) ∧ (∀ i, g i * g' i = 1) ∧
    (∀ i, P.d i * g i = g (i + 1) * (d i).map (Ideal.Quotient.mk 𝔞)) ∧
    ∀ ω, ChainHomotopic (fun i => (d i).map (Ideal.Quotient.mk 𝔞)) (fun i => g' i * t ω i * g i)
      (fun i => (τ ω i).map (Ideal.Quotient.mk 𝔞))

def LimitModelAtLevel : Prop := IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ)
    (P : ∀ 𝔞 : OpenIwasawaIdeal D c n, MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1))
    (t : ∀ 𝔞 : OpenIwasawaIdeal D c n, OmT D c W0 n → ∀ i, Matrix (Fin ((P 𝔞).rk i)) (Fin ((P 𝔞).rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1)),
    (∀ (𝔞 : OpenIwasawaIdeal D c n) (ω : OmT D c W0 n), IsChain (P 𝔞).d (t 𝔞 ω)) →
    (∀ (𝔞' 𝔞 : OpenIwasawaIdeal D c n) (h : 𝔞'.1 ≤ 𝔞.1), ModelReductionIso h (P 𝔞') (t 𝔞') (P 𝔞) (t 𝔞)) →
    ∀ m : ℕ, (∀ 𝔞 : OpenIwasawaIdeal D c n, 𝔞.1 ≠ ⊤ → ∀ i, m < i → (P 𝔞).rk i = 0) →
    (∀ 𝔞 : OpenIwasawaIdeal D c n, LocalModelHeckeRelations (P 𝔞) (t 𝔞)) →
    ∃ (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n))
      (τ : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n)),
      (∀ i, d (i + 1) * d i = 0) ∧ (∀ i, m < i → rk i = 0) ∧ (∀ i a b, InMax D c n (d i a b)) ∧
      (∀ ω, IsChain d (τ ω)) ∧ OperatorMatrixHomotopyRelations d τ ∧ ∀ 𝔞 : OpenIwasawaIdeal D c n, IsoMod 𝔞.1 d τ (P 𝔞) (t 𝔞)

def HeckeX : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (rk : ℕ → ℕ)
    (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n))
    (τ : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n)),
    (∀ i, d (i + 1) * d i = 0) → (∀ ω, IsChain d (τ ω)) → OperatorMatrixHomotopyRelations d τ →
    ∃ opT : AbstractLevelHeckeAlgebra D c n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n),
      (∀ t, IsChain d (opT t)) ∧ (∀ s t, ChainHomotopic d (opT (s * t)) (fun i => opT s i * opT t i)) ∧
      (∀ s t, ChainHomotopic d (opT (s + t)) (fun i => opT s i + opT t i)) ∧ ChainHomotopic d (opT 1) 1 ∧
      (∀ s : LevelWeightDiamondAlgebra D c n, ChainHomotopic d (opT (algebraMap _ _ s)) (fun i => s • 1)) ∧
      (∀ (h : RamifiedHeckeFunction D c W0) (t : AbstractLevelHeckeAlgebra D c n), ChainHomotopic d (fun i => τ (Sum.inr (Sum.inr (Sum.inl h))) i * opT t i)
        (fun i => opT t i * τ (Sum.inr (Sum.inr (Sum.inl h))) i)) ∧
      (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ChainHomotopic d (opT (T D c n w (j.val + 1))) (τ (Sum.inl (w, j)))) ∧
      ∀ w : PlaceOutsideLevel D n, ChainHomotopic d (opT (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)))) (τ (Sum.inr (Sum.inl w)))

def InverseLimitOfLevelwiseLimit : Prop := LimitModelAtLevel → HeckeX → MinimalModelInverseLimit
end ArtinGalois.Fam
