import Gln.ArtinConjecture.GaloisFields.Statements.Families.CommutativeAlgebraLemmas
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def Cx.HasRankPattern (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) : Prop :=
  σ (levelIndicator {n | ∀ i, C.rk n i = r i}) = 1
def Cx.baseChangedDifferential (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) (i : ℕ) :
    Matrix (Fin (r (i + 1))) (Fin (r i)) R := matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i)
def Cx.tR (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) (t : bT D c) (i : ℕ) :
    Matrix (Fin (r i)) (Fin (r i)) R := matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opT n (t.at n) i)
def Cx.hR (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) (h : H) (i : ℕ) :
    Matrix (Fin (r i)) (Fin (r i)) R := matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opH n h i)
def Cx.gR (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) (γ : AbsGaloisRat) (i : ℕ) :
    Matrix (Fin (r i)) (Fin (r i)) R := matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opG n γ i)
def Cx.BaseChangeCycles₂ (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) {L : Type} [Field L] (yb : R →+* L)
    (i : ℕ) : Submodule L (Fin (r i) → L) := LinearMap.ker ((C.baseChangedDifferential σ r i).map yb).mulVecLin
def Cx.BaseChangedBoundaries₃ (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) {L : Type} [Field L] (yb : R →+* L) :
    ∀ i : ℕ, Submodule L (Fin (r i) → L)
  | 0 => ⊥
  | j + 1 => LinearMap.range ((C.baseChangedDifferential σ r j).map yb).mulVecLin
def Cx.GeneralizedEigenCycles (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) {L : Type} [Field L]
    (yt : bT D c →+* L) (yb : R →+* L) (i : ℕ) : Set (Fin (r i) → L) :=
  {x | x ∈ C.BaseChangeCycles₂ σ r yb i ∧ ∀ t : bT D c, ∃ k : ℕ,
    ((C.tR σ r t i).map yb - yt t • (1 : Matrix (Fin (r i)) (Fin (r i)) L)) ^ k *ᵥ x ∈ C.BaseChangedBoundaries₃ σ r yb i}
def Cx.IsIdempotentChainMapData (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) {K : Type} [Field K]
    (ρ : R →+* K) (y : bT D c →+* K) (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) : Prop :=
  C.HasRankPattern σ r ∧ y.comp (levelwiseAlgebraMap D c) = ρ.comp σ ∧ (e.map fun p => ρ p.2 * y p.1).sum = 1 ∧
  IsChain (C.baseChangedDifferential σ r) Ep ∧ (∀ i, Ep i * Ep i = Ep i) ∧ ChainHomotopic (C.baseChangedDifferential σ r) Ep (C.opE σ r e) ∧
  (∀ t : bT D c, ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Ep i * C.tR σ r t i) (fun i => C.tR σ r t i * Ep i)) ∧
  (∀ h : H, ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Ep i * C.hR σ r h i) (fun i => C.hR σ r h i * Ep i)) ∧
  ((∀ γ, GalK D γ → InvAt γ y) → ∀ γ, GalK D γ →
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Ep i * C.gR σ r γ i) (fun i => C.gR σ r γ i * Ep i)) ∧
  ∀ i, ∀ x ∈ C.BaseChangeCycles₂ σ r ρ i, (Ep i).map ρ *ᵥ x ∈ C.GeneralizedEigenCycles σ r y ρ i
def Cx.IsMinimalModelOfSummand (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) {K : Type} [Field K]
    (ρ : R →+* K) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R) : Prop :=
  (∀ i, dD (i + 1) * dD i = 0) ∧ (∃ m, ∀ i, m < i → rD i = 0) ∧ (∀ i a b, ρ (dD i a b) = 0) ∧
  (∀ i, C.baseChangedDifferential σ r i * f i = f (i + 1) * dD i) ∧ (∀ i, dD i * g i = g (i + 1) * C.baseChangedDifferential σ r i) ∧
  ChainHomotopic dD (fun i => g i * f i) 1 ∧ ChainHomotopic (C.baseChangedDifferential σ r) (fun i => f i * g i) Ep
def firstDifferentialIdeal {R : Type} [CommRing R] {rD : ℕ → ℕ} (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (β : ℕ) : Ideal R :=
  Ideal.span {x | ∃ a b, dD β a b = x}

def ExistsRankPatternAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (L : Type) [Field L] (y : bT D c →+* L), ∃ r : ℕ → ℕ, y (ind {n | ∀ i, C.rk n i = r i}) = 1
def PatternMatrixRingHom : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (R : Type) [CommRing R] (σ : bS D c →+* R),
  (∀ X Y : Set ℕ, X ⊆ Y → σ (levelIndicator X) = 1 → σ (levelIndicator (D := D) (c := c) Y) = 1) ∧
  (∀ (k1 k2 k3 : ℕ → ℕ) (a b e : ℕ), σ (levelIndicator {n | k1 n = a ∧ k2 n = b ∧ k3 n = e}) = 1 →
    ∀ (M : ∀ n, Matrix (Fin (k3 n)) (Fin (k2 n)) (LevelWeightDiamondAlgebra D c n)) (N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)),
      matrixFamilyInAlgebra σ b e M * matrixFamilyInAlgebra σ a b N = matrixFamilyInAlgebra σ a e (fun n => M n * N n)) ∧
  (∀ (k1 k2 : ℕ → ℕ) (a b : ℕ) (M N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)),
      matrixFamilyInAlgebra σ a b (fun n => M n + N n) = matrixFamilyInAlgebra σ a b M + matrixFamilyInAlgebra σ a b N ∧
      ∀ x : bS D c, matrixFamilyInAlgebra σ a b (fun n => x n • M n) = σ x • matrixFamilyInAlgebra σ a b M) ∧
  (∀ (k : ℕ → ℕ) (a : ℕ), σ (levelIndicator {n | k n = a}) = 1 →
    matrixFamilyInAlgebra σ a a (fun n => (1 : Matrix (Fin (k n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n))) = 1) ∧
  ∀ (L : Type) [Field L] (yt : bT D c →+* L) (yb : R →+* L), yt.comp (levelwiseAlgebraMap D c) = yb.comp σ →
    ∀ (k k' : ℕ → ℕ) (a b : ℕ), σ (levelIndicator {n | k n = a}) = 1 → σ (levelIndicator {n | k' n = b}) = 1 →
      ∃ (h1 : rankAtPoint yt k = a) (h2 : rankAtPoint yt k' = b), ∀ M : ∀ n, Matrix (Fin (k' n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n),
        matrixFamilyAtPoint yt M = ((matrixFamilyInAlgebra σ a b M).map yb).submatrix (finCongr h2) (finCongr h1)
def ExistsIdempotentChainMap : Prop := CoprimeFactorizationEtaleLift → ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (A : Type) [CommRing A] (σ : bS D c →+* A) (r : ℕ → ℕ) (K : Type) [Field K] (ρ0 : A →+* K)
    (y : bT D c →+* K), (∀ z : K, ∃ a b : A, ρ0 b ≠ 0 ∧ z * ρ0 b = ρ0 a) →
  y.comp (levelwiseAlgebraMap D c) = ρ0.comp σ → C.HasRankPattern σ r →
  ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* K),
    ρ.comp (algebraMap A A') = ρ0 ∧
  ∃ (e : List (bT D c × A')) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) A'),
    C.IsIdempotentChainMapData ((algebraMap A A').comp σ) r ρ y e Ep
def IdempotentImageLocallyFree : Prop := ∀ (A : Type) [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime] (m : ℕ) (E : Matrix (Fin m) (Fin m) A),
  E * E = E → ∃ u : A, u ∉ 𝔯 ∧ ∃ (k : ℕ) (U : Matrix (Fin m) (Fin k) (Localization.Away u))
    (V : Matrix (Fin k) (Fin m) (Localization.Away u)), V * U = 1 ∧ U * V = E.map (algebraMap A (Localization.Away u))
def ExistsMinimalModelOfSummand : Prop := LocalMinimalModelOfComplex → IdempotentImageLocallyFree → ∀ (A : Type) [CommRing A] (K : Type) [Field K] (ρ0 : A →+* K) (r : ℕ → ℕ)
  (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) A) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) A),
  (∀ i, d (i + 1) * d i = 0) → (∃ m, ∀ i, m < i → r i = 0) → IsChain d Ep → (∀ i, Ep i * Ep i = Ep i) →
  ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* K),
    ρ.comp (algebraMap A A') = ρ0 ∧
  ∃ (rD : ℕ → ℕ) (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A') (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A')
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A'),
    (∀ i, dD (i + 1) * dD i = 0) ∧ (∃ m, ∀ i, m < i → rD i = 0) ∧ (∀ i a b, ρ (dD i a b) = 0) ∧
    (∀ i, (d i).map (algebraMap A A') * f i = f (i + 1) * dD i) ∧
    (∀ i, dD i * g i = g (i + 1) * (d i).map (algebraMap A A')) ∧
    ChainHomotopic dD (fun i => g i * f i) 1 ∧
    ChainHomotopic (fun i => (d i).map (algebraMap A A')) (fun i => f i * g i) (fun i => (Ep i).map (algebraMap A A'))
def SummandDataBaseChange : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H) (R R' : Type) [CommRing R]
  [CommRing R'] (φ : R →+* R') (σ : bS D c →+* R) (r : ℕ → ℕ) (K : Type) [Field K] (ρ : R →+* K) (ρ' : R' →+* K),
  ρ'.comp φ = ρ → ∀ (y : bT D c →+* K) (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R)
    (rD : ℕ → ℕ) (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R),
  (C.IsIdempotentChainMapData σ r ρ y e Ep → C.IsIdempotentChainMapData (φ.comp σ) r ρ' y (e.map fun p => (p.1, φ p.2)) (fun i => (Ep i).map φ)) ∧
  (C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g → C.IsMinimalModelOfSummand (φ.comp σ) r ρ' (fun i => (Ep i).map φ) rD (fun i => (dD i).map φ)
    (fun i => (f i).map φ) (fun i => (g i).map φ))
def HeckeChainMapsSpanEnd : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (R : Type) [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) (K : Type) [Field K] (ρ : R →+* K) (y : bT D c →+* K)
    (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R),
  C.IsIdempotentChainMapData σ r ρ y e Ep → C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g → C.Simple D.β y →
  ∃ u : R, ρ u ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsUnit (φ u) →
    ∀ M : Matrix (Fin (rD D.β)) (Fin (rD D.β)) R',
      M ∈ Submodule.span R' (Set.range fun h : H => (g D.β * C.hR σ r h D.β * f D.β).map φ)
def SummandCharacterAndVanishing : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (R : Type) [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) (K : Type) [Field K] (ρ : R →+* K) (y : bT D c →+* K)
    (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R),
  C.IsIdempotentChainMapData σ r ρ y e Ep → C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g → C.Simple D.β y →
  (∀ M : Matrix (Fin (rD D.β)) (Fin (rD D.β)) R, M ∈ Submodule.span R (Set.range fun h : H => g D.β * C.hR σ r h D.β * f D.β)) →
  (∀ i < D.β, rD i = 0) ∧ ∃ θ : bT D c →+* R ⧸ firstDifferentialIdeal dD D.β,
    θ.comp (levelwiseAlgebraMap D c) = (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β)).comp σ ∧
    (∀ t x, θ t = Ideal.Quotient.mk (firstDifferentialIdeal dD D.β) x → ρ x = y t) ∧
    (e.map fun p => Ideal.Quotient.mk (firstDifferentialIdeal dD D.β) p.2 * θ p.1).sum = 1 ∧
    ∀ t : bT D c, (g D.β * C.tR σ r t D.β * f D.β).map (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β)) =
      θ t • (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) (R ⧸ firstDifferentialIdeal dD D.β))
def SimplePointSummandProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (R : Type) [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) (K : Type) [Field K] (ρ : R →+* K) (y : bT D c →+* K)
    (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R) (θ : bT D c →+* R ⧸ firstDifferentialIdeal dD D.β),
  C.IsIdempotentChainMapData σ r ρ y e Ep → C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g → C.Simple D.β y →
  (∀ M : Matrix (Fin (rD D.β)) (Fin (rD D.β)) R, M ∈ Submodule.span R (Set.range fun h : H => g D.β * C.hR σ r h D.β * f D.β)) →
  (∀ i < D.β, rD i = 0) → θ.comp (levelwiseAlgebraMap D c) = (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β)).comp σ →
  (∀ t : bT D c, (g D.β * C.tR σ r t D.β * f D.β).map (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β)) =
      θ t • (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) (R ⧸ firstDifferentialIdeal dD D.β))) →
  ∀ (L : Type) [Field L] (yt : bT D c →+* L) (yb : R →+* L), yt.comp (levelwiseAlgebraMap D c) = yb.comp σ →
    (e.map fun p => yb p.2 * yt p.1).sum ≠ 0 →
    (C.OccursInDegree D.β yt ↔ PointFactorsThroughQuotient θ yt yb) ∧ (PointFactorsThroughQuotient θ yt yb → C.Simple D.β yt ∧ C.hdim yt D.β = rD D.β)
def UnobstructedDifferentialVanishes : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (R : Type) [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) (K : Type) [Field K] (ρ : R →+* K) (y : bT D c →+* K)
    (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R),
  C.IsIdempotentChainMapData σ r ρ y e Ep → C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g → C.IsUnobstructed₂ D.β y →
  ∃ u : R, ρ u ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsUnit (φ u) → (dD D.β).map φ = 0
def SummandFibresOfZeroDifferential : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (R : Type) [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) (K : Type) [Field K] (ρ : R →+* K) (y : bT D c →+* K)
    (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R),
  C.IsIdempotentChainMapData σ r ρ y e Ep → C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g → C.IsUnobstructed₂ D.β y → dD D.β = 0 →
  ∃ u : R, ρ u ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsUnit (φ u) →
    ∀ (L : Type) [Field L] (yt : bT D c →+* L) (yb : R' →+* L), yt.comp (levelwiseAlgebraMap D c) = (yb.comp φ).comp σ →
      (e.map fun p => yb (φ p.2) * yt p.1).sum ≠ 0 →
      (∀ t : bT D c, (g D.β * C.tR σ r t D.β * f D.β).map (yb.comp φ) =
        yt t • (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) L)) →
      C.Simple D.β yt → C.IsUnobstructed₂ D.β yt
def SimplePointLiftingOfPieces : Prop := CoprimeFactorizationEtaleLift → LocalMinimalModelOfComplex → ExistsRankPatternAtPoint → PatternMatrixRingHom → ExistsIdempotentChainMap → IdempotentImageLocallyFree → ExistsMinimalModelOfSummand → SummandDataBaseChange → HeckeChainMapsSpanEnd → SummandCharacterAndVanishing → SimplePointSummandProperty → UnobstructedDifferentialVanishes →
  SummandFibresOfZeroDifferential → SimplePointLifting
end ArtinGalois.Fam
