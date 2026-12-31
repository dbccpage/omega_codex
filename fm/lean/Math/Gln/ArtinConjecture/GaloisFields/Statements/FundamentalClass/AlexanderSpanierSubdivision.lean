import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.FineTriangulation
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FineTriangulation
open Classical ArtinGalois.HermitianSpaceCohomology Filter Topology

section Sd
variable {V : Type} [AddCommGroup V] [Module ℝ V]
def bary {k : ℕ} (t : Fin (k + 1) → V) : V := ((k : ℝ) + 1)⁻¹ • ∑ i, t i
def coneC {k : ℕ} (b : V) (c : (Fin (k + 1) → V) →₀ ℤ) : (Fin (k + 2) → V) →₀ ℤ :=
  c.mapDomain fun t => (Fin.cons b t : Fin (k + 2) → V)
def bdS {k : ℕ} (t : Fin (k + 2) → V) : (Fin (k + 1) → V) →₀ ℤ :=
  ∑ j : Fin (k + 2), Finsupp.single (t ∘ j.succAbove) ((-1 : ℤ) ^ j.val)
def bdC {k : ℕ} (c : (Fin (k + 2) → V) →₀ ℤ) : (Fin (k + 1) → V) →₀ ℤ := c.sum fun t m => m • bdS t
def sdS : ∀ k : ℕ, (Fin (k + 1) → V) → (Fin (k + 1) → V) →₀ ℤ
  | 0, t => Finsupp.single t 1
  | k + 1, t => coneC (bary t) (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • sdS k (t ∘ j.succAbove))
def barycentricSubdivisionChain {k : ℕ} (c : (Fin (k + 1) → V) →₀ ℤ) : (Fin (k + 1) → V) →₀ ℤ := c.sum fun t m => m • sdS k t
def hoS : ∀ k : ℕ, (Fin (k + 1) → V) → (Fin (k + 2) → V) →₀ ℤ
  | 0, _ => 0
  | k + 1, t => coneC (bary t) (sdS (k + 1) t - Finsupp.single t 1 -
      ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • hoS k (t ∘ j.succAbove))
end Sd

def BdBd : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (k : ℕ) (t : Fin (k + 3) → V), bdC (bdS t) = 0
def SdBd : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (k : ℕ) (t : Fin (k + 2) → V),
  bdC (sdS (k + 1) t) = barycentricSubdivisionChain (bdS t)
def HoBd : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (k : ℕ) (t : Fin (k + 2) → V),
  bdC (hoS (k + 1) t) = sdS (k + 1) t - Finsupp.single t 1 -
    ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • hoS k (t ∘ j.succAbove)
def SdHull : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (k : ℕ) (t : Fin (k + 1) → V),
  (∀ s ∈ (sdS k t).support, ∀ i, s i ∈ convexHull ℝ (Set.range t)) ∧
  ∀ s ∈ (hoS k t).support, ∀ i, s i ∈ convexHull ℝ (Set.range t)
def SdNat : Prop := ∀ (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) (k : ℕ)
  (t : Fin (k + 1) → V), sdS k (L ∘ t) = (sdS k t).mapDomain (fun s => L ∘ s) ∧
    hoS k (L ∘ t) = (hoS k t).mapDomain (fun s => L ∘ s)
def SdMesh : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) (t : Fin (k + 1) → V) (D : ℝ),
  (∀ i j, ‖t i - t j‖ ≤ D) → ∀ s ∈ (sdS k t).support, ∀ i j, ‖s i - s j‖ ≤ (k : ℝ) / (k + 1) * D

section Y
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : Base K p} {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
def subdivideChain (ch : Chain B n) : Chain B n :=
  ch.sum fun σ m => m • (sdS (dimY B n) σ.2).mapDomain (fun t => (σ.1, t))
def pair {N : Type} [AddCommGroup N] (ch : Chain B n) (f : DegreeComponent B n N (dimY B n)) : N :=
  ∑ σ ∈ ch.support, ch σ • f σ.1 σ.2
def RelCyc (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (ε : ℝ) (ch : Chain B n) : Prop :=
  (∀ σ ∈ ch.support, Valid A σ.1 ∧ ∀ k, σ.2 k ∈ cone) ∧
  (0 < dimY B n → ∀ f : Fr B n → (Fin (dimY B n) → RealMajorant B n) → ℤ,
    (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, f (actF γ u a) (majorantAction₂ γ ∘ t) = f a t) → (∀ a t, Bd A ε a.1 (Set.range t) → f a t = 0) →
    ∑ σ ∈ ch.support, ch σ * ∑ k : Fin (dimY B n + 1), (-1) ^ k.val * f σ.1 (σ.2 ∘ k.succAbove) = 0)
end Y

def SdCyc : Prop := ActValid → ShortVectorsIsotropicLengthConvex → ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => ∀ ε ch, 0 < ε →
  RelCyc A 𝒰 ε ch → RelCyc A 𝒰 ε (subdivideChain ch)
def SdPairRel : Prop := ActValid → ShortVectorsIsotropicLengthConvex → ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => ∀ ε ch, 0 < ε → RelCyc A 𝒰 ε ch →
  ∀ (N : Type) [AddCommGroup N] (f : DegreeComponent B n N (dimY B n)),
    (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, f (actF γ u a) (majorantAction₂ γ ∘ t) = f a t) →
    (∀ a t, Valid A a → (∀ k, t k ∈ cone) → Bd A ε a.1 (Set.range t) → f a t = 0) →
    (∀ a t, Valid A a → (∀ k, t k ∈ cone) → ArtinGalois.RelativeCocycleSlantOperator.homogeneousCoboundary (f a) t = 0) →
    pair (subdivideChain ch) f = pair ch f
def MeshZero : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => ∀ ε ch, RelCyc A 𝒰 ε ch →
  ∀ (N : Type) [AddCommGroup N] (g : DegreeComponent B n N (dimY B n)),
    (∀ a x, Valid A a → x ∈ cone → ∃ W ∈ nhds x, ∀ t : Fin (dimY B n + 1) → RealMajorant B n, (∀ k, t k ∈ W) → g a t = 0) →
    ∀ᶠ m in atTop, pair (subdivideChain^[m] ch) g = 0
def BdZero : Prop := ActValid → ShortVectorsIsotropicLengthConvex → ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => 0 < dimY B n → ∀ ε ch, 0 < ε →
  RelCyc A 𝒰 ε ch → ∀ (N : Type) [AddCommGroup N] (e : Fr B n → (Fin (dimY B n) → RealMajorant B n) → N),
    (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, e (actF γ u a) (majorantAction₂ γ ∘ t) = e a t) →
    (∀ a x, Valid A a → x ∈ cone → EpsilonShortVectorSpan A ε a.1 x ≠ ⊥ → ∃ W ∈ nhds x, ∀ t : Fin (dimY B n) → RealMajorant B n, (∀ k, t k ∈ W) → e a t = 0) →
    ∀ᶠ m in atTop, ∑ σ ∈ (subdivideChain^[m] ch).support, (subdivideChain^[m] ch) σ •
      ∑ k : Fin (dimY B n + 1), ((-1 : ℤ) ^ k.val) • e σ.1 (σ.2 ∘ k.succAbove) = 0
def PtRel : Prop := ActValid → ShortVectorsIsotropicLengthConvex → ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => ∀ o ε a x, 0 < ε → Valid A a → x ∈ cone →
  EpsilonShortVectorSpan A ε a.1 x = ⊥ → ∀ a' t, Bd A ε a'.1 (Set.range t) → pt A 𝒰 o a x a' t = 0

def AlexanderSpanierThickPart : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => Odd n → ∀ o ε, 0 < ε → ε ≤ 1 →
  ∀ (N : Type) [AddCommGroup N] (f : DegreeComponent B n N (dimY B n)),
    (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, f (actF γ u a) (majorantAction₂ γ ∘ t) = f a t) →
    (∀ a t, Valid A a → (∀ k, t k ∈ cone) → Bd A ε a.1 (Set.range t) → f a t = 0) →
    (∀ a t, Valid A a → (∀ k, t k ∈ cone) → ArtinGalois.RelativeCocycleSlantOperator.homogeneousCoboundary (f a) t = 0) →
    ∃ (P : Finset (Fr B n × RealMajorant B n)) (c : Fr B n × RealMajorant B n → N) (e : Fr B n → (Fin (dimY B n) → RealMajorant B n) → N)
      (g : DegreeComponent B n N (dimY B n)),
      (∀ q ∈ P, Valid A q.1 ∧ q.2 ∈ cone ∧ EpsilonShortVectorSpan A ε q.1.1 q.2 = ⊥) ∧
      (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, e (actF γ u a) (majorantAction₂ γ ∘ t) = e a t) ∧
      (∀ a x, Valid A a → x ∈ cone → EpsilonShortVectorSpan A ε a.1 x ≠ ⊥ →
        ∃ W ∈ nhds x, ∀ t : Fin (dimY B n) → RealMajorant B n, (∀ k, t k ∈ W) → e a t = 0) ∧
      (dimY B n = 0 → ∀ a t, e a t = 0) ∧
      (∀ a x, Valid A a → x ∈ cone → ∃ W ∈ nhds x, ∀ t : Fin (dimY B n + 1) → RealMajorant B n, (∀ k, t k ∈ W) → g a t = 0) ∧
      ∀ a t, Valid A a → (∀ k, t k ∈ cone) →
        f a t = ∑ q ∈ P, pt A 𝒰 o q.1 q.2 a t • c q +
          ∑ k : Fin (dimY B n + 1), ((-1 : ℤ) ^ k.val) • e a (t ∘ k.succAbove) + g a t

def FundUniqueJ2 : Prop := AlexanderSpanierThickPart → SdCyc → SdPairRel → MeshZero → BdZero → PtRel → PtCocycle → PairPt → LexDeg →
  ActValid → Free → Proper → OrientInv → ShortVectorsIsotropicLengthConvex → FundUnique

def TriFineExG : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M),
    Hyp B n A 𝒰 → Odd n → ∀ ε : ℝ, 0 < ε →
    ∃ (Cell : Type) (_ : MulAction Unit Cell) (X : ArtinGalois.TSpace.EquivariantCellComplex Unit Cell) (F : ArtinGalois.TSpace.Sys X R M)
      (rep : Cell → Fr B n) (vx : Cell → List (RealMajorant B n)), IsTriF A ρ X F rep vx ∧ (topIn A X rep vx ε).Finite
def FundamentalChainExistsOfSingle : Prop := TriFineExG → TopPairF → TopChainIsRelativeCycleFace → TopChainCoversOnceFace → ActValid → OrientInv → ShortVectorsIsotropicLengthConvex → FundEx

end ArtinGalois.FineTriangulation
