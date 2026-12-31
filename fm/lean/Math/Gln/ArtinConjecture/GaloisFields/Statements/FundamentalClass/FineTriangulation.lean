import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.ExistenceUniqueness
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FineTriangulation
open Classical ArtinGalois.HermitianSpaceCohomology ArtinGalois.TSpace Filter Topology
section TriF
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : Base K p} {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
  {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
  {C Cell : Type} [Group C] [MulAction C Cell]
structure IsTriF (X : EquivariantCellComplex C Cell) (F : Sys X R M) (rep : Cell → Fr B n) (vx : Cell → List (RealMajorant B n)) : Prop where
  tri : IsTri A ρ X F rep vx
  distinct : ∀ σ τ (k k' : ℕ) (γ γ' : U B.X A) (u u' : 𝒰), k < (vx σ).length → k' < (vx σ).length →
    actF γ u (rep τ) = rep σ → actF γ' u' (rep τ) = rep σ →
    (vx τ).map (majorantAction₂ γ) = (vx σ).eraseIdx k → (vx τ).map (majorantAction₂ γ') = (vx σ).eraseIdx k' → k = k'
  locfin : ∀ a x, Valid A a → x ∈ cone → ∃ N ∈ nhds x,
    {q : Cell × U B.X A × 𝒰 | actF q.2.1 q.2.2 (rep q.1) = a ∧
      (convexHull ℝ {y | y ∈ (vx q.1).map (majorantAction₂ q.2.1)} ∩ N).Nonempty}.Finite
end TriF

def TriFineExF : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M),
    Hyp B n A 𝒰 → Odd n →
    ∃ (Cell : Type) (_ : MulAction Unit Cell) (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
      (vx : Cell → List (RealMajorant B n)), IsTriF A ρ X F rep vx ∧ Fine A X rep vx

def TopPairF : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (Cell : Type) [MulAction Unit Cell] (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)) (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n),
    Hyp B n A 𝒰 → ActValid → OrientInv → IsTriF A ρ X F rep vx →
    ∀ τ, X.dim τ + 1 = dimY B n → ∑ᶠ σ, X.inc σ τ * orient o (vf (vx σ)) = 0

def TopChainIsRelativeCycleFace : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (Cell : Type) [MulAction Unit Cell] (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)) (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (ε ε' : ℝ)
    (h : (topIn A X rep vx ε').Finite),
    Hyp B n A 𝒰 → ActValid → IsTriF A ρ X F rep vx → 0 < ε' → ε' ≤ ε →
    (∀ τ, X.dim τ + 1 = dimY B n → ∑ᶠ σ, X.inc σ τ * orient o (vf (vx σ)) = 0) →
    0 < dimY B n → ∀ f : Fr B n → (Fin (dimY B n) → RealMajorant B n) → ℤ,
    (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, f (actF γ u a) (majorantAction₂ γ ∘ t) = f a t) → (∀ a t, Bd A ε a.1 (Set.range t) → f a t = 0) →
    ∑ σ ∈ (orientedTopChain A o X rep vx ε' h).support, orientedTopChain A o X rep vx ε' h σ *
      ∑ k : Fin (dimY B n + 1), (-1) ^ k.val * f σ.1 (σ.2 ∘ k.succAbove) = 0

def TopChainCoversOnceFace : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (Cell : Type) [MulAction Unit Cell] (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)) (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (ε : ℝ)
    (h : (topIn A X rep vx (ε / 2)).Finite),
    Hyp B n A 𝒰 → ActValid → ShortVectorsIsotropicLengthConvex → IsTriF A ρ X F rep vx → 0 < ε → ε ≤ 1 →
    ∀ a x₀, Valid A a → x₀ ∈ cone → EpsilonShortVectorSpan A ε a.1 x₀ = ⊥ → ∀ᶠ x in nhds x₀,
    (∀ σ ∈ (orientedTopChain A o X rep vx (ε / 2) h).support, ∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, actF γ u a = σ.1 →
      ∀ k : Fin (dimY B n + 1), majorantAction₂ γ x ∉ convexHull ℝ (Set.range (σ.2 ∘ k.succAbove))) →
    ∑ σ ∈ (orientedTopChain A o X rep vx (ε / 2) h).support, orientedTopChain A o X rep vx (ε / 2) h σ * orient o σ.2 *
      (Nat.card {γ : U B.X A // (∃ u ∈ 𝒰, actF γ.1 u a = σ.1) ∧ majorantAction₂ γ.1 x ∈ convexHull ℝ (Set.range σ.2)} : ℤ) = 1

def FundamentalChainExistsOfFace : Prop := TriFineExF → TopPairF → TopChainIsRelativeCycleFace → TopChainCoversOnceFace → ActValid → OrientInv → ShortVectorsIsotropicLengthConvex → FundEx

end ArtinGalois.FineTriangulation
