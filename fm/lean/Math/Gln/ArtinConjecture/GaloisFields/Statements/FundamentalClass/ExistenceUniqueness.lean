import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.KernelOperators
import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.RegularTriangulation
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FineTriangulation
open Classical ArtinGalois.HermitianSpaceCohomology ArtinGalois.TSpace Filter Topology

section Defs
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : Base K p} {n : ℕ} (A : Matrix (Fin n) (Fin n) K)

def vf (l : List (RealMajorant B n)) : Fin (dimY B n + 1) → RealMajorant B n := fun k => l.getD k.val 0

def ev (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (i : Fin (dimY B n)) : RealMajorant B n :=
  fun σ a b => if σ = (o i).1 ∧ a = (o i).2.1 ∧ b = (o i).2.2 then 1 else 0

def lex (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (x : RealMajorant B n) (s : ℝ) : RealMajorant B n :=
  x + ∑ i : Fin (dimY B n), s ^ (i.val + 1) • ev o i

def pt (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (a : Fr B n) (x : RealMajorant B n) :
    DegreeComponent B n ℤ (dimY B n) := fun a' t =>
  if Valid A a' ∧ ∀ k, t k ∈ cone then
    orient o t * (Nat.card {γ : U B.X A // (∃ u ∈ 𝒰, actF γ.1 u a = a') ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), majorantAction₂ γ.1 (lex o x s) ∈ convexHull ℝ (Set.range t)} : ℤ)
  else 0

section Tri
variable {Cell : Type} [MulAction Unit Cell]
def topIn (X : EquivariantCellComplex Unit Cell) (rep : Cell → Fr B n) (vx : Cell → List (RealMajorant B n)) (ε : ℝ) : Set Cell :=
  {σ | X.dim σ = dimY B n ∧ ¬ Bd A ε (rep σ).1 {x | x ∈ vx σ}}
def Fine (X : EquivariantCellComplex Unit Cell) (rep : Cell → Fr B n) (vx : Cell → List (RealMajorant B n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → (topIn A X rep vx ε).Finite
def orientedTopChain (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (X : EquivariantCellComplex Unit Cell) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)) (ε : ℝ) (h : (topIn A X rep vx ε).Finite) : Chain B n :=
  ∑ σ ∈ h.toFinset, Finsupp.single (rep σ, vf (vx σ)) (orient o (vf (vx σ)))
end Tri
end Defs


abbrev Hyp {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ 0 < n ∧ Positive B.X A ∧ IsLevel B n 𝒰

def TriFineEx : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M),
    Hyp B n A 𝒰 → Odd n →
    ∃ (Cell : Type) (_ : MulAction Unit Cell) (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
      (vx : Cell → List (RealMajorant B n)), IsTri2 A ρ X F rep vx ∧ Fine A X rep vx

def TopPair : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (Cell : Type) [MulAction Unit Cell] (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)) (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n),
    Hyp B n A 𝒰 → ActValid → OrientInv → IsTri2 A ρ X F rep vx →
    ∀ τ, X.dim τ + 1 = dimY B n → ∑ᶠ σ, X.inc σ τ * orient o (vf (vx σ)) = 0

def TopChainIsRelativeCycle : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (Cell : Type) [MulAction Unit Cell] (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)) (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (ε ε' : ℝ)
    (h : (topIn A X rep vx ε').Finite),
    Hyp B n A 𝒰 → ActValid → IsTri2 A ρ X F rep vx → 0 < ε' → ε' ≤ ε →
    (∀ τ, X.dim τ + 1 = dimY B n → ∑ᶠ σ, X.inc σ τ * orient o (vf (vx σ)) = 0) →
    0 < dimY B n → ∀ f : Fr B n → (Fin (dimY B n) → RealMajorant B n) → ℤ,
    (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, f (actF γ u a) (majorantAction₂ γ ∘ t) = f a t) → (∀ a t, Bd A ε a.1 (Set.range t) → f a t = 0) →
    ∑ σ ∈ (orientedTopChain A o X rep vx ε' h).support, orientedTopChain A o X rep vx ε' h σ *
      ∑ k : Fin (dimY B n + 1), (-1) ^ k.val * f σ.1 (σ.2 ∘ k.succAbove) = 0

def TopChainCoversOnce : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (Cell : Type) [MulAction Unit Cell] (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)) (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (ε : ℝ)
    (h : (topIn A X rep vx (ε / 2)).Finite),
    Hyp B n A 𝒰 → ActValid → ShortVectorsIsotropicLengthConvex → IsTri2 A ρ X F rep vx → 0 < ε → ε ≤ 1 →
    ∀ a x₀, Valid A a → x₀ ∈ cone → EpsilonShortVectorSpan A ε a.1 x₀ = ⊥ → ∀ᶠ x in nhds x₀,
    (∀ σ ∈ (orientedTopChain A o X rep vx (ε / 2) h).support, ∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, actF γ u a = σ.1 →
      ∀ k : Fin (dimY B n + 1), majorantAction₂ γ x ∉ convexHull ℝ (Set.range (σ.2 ∘ k.succAbove))) →
    ∑ σ ∈ (orientedTopChain A o X rep vx (ε / 2) h).support, orientedTopChain A o X rep vx (ε / 2) h σ * orient o σ.2 *
      (Nat.card {γ : U B.X A // (∃ u ∈ 𝒰, actF γ.1 u a = σ.1) ∧ majorantAction₂ γ.1 x ∈ convexHull ℝ (Set.range σ.2)} : ℤ) = 1

def FundExJ : Prop := TriFineEx → TopPair → TopChainIsRelativeCycle → TopChainCoversOnce → ActValid → OrientInv → ShortVectorsIsotropicLengthConvex → FundEx

def LexDeg : Prop := ∀ (d : ℕ) (t : Fin (d + 2) → Fin d → ℝ) (y : Fin d → ℝ),
  ∑ k : Fin (d + 2), (-1 : ℤ) ^ k.val *
    (SignType.sign (Matrix.of fun i j : Fin d => (t (k.succAbove j.succ) - t (k.succAbove 0)) i).det : ℤ) *
    (if ∀ᶠ s in 𝓝[>] (0 : ℝ), y + ∑ i : Fin d, s ^ (i.val + 1) • Pi.single i (1 : ℝ) ∈
        convexHull ℝ (Set.range (t ∘ k.succAbove)) then 1 else 0) = 0

def PtCocycle : Prop := LexDeg → ActValid → Free → Proper → OrientInv → ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => ∀ o a x,
  Valid A a → x ∈ cone →
  (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a' t, pt A 𝒰 o a x (actF γ u a') (majorantAction₂ γ ∘ t) = pt A 𝒰 o a x a' t) ∧
  ∀ a' (t : Fin (dimY B n + 2) → RealMajorant B n), Valid A a' → (∀ k, t k ∈ cone) → ArtinGalois.RelativeCocycleSlantOperator.homogeneousCoboundary (pt A 𝒰 o a x a') t = 0

def PairPt : Prop := ActValid → Free → Proper → OrientInv → ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => ∀ o ε ch a x, 0 < ε → ε ≤ 1 →
  IsFund A 𝒰 o ε ch → Valid A a → x ∈ cone → EpsilonShortVectorSpan A ε a.1 x = ⊥ →
  ∑ σ ∈ ch.support, ch σ * pt A 𝒰 o a x σ.1 σ.2 = 1

def CycleN : Prop := ActValid → ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => ∀ o ε ch, IsFund A 𝒰 o ε ch →
  ∀ (N : Type) [AddCommGroup N] (e : Fr B n → (Fin (dimY B n) → RealMajorant B n) → N),
  (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, e (actF γ u a) (majorantAction₂ γ ∘ t) = e a t) → (∀ a t, Bd A ε a.1 (Set.range t) → e a t = 0) →
  ∑ σ ∈ ch.support, ch σ • ∑ k : Fin (dimY B n + 1), ((-1 : ℤ) ^ k.val) • e σ.1 (σ.2 ∘ k.succAbove) = 0

def RelGen : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => Odd n → ∀ o ε, 0 < ε → ε ≤ 1 →
  ∀ (N : Type) [AddCommGroup N] (f : DegreeComponent B n N (dimY B n)),
    (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, f (actF γ u a) (majorantAction₂ γ ∘ t) = f a t) →
    (∀ a t, Valid A a → (∀ k, t k ∈ cone) → Bd A ε a.1 (Set.range t) → f a t = 0) →
    (∀ a t, Valid A a → (∀ k, t k ∈ cone) → ArtinGalois.RelativeCocycleSlantOperator.homogeneousCoboundary (f a) t = 0) →
    ∃ (P : Finset (Fr B n × RealMajorant B n)) (c : Fr B n × RealMajorant B n → N) (e : Fr B n → (Fin (dimY B n) → RealMajorant B n) → N),
      (∀ q ∈ P, Valid A q.1 ∧ q.2 ∈ cone ∧ EpsilonShortVectorSpan A ε q.1.1 q.2 = ⊥) ∧
      (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, e (actF γ u a) (majorantAction₂ γ ∘ t) = e a t) ∧
      (∀ a t, Bd A ε a.1 (Set.range t) → e a t = 0) ∧
      ∀ a t, Valid A a → (∀ k, t k ∈ cone) →
        f a t = ∑ q ∈ P, pt A 𝒰 o q.1 q.2 a t • c q + ∑ k : Fin (dimY B n + 1), ((-1 : ℤ) ^ k.val) • e a (t ∘ k.succAbove)

def FundUniqueJ : Prop := RelGen → PairPt → CycleN → ActValid → Free → Proper → OrientInv → FundUnique

end ArtinGalois.FineTriangulation
