import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.SimplicialApproximation
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.Subdivision
import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.OrderedSubdivision
import Gln.ArtinConjecture.GaloisFields.Statements.TwistedChains.SmallCovering
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.SmallRelativeCycleSubdivision
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.RelativeCycleDegree ArtinSoluble

section comb
variable {Z : Type} {m : ℕ}
def cs {d : ℕ} (D : (Fin d → Z) →₀ ℤ) (f : (Fin d → Z) → ℂ) : ℂ := ∑ σ ∈ D.support, (D σ : ℂ) * f σ
def bs (P : (Fin (m + 1) → Z) →₀ ℤ) (f : (Fin m → Z) → ℂ) : ℂ :=
  ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (m + 1), (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i))
def fs (e : m = m - 1 + 1) (D : (Fin m → Z) →₀ ℤ) (f : (Fin (m - 1) → Z) → ℂ) : ℂ :=
  ∑ σ ∈ D.support, (D σ : ℂ) * ∑ k : Fin (m - 1 + 1), (-1 : ℂ) ^ k.val * f (fun a => σ (e ▸ k.succAbove a))
def IsInvariantCochain₂ {G : Type} (act : G → Z → Z) {d : ℕ} (f : (Fin d → Z) → ℂ) : Prop := ∀ g σ, f (fun i => act g (σ i)) = f σ
end comb
def PrismSorting : Prop := ∀ (Z G : Type) (act : G → Z → Z) (m : ℕ) (e : m = m - 1 + 1) (T : Set (Fin m → Z)) (φ : Z → Z) (ty : Z → Fin m)
  (D : (Fin m → Z) →₀ ℤ) (B : (Fin (m - 1) → Z) →₀ ℤ), (∀ g z, φ (act g z) = act g (φ z)) →
  (∀ g, ∀ σ ∈ T, (fun i => act g (σ i)) ∈ T) → (∀ σ ∈ T, ∀ i, ty (σ i) = i) →
  (∀ g, ∃ g', ∀ z, act g' (act g z) = z) →
  (∀ σ' ∈ D.support, ∃ σ ∈ T, ∀ i, φ (σ' i) ∈ Set.range σ) → (∀ τ ∈ B.support, ∃ σ ∈ T, ∀ i, φ (τ i) ∈ Set.range σ) →
  (∀ f, IsInvariantCochain₂ act f → fs e D f = cs B f) →
  ∃ (a : (Fin m → Z) →₀ ℤ) (P : (Fin (m + 1) → Z) →₀ ℤ) (R : (Fin m → Z) →₀ ℤ), (∀ σ ∈ a.support, σ ∈ T) ∧
    (∀ τ ∈ P.support, ∃ σ ∈ D.support, ∀ i, τ i ∈ Set.range σ ∪ Set.range (φ ∘ σ)) ∧
    (∀ ρ ∈ R.support, ∃ τ ∈ B.support, ∀ i, ρ i ∈ Set.range τ ∪ Set.range (φ ∘ τ)) ∧
    ∀ f, IsInvariantCochain₂ act f → cs D f = cs a f + bs P f + cs R f

def F2F {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (S : Set (Fin n → E)) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ S, ∀ t t' : Fin n → ℝ, (∀ i, 0 ≤ t i) → (∀ i, 0 ≤ t' i) → ∑ i, t i • s i = ∑ i, t' i • s' i →
    ∀ i, t i = t' i ∧ (t i ≠ 0 → s i = s' i)
def OrdSub2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (b0 : Module.Basis (Fin n) ℝ E) (Ω : Set E) (G : Type) [Group G] (act : G →* (E ≃L[ℝ] E))
    (𝒱 : Set (Set E)) (F : Set (List E)),
    ArtinGalois.TFan.OpenCone Ω → ArtinGalois.TFan.IsSimplicialFan Ω F → ArtinGalois.TFan.Inv act F → ArtinGalois.TFan.FanSubordinate F 𝒱 →
    ∃ S : Set (Fin n → E), ArtinGalois.OrderedFanSubdivision.Good b0 Ω act 𝒱 S ∧ F2F S
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def InC (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) (z : X.Z) : Prop :=
  (∀ i, (σ i).2 = z.2) ∧ ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i) ∧ z.1 = ∑ i, t i • (σ i).1
structure InvariantTypedFan (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (ε : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z)) : Prop where
  inv : ∀ g, ∀ σ ∈ T, ArtinGalois.SmallTriangulationOrientation.tr X g σ ∈ T
  fine : ∀ σ ∈ T, ArtinGalois.LoewnerFineOrderedFan.Fine X ε σ
  nd : ∀ σ ∈ T, X.orient o σ ≠ 0
  cov : ∀ z : X.Z, z.1 ∈ X.cone → ∃ σ ∈ T, InC X σ z
  f2f : ∀ q, F2F {s : Fin (Fintype.card X.ι) → X.H | ArtinGalois.FineOrderedFan.lift X s q ∈ T}
  lf : ∀ z : X.Z, z.1 ∈ X.cone → ∃ V ∈ nhds z.1, {σ | σ ∈ T ∧ ∃ y ∈ V, InC X σ (y, z.2)}.Finite
def FineFanForAllSetups : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι),
  X.Std → ∀ ε : ℝ, 0 < ε → ∃ T, InvariantTypedFan X o ε T
def FineFanOfOrderedSubdivision : Prop := ArtinGalois.TFan.PFanRays → OrdSub2 → FineFanForAllSetups
def LargestWeightVertexMap : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (ε : ℝ) T,
  0 < Fintype.card X.ι → InvariantTypedFan X o ε T → ∃ (φ : X.Z → X.Z) (ty : X.Z → Fin (Fintype.card X.ι)), (∀ g z, φ (X.vertexAction₂ g z) = X.vertexAction₂ g (φ z)) ∧
    (∀ σ ∈ T, ∀ i, ty (σ i) = i) ∧ ∀ z : X.Z, z.1 ∈ X.cone → ∃ U ∈ nhds z.1, ∃ σ ∈ T, InC X σ z ∧
      ∀ y ∈ U, φ (y, z.2) ∈ Set.range σ
def Ok (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) : Prop := (∀ i, (σ i).1 ∈ X.cone) ∧ ∀ i j, (σ i).2 = (σ j).2
def VerticesInHull (X : Setup K N) {d d' : ℕ} (τ : Fin d → X.Z) (ρ : Fin d' → X.Z) : Prop :=
  ∀ i, (∀ j, (ρ i).2 = (τ j).2) ∧ (ρ i).1 ∈ convexHull ℝ (Set.range fun j => (τ j).1)
def Tiny (X : Setup K N) (U : X.Z → Set X.H) {d : ℕ} (σ : Fin d → X.Z) : Prop :=
  d = 0 ∨ ∃ z : X.Z, z.1 ∈ X.cone ∧ ∀ i, (σ i).2 = z.2 ∧ (σ i).1 ∈ U z
def FineSubdivisionExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (U : X.Z → Set X.H) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
  (B : (Fin (Fintype.card X.ι - 1) → X.Z) →₀ ℤ), (∀ z : X.Z, z.1 ∈ X.cone → U z ∈ nhds z.1) →
  (∀ σ ∈ D.support, Ok X σ) → (∀ τ ∈ B.support, Ok X τ) → (∀ f, IsInvariantCochain₂ X.vertexAction₂ f → fs e D f = cs B f) →
  ∃ (D' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (B' : (Fin (Fintype.card X.ι - 1) → X.Z) →₀ ℤ)
    (Q : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (R₀ : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    (∀ σ ∈ D'.support, Ok X σ ∧ Tiny X U σ) ∧ (∀ τ' ∈ B'.support, Ok X τ' ∧ Tiny X U τ' ∧ ∃ τ ∈ B.support, VerticesInHull X τ τ') ∧
    (∀ τ ∈ Q.support, Ok X τ) ∧ (∀ ρ ∈ R₀.support, Ok X ρ ∧ ∃ τ ∈ B.support, VerticesInHull X τ ρ) ∧
    (∀ f, IsInvariantCochain₂ X.vertexAction₂ f → fs e D' f = cs B' f) ∧ ∀ f, IsInvariantCochain₂ X.vertexAction₂ f → cs D f = cs D' f + bs Q f + cs R₀ f
def Scale : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (c c'' : ℝ), X.Std → 0 < c → c < c'' →
  ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ X.cone, {y | y ∈ X.cone ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) x y} ∈ nhds x) ∧
    (∀ d (σ : Fin d → X.Z) (z : X.Z), ArtinGalois.LoewnerFineOrderedFan.Fine X ε σ → z.1 ∈ X.cone → InC X σ z → ∀ i, ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (σ i).1) ∧
    (∀ d (ρ : Fin d → X.Z) (z : X.Z) (y : X.H) (v : Fin N → K), z.1 ∈ X.cone → y ∈ X.cone → ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 y →
      v ≠ 0 → Setup.InLat z.2.out v → X.scaleFreeLength (y, z.2) v < c →
      (∀ i, (ρ i).1 ∈ X.cone ∧ (ρ i).2 = z.2 ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (ρ i).1) →
      X.Bdc c'' (Finset.univ.image ρ) ∧ ArtinGalois.FactorFourRemainder.Small4 X ρ ∧ ∀ i, X.Short c'' (ρ i)) ∧
    (∀ d (σ : Fin d → X.Z), ArtinGalois.LoewnerFineOrderedFan.Fine X ε σ → ArtinGalois.FactorFourRemainder.Small4 X σ) ∧
    ∀ d d' (τ : Fin d → X.Z) (ρ : Fin d' → X.Z), 0 < d → Ok X τ → ArtinGalois.SmallTriangulationOrientation.Small X τ → X.Bdc c (Finset.univ.image τ) → VerticesInHull X τ ρ →
      X.Bdc c (Finset.univ.image ρ) ∧ ArtinGalois.FactorFourRemainder.Small4 X ρ ∧ ∀ i, X.Short c (ρ i)
def IntZero (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ (D₀ : Set X.Z), X.IsStrictFundamentalDomain D₀ → ∀ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) →
    (∀ g z, f (X.vertexAction₂ g z) = f z) → (∀ z, X.Short c z → f z = 0) →
    ∑ σ ∈ D.support, (D σ * X.orient o σ : ℤ) *
      ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
        f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) = 0
def Bump : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι)
  (ε c'' c' : ℝ) T, X.Std → 0 < c'' → c'' < c' → InvariantTypedFan X o ε T → ∀ σ ∈ T, (∃ i, ¬ X.Short c' (σ i)) →
  ∃ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) ∧ (∀ g z, f (X.vertexAction₂ g z) = f z) ∧
    (∀ z, X.Short c'' z → f z = 0) ∧
    (∀ σ' ∈ T, (∀ g, σ' ≠ ArtinGalois.SmallTriangulationOrientation.tr X g σ) → ∀ y ∈ X.openSimplexCone σ', f (y, X.tag σ') = 0) ∧
    ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
      f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) ≠ 0
def Deg : Prop := ArtinGalois.ConeIntegralRelativeDegree.IntFun → Bump → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (ε c c'' c' : ℝ) T (D a R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
  (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ), X.Std → 0 < c → c ≤ c'' → c'' < c' → (∃ D₀, X.IsStrictFundamentalDomain D₀) → InvariantTypedFan X o ε T →
  (∀ σ ∈ D.support, Ok X σ) → IntZero X o c D → (∀ σ ∈ a.support, σ ∈ T) → (∀ τ ∈ P.support, Ok X τ) →
  (∀ ρ ∈ R.support, Ok X ρ ∧ X.Bdc c'' (Finset.univ.image ρ)) → (∀ f, IsInvariantCochain₂ X.vertexAction₂ f → cs D f = cs a f + bs P f + cs R f) →
  ∃ a' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ, (∀ σ ∈ a'.support, σ ∈ T ∧ ∀ i, X.Short c' (σ i)) ∧
    ∀ f, IsInvariantCochain₂ X.vertexAction₂ f → cs a f = cs a' f

def Rem (X : Setup K N) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.FactorFourRemainder.Small4 X σ ∧ ∀ i, X.Short (1 / (2 * N)) (σ i)
def RelZero6 : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → IsSmallChain X D → RelCyc X c D → IntZero X o c D →
  ∃ P R, IsChainInConeComponent X P ∧ Rem X R ∧ ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
    chainPairing X D f = boundaryPairing X P f + chainPairing X R f
def RelZero6J : Prop := FineFanForAllSetups → PrismSorting → LargestWeightVertexMap → FineSubdivisionExists → Scale → Bump → Deg → RelZero6
def HomChgZ6 : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (c₁ : ℝ)
  (ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → X.IsFund o c ch → (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  0 < c₁ → c₁ ≤ c → X.IsFund o c₁ ch' → (∀ σ ∈ ch'.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  ∃ P R, IsChainInConeComponent X P ∧ Rem X R ∧ ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
    chainPairing X ch f = chainPairing X ch' f + boundaryPairing X P f + chainPairing X R f
def HomotopyChangeOfSubdivRelZero : Prop := RelZero6 → HomChgZ6
def Indep6J : Prop := HomChgZ6 → ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint → ArtinGalois.OneLevelIndependence.Indep
def LabelChangeOfSubdivHomotopy : Prop := HomChgZ6 → ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint → ArtinGalois.LabelledCapChange.LabelledCapsHomologous
def SmallCoverOfSubdivRelZero : Prop := RelZero6 → ArtinGalois.TwistedCoverLabelling.TwistedCoverLabelSmallConst
def Cover6J : Prop := ArtinGalois.OneLevelIndependence.Indep → HomChgZ6 → ArtinGalois.FundamentalChainRealization.SmallFund → ArtinGalois.TwistedCoverLabelling.TwistedCoverLabelSmallConst → ArtinGalois.TwistedCoverLabel.TwistedLabellingIndependence
end ArtinGalois.SmallRelativeCycleSubdivision
