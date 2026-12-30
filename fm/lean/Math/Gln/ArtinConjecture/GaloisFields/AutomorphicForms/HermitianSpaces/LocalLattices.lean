import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HermitianSpaces.Defs
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain ArtinSoluble.Z.K
open scoped Classical
namespace ArtinGalois.T.Loc

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] (X : CMTypeData k p) (w : HeightOneSpectrum (𝓞 k))
  (m : Type) [Fintype m] [DecidableEq m]

abbrev LL : Type := Submodule (w.adicCompletionIntegers k) (m → w.adicCompletion k)

def IsLocLat (𝔞 : LL w m) : Prop :=
  𝔞.FG ∧ Submodule.span (w.adicCompletion k) (𝔞 : Set (m → w.adicCompletion k)) = ⊤

def std : LL w m := Submodule.span _ {y | ∀ i, y i ∈ w.adicCompletionIntegers k}

def loc (x : m → k) : m → w.adicCompletion k := fun i => algebraMap k (w.adicCompletion k) (x i)

def glob (𝔞 : LL w m) : Submodule (𝓞 k) (m → k) := Submodule.span (𝓞 k)
  {x | (∀ u : HeightOneSpectrum (𝓞 k), u ≠ w → ∀ i, algebraMap k (u.adicCompletion k) (x i) ∈ u.adicCompletionIntegers k) ∧
    loc w m x ∈ 𝔞}

def AboveP : Prop := ((p : ℕ) : 𝓞 k) ∈ w.asIdeal

def latticeVolumeNorm (𝔞 : LL w m) : ℝ :=
  (((std w m).toAddSubgroup.relIndex 𝔞.toAddSubgroup : ℝ) / (𝔞.toAddSubgroup.relIndex (std w m).toAddSubgroup : ℝ)) ^
    (((X.Φ.filter fun σ => Induces X.ι σ w).card : ℝ) / ((Finset.univ.filter fun σ : k →+* ℂ => Induces X.ι σ w).card : ℝ))

def IsRegFn (𝔞 𝔞' : LL w m) (f : (m → w.adicCompletion k) → ℂ) : Prop :=
  (∀ y, y ∉ 𝔞' → f y = 0) ∧ (∀ y, ∀ a ∈ 𝔞, f (y + a) = f y) ∧
  if AboveP (p := p) w then
    ∃ c : Chart X.ι (ArtinGalois.T.cLat m X (glob w m 𝔞)), (∀ x ∈ glob w m 𝔞', emb (n := m) X.Φ x ∈ c.tube) ∧
      ∃ G, c.IsFn G ∧ ∀ x ∈ glob w m 𝔞', f (loc w m x) = G (emb (n := m) X.Φ x)
  else ∀ y, ‖X.ι (f y)‖ ≤ 1

def Stage (𝔞 𝔞' : LL w m) : Set ((m → w.adicCompletion k) → ℂ) :=
  {φ | ∃ c : ℂ, ‖X.ι c‖ = latticeVolumeNorm X w m 𝔞' ∧ IsRegFn X w m 𝔞 𝔞' fun y => φ y / c}

def SpanOfStages : Submodule (complexPadicIntegers X.ι) ((m → w.adicCompletion k) → ℂ) := Submodule.span _
  {φ | ∃ 𝔞 𝔞' : LL w m, IsLocLat w m 𝔞 ∧ IsLocLat w m 𝔞' ∧ 𝔞 ≤ 𝔞' ∧ φ ∈ Stage X w m 𝔞 𝔞'}

def tr (𝔞 𝔞' : LL w m) (f g : (m → w.adicCompletion k) → ℂ) : ℂ :=
  ∑ᶠ q : ↥𝔞' ⧸ 𝔞.comap 𝔞'.subtype, f (Quotient.out q : ↥𝔞') * g (Quotient.out q : ↥𝔞')

def move (γ : GL m (w.adicCompletion k)) (𝔞 : LL w m) : LL w m :=
  𝔞.map ((Matrix.toLin' γ.1).restrictScalars (w.adicCompletionIntegers k))

end ArtinGalois.T.Loc

namespace ArtinGalois.T.Loc
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] (X : CMTypeData k p) (w : HeightOneSpectrum (𝓞 k))
  (m : Type) [Fintype m] [DecidableEq m]

def TorsionPointsGoodReduction : Prop := ∀ Λ : Submodule (𝓞 k) (m → k), ArtinGalois.T.IsLattice m Λ → ∀ S : Finset (m × X.Φ → ℂ),
  (↑S : Set (m × X.Φ → ℂ)) ⊆ tors (ArtinGalois.T.cLat m X Λ) → ∃ c : Chart X.ι (ArtinGalois.T.cLat m X Λ), (↑S : Set _) ⊆ c.tube

def ChartTubePeriodic : Prop := ∀ (Λ : Submodule (𝓞 k) (m → k)) (c : Chart X.ι (ArtinGalois.T.cLat m X Λ)) (z a : m × X.Φ → ℂ),
  a ∈ ArtinGalois.T.cLat m X Λ → (z ∈ c.tube ↔ z + a ∈ c.tube)

def LocalChartExists : Prop := ∀ 𝔞 𝔞' : LL w m, AboveP (p := p) w → IsLocLat w m 𝔞 → IsLocLat w m 𝔞' → 𝔞 ≤ 𝔞' →
  ∃ c : Chart X.ι (ArtinGalois.T.cLat m X (glob w m 𝔞)), ∀ x ∈ glob w m 𝔞', emb (n := m) X.Φ x ∈ c.tube

def RingIndependentOfChart : Prop := ∀ 𝔞 𝔞' : LL w m, AboveP (p := p) w → IsLocLat w m 𝔞 → IsLocLat w m 𝔞' → 𝔞 ≤ 𝔞' →
  ∀ c c' : Chart X.ι (ArtinGalois.T.cLat m X (glob w m 𝔞)), (∀ x ∈ glob w m 𝔞', emb (n := m) X.Φ x ∈ c.tube) →
  (∀ x ∈ glob w m 𝔞', emb (n := m) X.Φ x ∈ c'.tube) → ∀ G, c.IsFn G →
  ∃ G', c'.IsFn G' ∧ ∀ x ∈ glob w m 𝔞', G' (emb (n := m) X.Φ x) = G (emb (n := m) X.Φ x)

def RegularFunctionsModule : Prop := ∀ 𝔞 𝔞' : LL w m, IsLocLat w m 𝔞 → IsLocLat w m 𝔞' → 𝔞 ≤ 𝔞' →
  IsRegFn X w m 𝔞 𝔞' (Set.indicator (𝔞' : Set (m → w.adicCompletion k)) 1) ∧
  ∀ (a : complexPadicIntegers X.ι) f g, IsRegFn X w m 𝔞 𝔞' f → IsRegFn X w m 𝔞 𝔞' g → IsRegFn X w m 𝔞 𝔞' (f + (a : ℂ) • g)

def RegularFunctionsMulClosed : Prop := ∀ 𝔞 𝔞' : LL w m, IsLocLat w m 𝔞 → IsLocLat w m 𝔞' → 𝔞 ≤ 𝔞' →
  ∀ f g, IsRegFn X w m 𝔞 𝔞' f → IsRegFn X w m 𝔞 𝔞' g → IsRegFn X w m 𝔞 𝔞' (f * g)

def EtaleRegularIffIntegral : Prop := ∀ 𝔞 𝔞' : LL w m, AboveP (p := p) w → w ∉ X.conn → IsLocLat w m 𝔞 → IsLocLat w m 𝔞' → 𝔞 ≤ 𝔞' →
  ∀ f : (m → w.adicCompletion k) → ℂ, (∀ y, y ∉ 𝔞' → f y = 0) → (∀ y, ∀ a ∈ 𝔞, f (y + a) = f y) →
    (IsRegFn X w m 𝔞 𝔞' f ↔ ∀ y, ‖X.ι (f y)‖ ≤ 1)

def TraceFormIntegral : Prop := ∀ 𝔞 𝔞' : LL w m, IsLocLat w m 𝔞 → IsLocLat w m 𝔞' → 𝔞 ≤ 𝔞' → ∀ f g,
  IsRegFn X w m 𝔞 𝔞' f → IsRegFn X w m 𝔞 𝔞' g →
  ‖X.ι (tr w m 𝔞 𝔞' f g)‖ ≤ latticeVolumeNorm X w m 𝔞 / latticeVolumeNorm X w m 𝔞'

def TraceFormPerfect : Prop := ∀ 𝔞 𝔞' : LL w m, IsLocLat w m 𝔞 → IsLocLat w m 𝔞' → 𝔞 ≤ 𝔞' → ∀ d : ℂ,
  ‖X.ι d‖ = latticeVolumeNorm X w m 𝔞 / latticeVolumeNorm X w m 𝔞' → ∀ ℓ : ((m → w.adicCompletion k) → ℂ) →ₗ[complexPadicIntegers X.ι] ℂ,
  (∀ f, IsRegFn X w m 𝔞 𝔞' f → ‖X.ι (ℓ f)‖ ≤ 1) →
  ∃ g, IsRegFn X w m 𝔞 𝔞' g ∧ ∀ f, IsRegFn X w m 𝔞 𝔞' f → ℓ f = tr w m 𝔞 𝔞' f g / d

def StageShrinkLattice : Prop := ∀ 𝔟 𝔞 𝔞' : LL w m, IsLocLat w m 𝔟 → IsLocLat w m 𝔞 → IsLocLat w m 𝔞' → 𝔟 ≤ 𝔞 → 𝔞 ≤ 𝔞' →
  Stage X w m 𝔞 𝔞' = Stage X w m 𝔟 𝔞' ∩ {φ | ∀ y, ∀ a ∈ 𝔞, φ (y + a) = φ y}

def StageEnlargeLattice : Prop := ∀ 𝔞 𝔞' 𝔟' : LL w m, IsLocLat w m 𝔞 → IsLocLat w m 𝔞' → IsLocLat w m 𝔟' → 𝔞 ≤ 𝔞' → 𝔞' ≤ 𝔟' →
  Stage X w m 𝔞 𝔞' = Stage X w m 𝔞 𝔟' ∩ {φ | ∀ y, y ∉ 𝔞' → φ y = 0}

def UnionOfStages : Prop := ∀ φ ∈ SpanOfStages X w m, ∃ 𝔞 𝔞' : LL w m, IsLocLat w m 𝔞 ∧ IsLocLat w m 𝔞' ∧ 𝔞 ≤ 𝔞' ∧
  φ ∈ Stage X w m 𝔞 𝔞'

def StageSpaceTensorProduct (m₁ m₂ : Type) [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] : Prop :=
  SpanOfStages X w (m₁ ⊕ m₂) = Submodule.span _ {φ | ∃ φ₁ ∈ SpanOfStages X w m₁, ∃ φ₂ ∈ SpanOfStages X w m₂,
    φ = fun y => φ₁ (y ∘ Sum.inl) * φ₂ (y ∘ Sum.inr)}

def StageSpaceGLStable : Prop := ∀ (γ : GL m (w.adicCompletion k)) (c : ℂ), ‖X.ι c‖ = latticeVolumeNorm X w m (move w m γ (std w m)) →
  ∀ φ ∈ SpanOfStages X w m, (fun y => c * φ ((γ⁻¹).1 *ᵥ y)) ∈ SpanOfStages X w m

def StandardIndicatorMem : Prop := Set.indicator (std w m : Set (m → w.adicCompletion k)) 1 ∈ SpanOfStages X w m

end ArtinGalois.T.Loc
