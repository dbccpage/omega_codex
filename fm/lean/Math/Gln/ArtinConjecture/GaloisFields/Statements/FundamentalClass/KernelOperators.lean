import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.CohomologyShortVectors
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped Classical
namespace ArtinGalois.HermitianSpaceCohomology
open ArtinGalois.MiddleSpace (CMConjugation Inert Unram)

def Adm {K : Type} [Field K] [NumberField K] (X : CMConjugation K) : Prop :=
  Unram X ∧ ∀ τ : K →+* ℂ, (∀ x, X.c x = x → star (τ x) = τ x) → OverReal X τ
def AllK (P : ∀ {K : Type} [Field K] [NumberField K], CMConjugation K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : CMConjugation K), Adm X → P X
def ForallPositiveSpacesWithLevel (P : ∀ {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) {n : ℕ} (_A : Matrix (Fin n) (Fin n) K),
    Subgroup (LocalGeneralLinearProduct₂ B n) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)),
    p.Prime → p ≠ 2 → 0 < n → Positive B.X A → IsLevel B n 𝒰 → P B A 𝒰

def Parity : Prop := AllK fun {K} _ _ X => ∀ x : K, x ≠ 0 → X.c x = x →
  {v : PlaceOfField K | ∃ q : Inert X, q.v = v ∧ OddAt X q x}.Finite ∧
  Even ({v : PlaceOfField K | ∃ q : Inert X, q.v = v ∧ OddAt X q x}.ncard +
    {w : InfinitePlace K | OverReal X w.embedding ∧ (w.embedding x).re < 0}.ncard)
def LineExists : Prop := AllK fun {K} _ _ X => ∀ J : Finset (PlaceOfField K), (∀ v ∈ J, ∃ q : Inert X, q.v = v) → Even J.card →
  ∃ a, IsScale X a ∧ ∀ q : Inert X, OddAt X q a ↔ q.v ∈ J
def LineNorm : Prop := AllK fun {_} _ _ X => ∀ a, IsScale X a → (∀ q : Inert X, ¬ OddAt X q a) → ∃ y, a = y * X.c y
def Represents : Prop := AllK fun {K} _ _ X => ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), 2 ≤ n → Positive X A →
  ∀ a, IsScale X a → ∃ x, h X A x x = a
def Isom {K : Type} [Field K] [NumberField K] (X : CMConjugation K) {n : ℕ} (A A' : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ g : GL (Fin n) K, ∀ x y, h X A (g.1 *ᵥ x) (g.1 *ᵥ y) = h X A' x y
def Landherr : Prop := AllK fun {K} _ _ X => ∀ (n : ℕ) (A A' : Matrix (Fin n) (Fin n) K), Positive X A → Positive X A' →
  (∀ q : Inert X, OddAt X q A.det ↔ OddAt X q A'.det) → Isom X A A'
def LandherrOfRepresents : Prop := LineNorm → Represents → Landherr
def WittVec : Prop := ∀ (K : Type) [Field K] [NumberField K] (X : CMConjugation K) (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
  (∀ i j, X.c (A j i) = A i j) → A.det ≠ 0 → ∀ x y, h X A x x = h X A y y → h X A x x ≠ 0 → ∃ g ∈ U X A, g.1 *ᵥ x = y
def WeakApprox : Prop := ∀ (K : Type) [Field K] [NumberField K] (X : CMConjugation K) (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
  (∀ i j, X.c (A j i) = A i j) → A.det ≠ 0 → ∀ (T : Finset (PlaceOfField K)), (∀ w ∈ T, ∀ w' ∈ T, IsConj X w w' → w = w') →
  ∀ g : ∀ w : T, GL (Fin n) (w.1.adicCompletion K),
    (∀ w : T, IsConj X w.1 w.1 → g w ∈ closure (Matrix.GeneralLinearGroup.map (algebraMap K (w.1.adicCompletion K)) '' (U X A : Set _))) →
    g ∈ closure ((fun γ (w : T) => Matrix.GeneralLinearGroup.map (algebraMap K (w.1.adicCompletion K)) γ) '' (U X A : Set _))
def ScaleApprox : Prop := AllK fun {K} _ _ X => ∀ (a b : K) (T : Finset (PlaceOfField K)) (r : ℤ), IsScale X a → b ≠ 0 → X.c b = b →
  (∀ w ∈ T, ¬ IsConj X w w) → ∃ y : K, y ≠ 0 ∧ ∀ w ∈ T, w.valuation K (a * (y * X.c y) - b) ≤ WithZero.exp r

def ActValid : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a, Valid A a → Valid A (actF γ u a)) ∧
  (∀ γ, ∀ x ∈ (cone : Set (RealMajorant B n)), majorantAction₂ γ x ∈ cone) ∧ (∀ γ γ' (x : RealMajorant B n), majorantAction₂ (γ * γ') x = majorantAction₂ γ (majorantAction₂ γ' x)) ∧
  (∀ x : RealMajorant B n, majorantAction₂ 1 x = x) ∧ (∀ γ γ' u u' (a : Fr B n), actF (γ * γ') (u * u') a = actF γ u (actF γ' u' a)) ∧
  ∀ γ ∈ U B.X A, ∀ x ∈ cone, ∀ v, len2 A (majorantAction₂ γ x) (γ.1 *ᵥ v) = len2 (B := B) A x v
def ValidEx : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A _ => (Odd n → ∃ a : Fr B n, Valid A a) ∧
  ∀ Λ, IsVLat B.X A Λ → (Λ : Set _) ⊆ dual B.X A Λ ∧
    (Odd n → ∀ q : Inert B.X, OddAt B.X q A.det ↔ ∀ x, LocMem q.v Λ (q.ϖ • x) ↔ LocMem q.v (dual B.X A Λ) x)
def Free : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => ∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a, Valid A a → ∀ x ∈ (cone : Set (RealMajorant B n)),
  actF γ u a = a → majorantAction₂ γ x = x → γ = 1 ∧ u = 1
def Proper : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A _ => ∀ (Λ Λ' : Lat K n) (C : Set (RealMajorant B n)), IsVLat B.X A Λ → IsVLat B.X A Λ' → IsCompact C → C ⊆ cone →
  {γ | γ ∈ U B.X A ∧ Λ.map ((Matrix.toLin' γ.1).restrictScalars (𝓞 K)) = Λ' ∧ ∃ x ∈ C, majorantAction₂ γ x ∈ C}.Finite
def ShortVectorsIsotropicLengthConvex : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A _ => ∀ Λ, IsVLat B.X A Λ → ∀ ε, 0 < ε → ε ≤ 1 →
  (∀ x ∈ (cone : Set (RealMajorant B n)), (∀ v ∈ EpsilonShortVectorSpan A ε Λ x, ∀ v' ∈ EpsilonShortVectorSpan A ε Λ x, h B.X A v v' = 0) ∧
    (∀ᶠ y in nhds x, EpsilonShortVectorSpan A ε Λ x ≤ EpsilonShortVectorSpan A ε Λ y) ∧ ((∃ τ, OverReal B.X τ) → EpsilonShortVectorSpan A ε Λ x = ⊥)) ∧
  ∀ v, ConvexOn ℝ (cone : Set (RealMajorant B n)) fun x => len2 A x v
def ThickPartCompact : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => Odd n → ∀ ε, 0 < ε → ∃ (T : Finset (Fr B n)) (C : Set (RealMajorant B n)), IsCompact C ∧ C ⊆ cone ∧
  ∀ a x, Valid A a → x ∈ cone → EpsilonShortVectorSpan A ε a.1 x = ⊥ → ∃ γ ∈ U B.X A, ∃ u ∈ 𝒰, actF γ u a ∈ T ∧ majorantAction₂ γ x ∈ C
def OrientInv : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n _ _ => ∀ o (γ : GL (Fin n) K) (t : Fin (dimY B n + 1) → RealMajorant B n), orient o (majorantAction₂ γ ∘ t) = orient o t
def FundEx : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => Odd n → ∀ o ε, 0 < ε → ε ≤ 1 → ∃ ch, IsFund A 𝒰 o ε ch
def FundUnique : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => Odd n → ∀ o ε ch ch', 0 < ε → ε ≤ 1 → IsFund A 𝒰 o ε ch → IsFund A 𝒰 o ε ch' →
  ∀ (N : Type) [AddCommGroup N] (f : DegreeComponent B n N (dimY B n)),
    (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, f (actF γ u a) (majorantAction₂ γ ∘ t) = f a t) →
    (∀ a t, Valid A a → (∀ k, t k ∈ cone) → Bd A ε a.1 (Set.range t) → f a t = 0) →
    (∀ a t, Valid A a → (∀ k, t k ∈ cone) → ArtinGalois.RelativeCocycleSlantOperator.homogeneousCoboundary (f a) t = 0) →
    ∑ σ ∈ ch.support, ch σ • f σ.1 σ.2 = ∑ σ ∈ ch'.support, ch' σ • f σ.1 σ.2
def FundMono : Prop := ForallPositiveSpacesWithLevel @fun K _ _ _ B n A 𝒰 => ∀ o ε ε' ch, 0 < ε' → ε' ≤ ε → IsFund A 𝒰 o ε' ch → IsFund A 𝒰 o ε ch

def AllOp (P : ∀ {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) {n : ℕ} (_A _A' : Matrix (Fin n) (Fin n) K)
    {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)} {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'],
    Representation R 𝒰 M → Representation R 𝒰 M' → (Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) → ℝ → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A A' : Matrix (Fin n) (Fin n) K) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n))
    (R M M' : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (ρ : Representation R 𝒰 M)
    (ρ' : Representation R 𝒰 M') (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (ε : ℝ), p.Prime → p ≠ 2 → Odd n → Positive B.X A →
    Positive B.X A' → IsLevel B n 𝒰 → 0 < ε → ε ≤ 1 → P B A A' ρ ρ' o ε
def OpEx : Prop := AllOp @fun _ _ _ _ _ _ A A' 𝒰 _ _ _ _ _ _ _ _ ρ ρ' o ε => ∀ ch β, IsFund A 𝒰 o ε ch → IsKer A A' ρ ρ' ε β →
  ∀ i, ∃! T, IsOp A A' ρ ρ' ch β i T
def OpIndep : Prop := AllOp @fun _ _ _ _ _ _ A A' 𝒰 _ _ _ _ _ _ _ _ ρ ρ' o ε => ∀ ch ch' β β', IsFund A 𝒰 o ε ch → IsFund A 𝒰 o ε ch' →
  IsKer A A' ρ ρ' ε β → IsKer A A' ρ ρ' ε β' → RelCob A A' ρ ρ' ε β β' → ∀ i T, IsOp A A' ρ ρ' ch β i T → IsOp A A' ρ ρ' ch' β' i T

end ArtinGalois.HermitianSpaceCohomology
