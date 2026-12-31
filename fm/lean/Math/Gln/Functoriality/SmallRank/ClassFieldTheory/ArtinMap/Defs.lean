import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain MeasureTheory NumberField
noncomputable section
namespace WeilDeligneTheory

structure Pt where
  k : Fld
  fd : FiniteDimensional ℚ k
  v : HeightOneSpectrum (𝓞 k)
  P : Ideal Zb
  max : P.IsMaximal
  ov : P.under (𝓞 k) = v.asIdeal
namespace Pt
instance (x : Pt) : NumberField x.k := { to_finiteDimensional := x.fd }
abbrev K (x : Pt) : Type := x.v.adicCompletion x.k
abbrev D (x : Pt) : Subgroup G := AutomorphyLiftingStatement.loc x.k x.P
abbrev W (x : Pt) : Subgroup G := WW x.k x.P
abbrev q (x : Pt) : ℕ := GaloisComparison.qq x.k x.P
instance (x : Pt) : MeasurableSpace x.K := borel _
def IsLocalExtension (x y : Pt) : Prop := x.k ≤ y.k ∧ x.P = y.P
def IsExt (x y : Pt) (f : x.K →+* y.K) : Prop := Continuous f ∧ ∀ (a : x.k) (b : y.k),
  (a : Qb) = b → f (algebraMap x.k x.K a) = algebraMap y.k y.K b
def nm (x y : Pt) (b : y.K) : x.K :=
  if h : ∃ f, IsExt x y f then (letI := h.choose.toAlgebra; Algebra.norm x.K b) else 0
def tr (x y : Pt) (b : y.K) : x.K :=
  if h : ∃ f, IsExt x y f then (letI := h.choose.toAlgebra; Algebra.trace x.K y.K b) else 0
def LocalNormGroup (x y : Pt) : Set x.Kˣ := {a | ∃ b : y.Kˣ, (a : x.K) = nm x y b}
def Ab (x y : Pt) : Prop := IsLocalExtension x y ∧ ∀ a ∈ x.D, ∀ b ∈ x.D, a * b * a⁻¹ * b⁻¹ ∈ y.D
def Unif (x : Pt) (π : x.K) : Prop := Valued.v π = WithZero.exp (-1 : ℤ)
end Pt

abbrev Ab (H : Subgroup G) : Type := TopologicalAbelianization H
def toAb {H : Subgroup G} (g : H) : Ab H := QuotientGroup.mk g

def IsPhiL (x : Pt) (φ : x.Kˣ →* Ab x.D) : Prop :=
  (∀ (π : x.Kˣ) (g : x.D), x.Unif π → φ π = toAb g → IsFrob x.k x.P g) ∧
  ∀ y : Pt, x.Ab y → (∀ (a : x.Kˣ) (g : x.D), φ a = toAb g → ((g : G) ∈ y.D ↔ a ∈ x.LocalNormGroup y)) ∧
    ∀ g : x.D, ∃ (a : x.Kˣ) (g' : x.D), φ a = toAb g' ∧ (g' : G)⁻¹ * g ∈ y.D
def localArtinMap₂ (x : Pt) : x.Kˣ →* Ab x.D := Classical.epsilon (IsPhiL x)
def weilReciprocityMap (x : Pt) : x.W →* x.Kˣ := Classical.epsilon fun r =>
  ∀ (w : x.W) (g : x.D), (g : G) = w → localArtinMap₂ x (r w) = (toAb g)⁻¹
def chQ (x : Pt) (χ : x.Kˣ →* ℂˣ) : G → ℂ := subgroupExtendByZero₃ fun w : x.W => (χ (weilReciprocityMap x w) : ℂ)

def nPsi (x : Pt) (ψ : AddChar x.K Circle) : ℤ :=
  sSup {n : ℤ | ∀ y : x.K, Valued.v y ≤ WithZero.exp n → ψ y = 1}
def cond (x : Pt) (χ : x.Kˣ →* ℂˣ) : ℕ := sInf {m : ℕ | ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 →
  Valued.v ((u : x.K) - 1) ≤ WithZero.exp (-(m : ℤ)) → χ u = 1}
def Pt.O (x : Pt) : Set x.K := {y | Valued.v y ≤ 1}
def tate (x : Pt) (χ : x.Kˣ →* ℂˣ) (ψ : AddChar x.K Circle) (dx : Measure x.K) : ℂ :=
  if cond x χ = 0 then
    ((χ (Classical.epsilon fun π : x.Kˣ => x.Unif π) : ℂ) * x.q) ^ nPsi x ψ * (dx.real x.O : ℝ)
  else ∫ y in {y : x.K | Valued.v y = WithZero.exp ((cond x χ : ℤ) + nPsi x ψ)},
    (if h : y = 0 then 0 else ((χ (Units.mk0 y h))⁻¹ : ℂˣ) * (ψ y : ℂ)) ∂dx
def GoodPsi (x : Pt) (ψ : AddChar x.K Circle) : Prop := Continuous ψ ∧ ψ ≠ 1
abbrev EpsFun : Type := ∀ x : Pt, AddChar x.K Circle → Measure x.K → (G → ℂ) → ℂ
structure IsEps (e : EpsFun) : Prop where
  ne : ∀ x ψ dx n θ, GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ → e x ψ dx θ ≠ 0
  iso : ∀ (x : Pt) P' hP' ho' ψ dx n θ, ∀ s ∈ Gal x.k, P' = s • x.P → GoodPsi x ψ →
    dx.IsAddHaarMeasure → IsCh x.k x.P n θ →
    e ⟨x.k, x.fd, x.v, P', hP', ho'⟩ ψ dx (restrictConjCharacter (WW x.k P') s θ) = e x ψ dx θ
  add : ∀ x ψ dx n n' θ θ', GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ →
    IsCh x.k x.P n' θ' → e x ψ dx (θ + θ') = e x ψ dx θ * e x ψ dx θ'
  meas : ∀ x ψ dx n θ (a : NNReal), GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ → a ≠ 0 →
    e x ψ (a • dx) θ = (a : ℝ) ^ n * e x ψ dx θ
  ind : ∀ (x y : Pt) ψ ψ' dx dy n θ θ', x.IsLocalExtension y → GoodPsi x ψ → (∀ b, ψ' b = ψ (x.tr y b)) →
    dx.IsAddHaarMeasure → dy.IsAddHaarMeasure → IsCh y.k y.P n θ → IsCh y.k y.P n θ' →
    e x ψ dx (induceCharacter x.W y.W θ) * e y ψ' dy θ' = e x ψ dx (induceCharacter x.W y.W θ') * e y ψ' dy θ
  one : ∀ x ψ dx (χ : x.Kˣ →* ℂˣ), GoodPsi x ψ → dx.IsAddHaarMeasure → Continuous χ →
    e x ψ dx (chQ x χ) = tate x χ ψ dx
def deligneEpsilon : EpsFun := Classical.epsilon IsEps
def IsStd (x : Pt) (ψ : AddChar x.K Circle) : Prop := (∀ y ∈ x.O, ψ y = 1) ∧ ∀ a : x.k,
  (∀ w : HeightOneSpectrum (𝓞 x.k), w ≠ x.v → w.valuation x.k a ≤ 1) →
    ψ (algebraMap x.k x.K a) = Circle.exp (-(2 * Real.pi * (Algebra.trace ℚ x.k a : ℚ)))
def psi (x : Pt) : AddChar x.K Circle := Classical.epsilon (IsStd x)
def sd (x : Pt) (ψ : AddChar x.K Circle) : Measure x.K := Classical.epsilon fun dx =>
  dx.IsAddHaarMeasure ∧ dx.real x.O = (x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2)
def standardEpsilon (x : Pt) (θ : G → ℂ) : ℂ := deligneEpsilon x (psi x) (sd x (psi x)) θ
def WeilDeligneRep₂.eps (x : Pt) {n : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ n) (ψ : AddChar x.K Circle) (s : ℂ) : ℂ :=
  deligneEpsilon x ψ (sd x ψ) (ch V.ρ * nrm x.k x.P s) *
    (detOn (-(x.q : ℂ) ^ (-s) • V.Fr) V.inv / detOn (-(x.q : ℂ) ^ (-s) • V.Fr) V.invN)

abbrev IdeleGroup₄ (k : Type) [Field k] [NumberField k] : Type :=
  (({w : InfinitePlace k // w.IsReal} → ℝˣ) × ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) ×
    (FiniteAdeleRing (𝓞 k) k)ˣ
section
variable {k : Type} [Field k] [NumberField k]
def IsLocalIdeleAtFinitePlace (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) (a : IdeleGroup₄ k) : Prop :=
  a.1 = 1 ∧ a.2.val v = b ∧ ∀ w, w ≠ v → a.2.val w = 1
def principalIdele₄ (k : Type) [Field k] [NumberField k] : kˣ →* IdeleGroup₄ k :=
  ((MonoidHom.pi fun w : {w : InfinitePlace k // w.IsReal} =>
      Units.map (InfinitePlace.embedding_of_isReal w.2).toMonoidHom).prod
    (MonoidHom.pi fun w : {w : InfinitePlace k // w.IsComplex} =>
      Units.map w.1.embedding.toMonoidHom)).prod (FiniteAdeleRing.unitEmbedding (𝓞 k) k)
end
def IsConjAt (k : Fld) (v : InfinitePlace k) (c : G) : Prop := ∃ φ : Qb →+* ℂ,
  InfinitePlace.mk (φ.comp (algebraMap k Qb)) = v ∧ ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)
def NmI (k L : Fld) [NumberField k] : Set (IdeleGroup₄ k) := {a |
  (∀ v P hP ho (y : Pt), Pt.IsLocalExtension ⟨k, inferInstance, v, P, hP, ho⟩ y → y.k = L →
    ∃ b : y.Kˣ, a.2.val v = Pt.nm ⟨k, inferInstance, v, P, hP, ho⟩ y b) ∧
  ∀ v c, IsConjAt k v.1 c → c ∉ Gal L → 0 < (a.1.1 v : ℝ)}
def AbG (k L : Fld) : Prop := k ≤ L ∧ FiniteDimensional ℚ L ∧
  ∀ a ∈ Gal k, ∀ b ∈ Gal k, a * b * a⁻¹ * b⁻¹ ∈ Gal L
def IsPhiG (k : Fld) [NumberField k] (φ : IdeleGroup₄ k →* Ab (Gal k)) : Prop := Continuous φ ∧
  (∀ v P hP ho (b : (v.adicCompletion k)ˣ) a (g : AutomorphyLiftingStatement.loc k P), IsLocalIdeleAtFinitePlace v b a →
    localArtinMap₂ ⟨k, inferInstance, v, P, hP, ho⟩ b = toAb g → φ a = toAb ⟨g, g.2.2⟩) ∧
  (∀ v (b : ℝˣ), (0 < (b : ℝ) → φ ((Pi.mulSingle v b, 1), 1) = 1) ∧ ((b : ℝ) < 0 →
    ∀ c : Gal k, IsConjAt k v.1 c → φ ((Pi.mulSingle v b, 1), 1) = toAb c)) ∧
  ∀ z, φ ((1, z), 1) = 1
def globalArtinMap₂ (k : Fld) [NumberField k] : IdeleGroup₄ k →* Ab (Gal k) := Classical.epsilon (IsPhiG k)
def hecke (k : Fld) [NumberField k] {A : Type} [CommGroup A] (χ : Gal k →* A) : IdeleGroup₄ k →* A :=
  Classical.epsilon fun μ => ∀ (a : IdeleGroup₄ k) (g : Gal k), globalArtinMap₂ k a = toAb g → μ a = (χ g)⁻¹
end WeilDeligneTheory
