import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Defs
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity
open NumberField IsDedekindDomain NumberField.Set
noncomputable section

def Hat.map {k K : Type} [Field k] [Field K] (f : kˣ →* Kˣ) (x : Hat k) : Hat K :=
  ⟨fun M => f (x.1 M), fun M N h => by
    obtain ⟨z, hz⟩ := x.2 M N h
    exact ⟨f z, by simp only [hz, map_mul, map_pow]⟩⟩
def D1 (K : Type) [Field K] [NumberField K] : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | (Ideal.absNorm v.asIdeal).Prime}

def Z_Cut : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ s : ℝ, 1 < s → Summable fun v : HeightOneSpectrum (𝓞 K) =>
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ∧
  Filter.Tendsto (fun s : ℝ => primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s /
    Real.log (1 / (s - 1))) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1)
def DegreeOnePrimesOffThinEstimate : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set ℕ), Thin S →
  Filter.Tendsto (fun s : ℝ => primeIdealZetaSum {v ∈ D1 K | Ideal.absNorm v.asIdeal ∉ S} s /
    Real.log (1 / (s - 1))) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1)
def ThinSetClosureProperties : Prop := (∀ S : Set ℕ, S.Finite → Thin S) ∧
  (∀ S T : Set ℕ, Thin S → Thin T → Thin (S ∪ T)) ∧ ∀ S T : Set ℕ, S ⊆ T → Thin T → Thin S
def TH_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (P : Set (HeightOneSpectrum (𝓞 k))),
  HasDirichletDensity P 1 → Thin {r | ∃ v, v ∉ P ∧ Ideal.absNorm v.asIdeal = r} ∧ P.Infinite
def BauerDegreeBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (t : ℕ) (E : Fin t → Type)
  [∀ ν, Field (E ν)] [∀ ν, NumberField (E ν)] [∀ ν, Algebra F (E ν)] (S : Set ℕ), Thin S →
  (∀ R ∈ D1 F, Ideal.absNorm R.asIdeal ∉ S → ∃ ν, Module.finrank F (E ν) ≤
    {Q : HeightOneSpectrum (𝓞 (E ν)) | Q.asIdeal.under (𝓞 F) = R.asIdeal ∧
      Ideal.absNorm Q.asIdeal = Ideal.absNorm R.asIdeal}.ncard) →
  ∃ ν, Module.finrank F (E ν) ≤ t
def PowersModDegreeOnePrimes : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (ζ : F) (t : ℕ)
  (u : Fin t → 𝓞 F) (S : Set ℕ), 0 < M → IsPrimitiveRoot ζ M → (∀ ν, u ν ≠ 0) → Thin S →
  (∀ R ∈ D1 F, Ideal.absNorm R.asIdeal ∉ S → ∃ ν, ∃ b : 𝓞 F, u ν - b ^ M ∈ R.asIdeal) →
  ∃ ν, ∃ β : F, β ^ M = (u ν : F) ^ t.factorial
def SahCyclotomicPowerDescent : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ W : ℕ, 0 < W ∧
  ∀ (M : ℕ) (F : Type) [Field F] [Algebra k F] [IsCyclotomicExtension {M} k F] (u : kˣ) (β : F),
    0 < M → β ^ M = algebraMap k F u → ∃ z : kˣ, u ^ W = z ^ M
def RootStatement₂ : Prop := ∀ (k : Type) [Field k] (x : Hat k) (C : ℕ) (w : kˣ), 0 < C →
  (∀ M : ℕ+, ∃ z : kˣ, x.1 M ^ C = w * z ^ (M : ℕ)) → ∃ y : kˣ, y ^ C = w ∧ IsImageOfUnit x y
def DescentStep₂ : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
  (σ : k →+* K) (x : Hat k) (y' : Kˣ), IsImageOfUnit (x.map (Units.map σ.toMonoidHom)) y' →
  ∃ y : kˣ, IsImageOfUnit x y
def B1_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : Hat k), Val x →
  ∃ x0 : kˣ, ∀ M : ℕ+, ∃ (ε : (𝓞 k)ˣ) (z : kˣ),
    x.1 M = x0 * Units.map (algebraMap (𝓞 k) k).toMonoidHom ε * z ^ (M : ℕ)
def UnitEmbeddingProductTorsion : Prop := ∀ (k : Type) [Field k] [NumberField k] (e : ℕ), IsDegreeOrHalfDegree k e → 0 < e ∧
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (Φ : Fin e → (k →+* K)) (W : ℕ), 0 < W ∧
    ∀ ε : (𝓞 k)ˣ, (∏ s, Φ s ((ε : 𝓞 k) : k)) ^ W = 1
def DegreeOnePrimeBelowResidue : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
  (σ : k →+* K) (R : HeightOneSpectrum (𝓞 K)), R ∈ D1 K → ∃ v : HeightOneSpectrum (𝓞 k),
    v.asIdeal = R.asIdeal.comap (RingOfIntegers.mapRingHom σ) ∧
    Ideal.absNorm v.asIdeal = Ideal.absNorm R.asIdeal ∧
    (∀ a : k, v.valuation k a < 1 ↔ R.valuation K (σ a) < 1) ∧
    ∀ (x : Hat k) (a : 𝓞 k), Res x v a →
      Res (x.map (Units.map σ.toMonoidHom)) R (RingOfIntegers.mapRingHom σ a)
def ClassProductResidue : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (x : Fin e → Hat K)
  (a : Fin e → 𝓞 K) (c : Kˣ) (R : HeightOneSpectrum (𝓞 K)), (∀ s, Res (x s) R (a s)) →
  (∀ M : ℕ+, ∃ z : Kˣ, ∏ s, (x s).1 M = c * z ^ (M : ℕ)) →
  R.valuation K ((c : K) - ∏ s, (a s : K)) < 1
def FiniteFibreResidues : Prop := ∀ (K0 : Type) [Field K0] [NumberField K0] (e m : ℕ)
  (c : Fin (m + 2) → Fin (m + 2) → K0ˣ) (s0 : Fin e) (i0 j0 : Fin (m + 2)), i0 < j0 →
  {x : Fin e → Fin (m + 2) → AlgebraicClosure K0 |
    (∀ s, x s 0 = 0 ∧ x s 1 = 1 ∧ Function.Injective (x s)) ∧
    ∀ i j, i < j → ∏ s, (x s j - x s i) = algebraMap K0 (AlgebraicClosure K0) (c i j)}.Finite →
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K0 →+* K) (t : ℕ) (y : Fin t → Kˣ)
    (S : Set ℕ), S.Finite ∧ ∀ R : HeightOneSpectrum (𝓞 K), Ideal.absNorm R.asIdeal ∉ S →
    ∀ p : Fin e → Fin (m + 2) → 𝓞 K, (∀ s, p s 0 = 0 ∧ p s 1 = 1) →
      (∀ i j, i < j → R.valuation K (φ (c i j) - ∏ s, ((p s j - p s i : 𝓞 K) : K)) < 1) →
      ∃ ν, R.valuation K ((y ν : K) - ((p s0 j0 - p s0 i0 : 𝓞 K) : K)) < 1
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity
