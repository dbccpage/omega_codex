import Mathlib
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity
open NumberField IsDedekindDomain
noncomputable section

def Hat (k : Type) [Field k] : Type :=
  {x : ℕ+ → kˣ // ∀ M N : ℕ+, M ∣ N → ∃ z : kˣ, x N = x M * z ^ (M : ℕ)}

variable {k : Type} [Field k] [NumberField k]
def IsImageOfUnit (x : Hat k) (y : kˣ) : Prop := ∀ M : ℕ+, ∃ z : kˣ, x.1 M = y * z ^ (M : ℕ)
def ord (v : HeightOneSpectrum (𝓞 k)) (y : kˣ) : ℤ := - WithZero.log (v.valuation k (y : k))
def Val (x : Hat k) : Prop := ∃ n : HeightOneSpectrum (𝓞 k) →₀ ℤ,
  ∀ (v : HeightOneSpectrum (𝓞 k)) (M : ℕ+), ord v (x.1 M) ≡ n v [ZMOD ((M : ℕ) : ℤ)]
def Res (x : Hat k) (v : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k) : Prop :=
  (∀ M : ℕ+, ((M : ℕ) : ℤ) ∣ ord v (x.1 M)) ∧ a ∉ v.asIdeal ∧
    ∀ M : ℕ+, (M : ℕ) + 1 = Ideal.absNorm v.asIdeal →
      ∃ z : kˣ, v.valuation k (((x.1 M * z ^ (M : ℕ) : kˣ) : k) - (a : k)) < 1
def IsDegreeOrHalfDegree (k : Type) [Field k] [NumberField k] (e : ℕ) : Prop := e = Module.finrank ℚ k ∨
  ∃ k1 : IntermediateField ℚ k, IsCMField k1 ∧ 2 * e = Module.finrank ℚ k
def Thin (S : Set ℕ) : Prop :=
  Filter.Tendsto (fun s : ℝ => (∑' r : S, ((r : ℕ) : ℝ) ^ (-s)) / Real.log (1 / (s - 1)))
    (nhdsWithin 1 (Set.Ioi 1)) (nhds 0)

def KummerClassOffThinSet : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : Hat k) (t : ℕ) (y : Fin t → kˣ)
  (S : Set ℕ), Thin S →
  (∀ v : HeightOneSpectrum (𝓞 k), (Ideal.absNorm v.asIdeal).Prime → Ideal.absNorm v.asIdeal ∉ S →
    ∃ ν, ∃ a : 𝓞 k, Res x v a ∧ v.valuation k ((y ν : k) - (a : k)) < 1) →
  ∃ (ν : Fin t) (ζ : kˣ), IsOfFinOrder ζ ∧ IsImageOfUnit x (ζ * y ν)

def CompletedUnitDirichletDensityOne : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : Hat k) (t : ℕ) (y : Fin t → kˣ)
  (P : Set (HeightOneSpectrum (𝓞 k))), NumberField.Set.HasDirichletDensity P 1 →
  (∀ v ∈ P, ∃ ν, ∃ a : 𝓞 k, Res x v a ∧ v.valuation k ((y ν : k) - (a : k)) < 1) →
  ∃ (ν : Fin t) (ζ : kˣ), IsOfFinOrder ζ ∧ IsImageOfUnit x (ζ * y ν)

def FrobeniusStatement : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'] [IsGalois L L'], IsCyclic (L' ≃ₐ[L] L') → ∀ S : Set ℕ, Thin S →
  ∃ (r : ℕ) (Q : Ideal (𝓞 L')), r.Prime ∧ r ∉ S ∧ Q.IsPrime ∧ Ideal.absNorm (Q.under (𝓞 L)) = r ∧
    Ideal.absNorm Q = r ^ Module.finrank L L'
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity
