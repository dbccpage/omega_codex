import Gln.GaussianModel.AllRanks.Statement

noncomputable section

namespace ModelCorollaries.Statement

open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory ComplexConjugate
open scoped AdeleRing

variable (E : Type) [Field E] [NumberField E]

structure CuspFormAnyRank where
  n : ℕ
  pos : 0 < n
  form : FormsOfAllRanks.Statement.Eigenform n E

def primesNormLe (x : ℝ) : Set (HeightOneSpectrum (𝓞 E)) := {v | v.asIdeal.absNorm ≤ x}

variable {E}

namespace CuspFormAnyRank

variable (π : CuspFormAnyRank E) (v : HeightOneSpectrum (𝓞 E))

def params : Multiset ℂ := Finset.univ.val.map (π.form.α v)

def IsSatake (c : GL (Fin π.n) ℂ) : Prop := IsConj (diagonal (π.form.α v)) c.1

def IsNormalised : Prop := ∀ (z : 𝔸[E]ˣ) (t : ℝ), 0 < t → InfiniteAdeleRing.ringEquiv_mixedSpace E z.1.1 = algebraMap ℝ _ t → z.1.2 = 1 →
  ∀ g, π.form.φ (GeneralLinearGroup.scalar (Fin π.n) z * g) = π.form.φ g

end CuspFormAnyRank

def HasMean (a : HeightOneSpectrum (𝓞 E) → ℂ) (m : ℂ) : Prop :=
  Tendsto (fun x : ℝ => (∑ᶠ v ∈ primesNormLe E x, a v) / (primesNormLe E x).ncard) atTop (𝓝 m)

def HasSharpMean (a : HeightOneSpectrum (𝓞 E) → ℂ) (m : ℂ) : Prop :=
  (fun x : ℝ => (∑ᶠ v ∈ primesNormLe E x, a v * Real.log v.asIdeal.absNorm) - m * x) =O[atTop] fun x => √x * Real.log x ^ 2

def tensorPower {n : ℕ} (j : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin j → Fin n) (Fin j → Fin n) ℂ := of fun a b => ∏ i, A (a i) (b i)

structure IsSatoTate (π : CuspFormAnyRank E) (G : Subgroup (unitaryGroup (Fin π.n) ℂ)) : Prop where
  compact : CompactSpace G
  law [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (Φ : Multiset ℂ → ℂ) :
    Continuous (fun α : Fin π.n → ℂ => Φ (Finset.univ.val.map α)) → HasMean (fun v => Φ (π.params v)) (∫ g, Φ g.1.1.charpoly.roots ∂μ)
  moments (j l : ℕ) : HasSharpMean (fun v => (π.params v).sum ^ j * conj (π.params v).sum ^ l)
    (Set.finrank ℂ {T : Matrix (Fin l → Fin π.n) (Fin j → Fin π.n) ℂ | ∀ g ∈ G, T * tensorPower j g.1 = tensorPower l g.1 * T})

structure ObeysRiemann {N : ℕ} (S : Finset (HeightOneSpectrum (𝓞 E))) (U : HeightOneSpectrum (𝓞 E) → GL (Fin N) ℂ) (L : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re → HasProd (fun v : {v // v ∉ S} => (1 - (v.1.asIdeal.absNorm : ℂ) ^ (-s) • (U v).1).det⁻¹) (L s)
  meromorphic : Meromorphic L
  analytic (s : ℂ) : 0 < s.re → s.re ≠ 1 → AnalyticAt ℂ L s
  zeros (s : ℂ) : 0 < s.re → 0 < meromorphicOrderAt L s → s.re = 1 / 2

variable (E)

def SatoTateLawCuspForms : Prop := ∀ π : CuspFormAnyRank E, π.IsNormalised → ∃ G, IsSatoTate π G

def WeakFunctoriality : Prop := ∀ (k N : ℕ) (π : Fin k → CuspFormAnyRank E) (r : (∀ i, GL (Fin (π i).n) ℂ) →ₜ* GL (Fin N) ℂ),
  ∃ l : Multiset (CuspFormAnyRank E), (l.map CuspFormAnyRank.n).sum = N ∧
    ∀ᶠ v in cofinite, ∀ c : ∀ i, GL (Fin (π i).n) ℂ, (∀ i, (π i).IsSatake v (c i)) → (r c).1.charpoly.roots = l.bind (·.params v)

def LanglandsRiemannHypothesis : Prop := ∀ (k N : ℕ) (π : Fin k → CuspFormAnyRank E) (r : (∀ i, GL (Fin (π i).n) ℂ) →ₜ* GL (Fin N) ℂ)
  (S : Finset (HeightOneSpectrum (𝓞 E))) (c : HeightOneSpectrum (𝓞 E) → ∀ i, GL (Fin (π i).n) ℂ),
    (∀ i, (π i).form.S ⊆ S) → (∀ v ∉ S, ∀ i, (π i).IsSatake v (c v i)) → ∃ L, ObeysRiemann S (fun v => r (c v)) L

structure NotEmpty : Prop where
  satake (π : CuspFormAnyRank E) : ∀ v ∉ π.form.S, ∃ c, π.IsSatake v c
  twist (π : CuspFormAnyRank E) : ∃ (π' : CuspFormAnyRank E) (t : ℝ), π'.IsNormalised ∧
    ∀ v, π'.params v = (π.params v).map (· * (v.asIdeal.absNorm : ℂ) ^ (t * Complex.I))

end ModelCorollaries.Statement
