import Gln.GaussianModel.Corollaries.Statement
import Gln.GaussianModel.FormsAsCovers.Statement

noncomputable section

namespace ModelCorollaries.Statement

open NumberField IsDedekindDomain Filter Matrix MeasureTheory ComplexConjugate GaussianFoundations LanglandsGroupTheory
open FormsOfAllRanks.Statement (Eigenform)
open FormsAsCovers.Statement (params)

section

variable {G : Type} {n : ℕ}

def IsIrreducible (ρ : G → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, ρ g *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤

def fixed (ρ : G → Matrix (Fin n) (Fin n) ℂ) : ℕ := Set.finrank ℂ {x : Fin n → ℂ | ∀ g, ρ g *ᵥ x = x}

variable (G n) [Group G] [TopologicalSpace G]

abbrev Rep := G →ₜ* unitaryGroup (Fin n) ℂ

abbrev Irreducibles := Quot fun ρ σ : {ρ : Rep G n // IsIrreducible fun g => (ρ g).1} => ∃ U, ∀ g, σ.1 g = U * ρ.1 g * U⁻¹

end

variable {E : Type} [Field E] [NumberField E] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z} (Λ : Labels K E)

def Corresponds {n : ℕ} (ρ : Rep Λ.group n) (α : HeightOneSpectrum (𝓞 E) → Multiset ℂ) : Prop :=
  ∀ᶠ v in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = α v

variable (E) in
abbrev Cuspidals (n : ℕ) := Quot fun f g : Eigenform n E => params f =ᶠ[cofinite] params g

def TheoremB : Prop := ∀ n ≥ 1, ∃ e : Cuspidals E n ≃ Irreducibles Λ.group n,
  ∀ f ρ, e (Quot.mk _ f) = Quot.mk _ ρ ↔ Corresponds Λ ρ.1 (params f)

def Lemma42 : Prop := ∀ (π : CuspFormAnyRank E) (ρ : Rep Λ.group π.n), Corresponds Λ ρ π.params → IsIrreducible (fun u => (ρ u).1) →
  (π.IsNormalised ↔ ∀ (u : Λ.group) (t : ℝ), u = Z.real t → ρ u = 1)

def factor (v : HeightOneSpectrum (𝓞 E)) (β : Multiset ℂ) (s : ℂ) : ℂ := (β.map fun z => (1 - z * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹).prod

structure IsCompleted (N : ℕ) (β : HeightOneSpectrum (𝓞 E) → Multiset ℂ) (μ : Multiset ℂ) (q : ℕ) (ξ : ℂ → ℂ) : Prop where
  card_β (v) : (β v).card = N
  card_μ : μ.card = Module.finrank ℚ E * N
  pos : 0 < q
  eq (s : ℂ) : 2 < s.re → ξ s = (q : ℂ) ^ (s / 2) * (μ.map fun m => Complex.Gammaℝ (s + m)).prod * ∏' v, factor v (β v) s
  meromorphic : Meromorphic ξ
  equation : ∃ ε : ℂ, ξ =ᶠ[codiscrete ℂ] fun s => ε * conj (ξ (1 - conj s))

variable {k : ℕ} (π : Fin k → CuspFormAnyRank E) (M : Type) [Field M] [NumberField M] [Algebra E M]

abbrev LGroup := (∀ i, GL (Fin (π i).n) ℂ) × Gal(M/E)

variable {π M}

def IsArtin (v : HeightOneSpectrum (𝓞 E)) (σ : Gal(M/E)) : Prop :=
  ∃ w : Ideal (𝓞 M), w.IsPrime ∧ w.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ w

def IsClass (v : HeightOneSpectrum (𝓞 E)) (c : LGroup π M) : Prop := (∀ i, (π i).IsSatake v (c.1 i)) ∧ IsArtin v c.2

variable {Λ} (φ : Λ.group →ₜ* LGroup π M)

structure IsParameter : Prop where
  unitary (u i) : ((φ u).1 i).1 ∈ unitaryGroup (Fin (π i).n) ℂ
  frobenius : ∀ᶠ v in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → IsClass v (φ u)

structure IsTransfer {N : ℕ} (r : LGroup π M →ₜ* GL (Fin N) ℂ) (l : Multiset (CuspFormAnyRank E)) : Prop where
  rank : (l.map CuspFormAnyRank.n).sum = N
  params : ∀ᶠ v in cofinite, ∀ c, IsClass v c → (r c).1.charpoly.roots = l.bind (·.params v)

def Theorem51 : Prop := ∀ (N : ℕ) (r : LGroup π M →ₜ* GL (Fin N) ℂ),
  (∃ l, IsTransfer r l) ∧ ∀ l, IsTransfer r l → (l.card = 1 ↔ IsIrreducible fun u => (r (φ u)).1)

def Theorem52 : Prop := ∀ (N : ℕ) (r : LGroup π M →ₜ* GL (Fin N) ℂ) (S : Finset (HeightOneSpectrum (𝓞 E))) (c : HeightOneSpectrum (𝓞 E) → LGroup π M),
  (∀ i, (π i).form.S ⊆ S) → (∀ v ∉ S, IsClass v (c v)) →
    (∃ f, ObeysRiemann S (fun v => r (c v)) f ∧ meromorphicOrderAt f 1 = (-fixed fun u => (r (φ u)).1 : ℤ)) ∧
    ∃ β μ q ξ, (∀ᶠ v in cofinite, β v = (r (c v)).1.charpoly.roots) ∧ IsCompleted N β μ q ξ ∧ ∀ s, 0 < meromorphicOrderAt ξ s → s.re = 1 / 2

structure Equidistributed {G : Type} [Group G] [TopologicalSpace G] (g : HeightOneSpectrum (𝓞 E) → G) : Prop where
  law [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : G → ℂ) :
    Continuous f → (∀ x y, f (x * y * x⁻¹) = f y) → HasMean (fun v => f (g v)) (∫ x, f x ∂μ)
  error (d : ℕ) (R : G →ₜ* GL (Fin d) ℂ) : HasSharpMean (fun v => (R (g v)).1.trace) (fixed fun x => (R x).1)

def Theorem53 : Prop := (∀ i, (π i).IsNormalised) → CompactSpace φ.range ∧
  ∀ g : HeightOneSpectrum (𝓞 E) → φ.range, (∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u ∧ φ u = g v) → Equidistributed g

variable (Λ) in
def Section5 : Prop := ∀ (k : ℕ) (π : Fin k → CuspFormAnyRank E) (M : Type) [Field M] [NumberField M] [Algebra E M] [IsGalois E M],
  (∃ φ : Λ.group →ₜ* LGroup π M, IsParameter φ) ∧ ∀ φ : Λ.group →ₜ* LGroup π M, IsParameter φ → Theorem51 φ ∧ Theorem52 φ ∧ Theorem53 φ

variable (E) in
structure Claims : Prop where
  corollaryC : SatoTateLawCuspForms E
  corollaryD : WeakFunctoriality E
  corollaryE : LanglandsRiemannHypothesis E
  group (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (K : Integers.Cover Θ Z) : Equipped L → IsAbsolute K →
    Nonempty (Labels K E) ∧ ∀ Λ : Labels K E, TheoremB Λ ∧ Lemma42 Λ ∧ Section5 Λ

end ModelCorollaries.Statement
