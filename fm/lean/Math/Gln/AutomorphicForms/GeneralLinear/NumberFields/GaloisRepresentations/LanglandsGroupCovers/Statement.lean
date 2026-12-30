import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.CompactSplitting

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Lie (S3)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Langlands.Cover
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Twisted LocalLanglandsTheory

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} (N : Integers.Cover Θ Z) (ι : RealWeilGroup →ₜ* Z) (D : LocalLanglandsTheory.Datum) (f : D.Z ≃ₜ* Z)

structure Same : Prop where
  pos : ∀ (p : Nat.Primes) σ (n : ℤ) c, Deg (D.P p) p σ n → Z.pos (f (D.w p σ * D.s p c)) = n * Real.log p
  ker : ∀ z, D.gal z = 1 ↔ z ∈ connectedComponent (1 : D.Z)
  gal : ∀ U ∈ 𝓝 (1 : GQ), ∀ᶠ p : Nat.Primes in cofinite, ∀ z, IsFrobenius N p (f z) → ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * D.gal z ∈ U
  frob : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (π : Z →ₜ* G), Galois.NoSmallSubgroups G → ∀ᶠ p : Nat.Primes in cofinite, ∀ σ c,
    (Deg (D.P p) p σ 0 → π (f (D.w p σ * D.s p c)) = 1) ∧ (Deg (D.P p) p σ 1 → ∀ θ, IsFrobenius N p θ → IsConj (π θ) (π (f (D.w p σ * D.s p c))))
  real : ∀ (u : ℂˣ) (w : RealWeilGroup), (w.1.1 = (conj (u : ℂ) : ℂ) → f (D.ι u) = ι w) ∧ (w.1.1 = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) → f D.j = ι w)

variable {N} {K : Type} [Field K] [NumberField K] {Λ : Labels N K} {n : ℕ} (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ)
def dual (z : D.Z) : Mat n := if h : f z ∈ Λ.group then (ρ ⟨f z, h⟩).val.map conj else 0
def Trace (z : D.Z) (t : ℂ) : Prop := ∃ u : Λ.group, u = f z ∧ t = (ρ u).val.trace

def Restricts (i : ∀ p : Nat.Primes, Qb →+* PadicAlgCl p) (ε : K →+* Qb) (α : Sys K) : Prop := (∃ Y, Has Y α) ∧
  (∀ Y, Has Y α → D.Attached ε (dual D f ρ) Y ∧ ∀ v a, Y.HasIsobaricSatakeParameters v a → D.Unr ε (dual D f ρ) v a) ∧ ∀ x : D.Z,
    (∀ R : Family, IsRec R → ∀ (p : Nat.Primes) (g : LG p) (σ : GQ), (∀ a, σ (ε a) = ε a) → (∀ a, i p (D.gal x (σ a)) = g.1 • i p (D.gal x a)) →
      Trace D f ρ (D.loc p x σ (S3.equivSU2 g.2)) (R (((i p).comp (D.gal x : Qb →+* Qb)).comp ε) α g)) ∧
    ∀ A : (K →+* ℂ) → Sys K → RealWeilGroup → ℂ, IsArch A → ∀ (u : ℂˣ) (w : RealWeilGroup),
      (w.1.1 = (conj (u : ℂ) : ℂ) → Trace D f ρ (x⁻¹ * D.ι u * x) (A (D.emb ε x) α w)) ∧
      (w.1.1 = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * (conj (u : ℂ) : ℂ) → D.H ε (x⁻¹ * D.j * x) → Trace D f ρ (x⁻¹ * (D.j * D.ι u) * x) (A (D.emb ε x) α w))

variable (N) in
def Everywhere : Prop := ∃ i : ∀ p : Nat.Primes, Qb →+* PadicAlgCl p, (∀ p (a : 𝓞 Qb), a ∈ D.P p ↔ ‖i p a‖ < 1) ∧
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (Labels N K) ∧ ∀ Λ : Labels N K, (∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u) ∧ ∃ ε : K →+* Qb, (∀ z, D.H ε z ↔ f z ∈ Λ.group) ∧
    (∀ (n : ℕ) (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ) (α : Sys K), FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α → Restricts D f ρ i ε α) ∧
    ∀ n ≥ 1, ∀ φ : FormsOfAllRanks.Statement.Eigenform n K, ∃ ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ, FiniteCoverTheory.Statement.HasEigenvalues Λ ρ (FormsAsCovers.Statement.params φ) ∧
      (∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).val.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤) ∧ Restricts D f ρ i ε (FormsAsCovers.Statement.params φ)

variable (N) in
def Carries : Prop := ∃ D : LocalLanglandsTheory.Datum, D.IsLanglands ∧ LocalParameterCompatibility D ∧ Compact D ∧ ∃ f : D.Z ≃ₜ* Z, Same N ι D f ∧ Everywhere N D f

def OneGroup : Prop := (∃ (L : Lin) (_ : World L) (_ : Integers.Large L) (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z) (ι : RealWeilGroup →ₜ* Z), Equipped L ∧ IsAbsolute N ∧ FiniteCoverTheory.IsInfinite N ι) ∧
  (∃ R : Family, IsRec R) ∧ (∀ (K : Type) [Field K] [NumberField K], ∃ A : (K →+* ℂ) → Sys K → RealWeilGroup → ℂ, IsArch A) ∧ FiniteCoverTheory.Statement.Always fun _ N ι => Carries N ι

end GeneralLinearForms.Langlands.Cover
