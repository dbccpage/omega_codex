import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

abbrev UnitaryMatrixGroup₂ (n : ℕ) : Type := unitaryGroup (Fin n) ℂ

section
variable (Γ : Type) [Group Γ] {ι : Type} (X : ι → Type) [∀ i, MulAction Γ (X i)] (n : ι → ℕ)
abbrev CompactFormOfDual : Type := ∀ i, X i → UnitaryMatrixGroup₂ (n i)
def shift : Γ →* MulAut (CompactFormOfDual X n) where
  toFun σ := ⟨⟨fun U i x => U i (σ⁻¹ • x), fun U i x => U i (σ • x), fun U => by simp, fun U => by simp⟩, fun _ _ => rfl⟩
  map_one' := MulEquiv.ext fun U => funext₂ fun i x => by simp
  map_mul' σ τ := MulEquiv.ext fun U => funext₂ fun i x => by simp [mul_smul]
abbrev CompactLGroup : Type := CompactFormOfDual X n ⋊[shift Γ X n] Γ
variable {Γ X n}
def cycleEntryTrace (G : CompactLGroup Γ X n) (i : ι) (x : X i) (k : ℕ) : ℂ := ((G ^ k).left i x).val.trace
def IsContinuousOnDual {m : ℕ} (r : CompactLGroup Γ X n →* UnitaryMatrixGroup₂ m) : Prop := Continuous fun U : CompactFormOfDual X n => r (SemidirectProduct.inl U)
end

def Reps {X : Type} (φ : X → X) (A : Set X) (T : Finset X) : Prop := ↑T ⊆ A ∧ ∀ x ∈ A, ∃! y, y ∈ T ∧ ∃ k : ℕ, φ^[k] y = x

variable (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N]

structure Datum : Type 1 where
  ι : Type
  [fin : Fintype ι]
  E : ι → Type
  [fld : ∀ i, Field (E i)]
  [nf : ∀ i, NumberField (E i)]
  X : ι → Type
  [finX : ∀ i, Fintype (X i)]
  [act : ∀ i, MulAction Gal(N/K) (X i)]
  em : ∀ i, X i → E i →+* N
  embeddingEquivariant : ∀ i (σ : Gal(N/K)) x y, em i (σ • x) y = σ (em i x y)
  f : ∀ i, RealIsobaricSum (E i)
  δ : ∀ i, Sys (E i)
  has : ∀ i, Has (f i) (δ i)
attribute [instance] Datum.fin Datum.fld Datum.nf Datum.finX Datum.act

variable {K N} {p : Nat.Primes} {m : ℕ}
abbrev placeAbsNorm₂ (v : Pl K) : ℕ := Ideal.absNorm v.asIdeal
def below {E : Type} [Field E] [NumberField E] (φ : E →+* N) (Q : Pl N) : Pl E := letI := φ.toAlgebra; Q.under (𝓞 E)
def ActsAs₂ (t : N →+* PadicAlgCl p) (g : LG p) (σ : Gal(N/K)) : Prop := ∀ y, t (σ y) = g.1 • t y

namespace Datum
variable (D : Datum K N)
abbrev L : Type := CompactLGroup Gal(N/K) D.X fun i => (D.f i).rank
abbrev Lists : Type := ∀ i, D.X i → Multiset ℂ
def Good (Q : Pl N) (a : D.Lists) : Prop := ∀ i x, (D.f i).HasIsobaricSatakeParameters (below (D.em i x) Q) (a i x)
def Cls (Q : Pl N) (a : D.Lists) (j : ℕ) (G : D.L) : Prop := IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) G.right ∧
  ∀ i (x : D.X i) (k e : ℕ), G.right ^ k • x = x → placeAbsNorm₂ (Q.under (𝓞 K)) ^ (j * k) = placeAbsNorm₂ (below (D.em i x) Q) ^ e → cycleEntryTrace G i x k = FunctorialLifts₂.ps e (a i x)
structure Classes : Prop where
  ex : ∀ Q a j (σ : Gal(N/K)), D.Good Q a → IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ → ∃ G, D.Cls Q a j G ∧ G.right = σ
  conj : ∀ Q a j G G', D.Good Q a → D.Cls Q a j G → D.Cls Q a j G' → G.right = G'.right → IsConj G G'
  pow : ∀ Q a j G (k : ℕ), D.Cls Q a j G → D.Cls Q a (j * k) (G ^ k)
  ae : ∀ᶠ v : Pl K in cofinite, ∀ Q : Pl N, Q.under (𝓞 K) = v → D.Good Q (fun i x => D.δ i (below (D.em i x) Q)) ∧ ∀ τ : Gal(N/K), IsFr Q 1 τ → τ = 1
def SatLift (r : D.L →* UnitaryMatrixGroup₂ m) (Y : RealIsobaricSum K) : Prop := ∀ Q a G, D.Good Q a → D.Cls Q a 1 G → ∀ b, Y.HasIsobaricSatakeParameters (Q.under (𝓞 K)) b ↔
  b = (r G).val.charpoly.roots ∧ ∀ τ : Gal(N/K), IsFr Q 1 τ → r (SemidirectProduct.inr τ) = 1
def Factor (r : D.L →* UnitaryMatrixGroup₂ m) (γ : Sys K) : Prop := ∀ Q a (j : ℕ) (A : Finset Gal(N/K)) (G : Gal(N/K) → D.L), D.Good Q a → 0 < j →
  (∀ σ, σ ∈ A ↔ IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ) → (∀ σ ∈ A, D.Cls Q a j (G σ) ∧ (G σ).right = σ) →
  A.card * FunctorialLifts₂.ps j (lr γ (Q.under (𝓞 K))) = ∑ σ ∈ A, (r (G σ)).val.trace
def Infty (r : D.L →* UnitaryMatrixGroup₂ m) (γ : Sys K) : Prop := ∀ (l : ∀ i, (D.E i →+* ℂ) → Multiset ℂ) l', (∀ i, HasIsobaricInfinitesimalCharacter₂ (D.δ i) (l i)) → HasIsobaricInfinitesimalCharacter₂ γ l' → ∀ (τ : N →+* ℂ) (ζ : ℂ),
  ∃ U : CompactFormOfDual D.X fun i => (D.f i).rank, (∀ i x, (U i x).val.charpoly.roots = (l i (τ.comp (D.em i x))).map (LanglandsGroupStatements.ex · ζ)) ∧
    (r (SemidirectProduct.inl U)).val.charpoly.roots = (l' (τ.comp (algebraMap K N))).map (LanglandsGroupStatements.ex · ζ)
def Value (R : Family) (t : N →+* PadicAlgCl p) (g : LG p) (G : D.L) : Prop := ActsAs₂ t g G.right ∧
  ∀ i (x : D.X i) (k : ℕ), G.right ^ k • x = x → cycleEntryTrace G i x k = R (t.comp (D.em i x)) (D.δ i) (g ^ k)
def Exact (R : Family) (r : D.L →* UnitaryMatrixGroup₂ m) (γ : Sys K) : Prop := ∀ (p : Nat.Primes) (t : N →+* PadicAlgCl p),
  (∃ l : CompletionLanglandsSubgroup (t.comp (algebraMap K N)) →* D.L, ∀ g : CompletionLanglandsSubgroup (t.comp (algebraMap K N)), D.Value R t g.1 (l g)) ∧
  ∀ g G, D.Value R t g G → R (t.comp (algebraMap K N)) γ g = (r G).val.trace
end Datum

def Functorial (R : Family) : Prop := ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N), D.Classes ∧
  ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m), IsContinuousOnDual r → ∃ (Y : RealIsobaricSum K) (γ : Sys K), Has Y γ ∧ Y.rank = m ∧ D.SatLift r Y ∧ D.Factor r γ ∧ D.Infty r γ ∧ D.Exact R r γ

def weilActionOnEmbeddings {E : Type} [Field E] (g : LG p) (t : E →+* PadicAlgCl p) : E →+* PadicAlgCl p := (MulSemiringAction.toRingHom _ _ g.1).comp t

def TensorInduction (R : Family) : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (f : RealIsobaricSum E) (δ : Sys E), Has f δ →
  ∃ (Y : RealIsobaricSum K) (γ : Sys K), Has Y γ ∧ Y.rank = f.rank ^ Module.finrank K E ∧
    (∀ (v : Pl K) (a : Sys E), (∀ w : Pl E, w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ f.HasIsobaricSatakeParameters w (a w)) → ∃ b, Y.HasIsobaricSatakeParameters v b ∧ ∀ j : ℕ,
      FunctorialLifts₂.ps j b = ∏ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = v}, FunctorialLifts₂.ps (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (a w) ^ j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) ∧
    (∀ l l', HasIsobaricInfinitesimalCharacter₂ δ l → HasIsobaricInfinitesimalCharacter₂ γ l' → ∀ τ ζ, tx (l' τ) ζ = ∏ τ' : E →+* ℂ with τ'.comp (algebraMap K E) = τ, tx (l τ') ζ) ∧
    ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, ∀ T : Finset (E →+* PadicAlgCl p), Reps (weilActionOnEmbeddings g) {t' | t'.comp (algebraMap K E) = t} T →
      R t γ g = ∏ t' ∈ T, R t' δ (g ^ Function.minimalPeriod (weilActionOnEmbeddings g) t')

def pairs (a : Multiset ℂ) : Multiset ℂ := (a.powersetCard 2).map Multiset.prod

def AsaiLiftsExist (R : Family) : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (c : Gal(E/K)), Module.finrank K E = 2 → c ≠ 1 →
  ∀ (f : RealIsobaricSum E) (δ : Sys E) (s : ℂ), Has f δ → s = 1 ∨ s = -1 → ∃ (Y : RealIsobaricSum K) (γ : Sys K), Has Y γ ∧ Y.rank = f.rank ^ 2 ∧
    (∀ (w : Pl E) a, f.HasIsobaricSatakeParameters w a →
      (∀ (w' : Pl E) a', w' ≠ w → w'.under (𝓞 K) = w.under (𝓞 K) → f.HasIsobaricSatakeParameters w' a' → Y.HasIsobaricSatakeParameters (w.under (𝓞 K)) (ten a a')) ∧
      (w.asIdeal.inertiaDeg (𝓞 K) = 2 → Y.HasIsobaricSatakeParameters (w.under (𝓞 K)) (a.map (s * ·) + (pairs a).bind (Polynomial.nthRoots 2))) ∧
      (w.asIdeal.ramificationIdx (𝓞 K) = 2 → lr γ (w.under (𝓞 K)) = pairs a + if s = 1 then a.map (· ^ 2) else 0)) ∧
    (∀ l l', HasIsobaricInfinitesimalCharacter₂ δ l → HasIsobaricInfinitesimalCharacter₂ γ l' → ∀ τ : E →+* ℂ, l' (τ.comp (algebraMap K E)) = (l τ).bind fun z => (l (τ.comp (c : E →+* E))).map (z + ·)) ∧
    ∀ (p : Nat.Primes) (t : E →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup (t.comp (algebraMap K E)),
      R (t.comp (algebraMap K E)) γ g = if g ∈ CompletionLanglandsSubgroup t then R t δ g * R (t.comp (c : E →+* E)) δ g else s * R t δ (g ^ 2)

def EndTwisted : Prop := ∃ R : Family, IsRec R ∧ Functorial R ∧ TensorInduction R ∧ AsaiLiftsExist R

def JoinTwisted : Prop := FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
  FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → AllWeakTransfers → EndTwisted

end GeneralLinearForms.Twisted
