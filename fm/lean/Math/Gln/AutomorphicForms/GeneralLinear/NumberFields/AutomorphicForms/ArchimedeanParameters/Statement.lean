import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.ArtinStatement

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

abbrev RealWeilGroup : Type := QuaternionForms.WeilReal
def Outer (w : RealWeilGroup) : Prop := QuaternionForms.WeilReal.phase w = 0
def ac (w : RealWeilGroup) : ℂ →+* ℂ := if Outer w then starRingEnd ℂ else RingHom.id ℂ

variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E] [Algebra K E] {m : ℕ}

def Shifts (γ : Sys K) (μ : Multiset ℂ) : Prop := (∀ x ∈ μ, 0 ≤ x.re) ∧ ∃ (T : Multiset ℝ) (C : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), 0 < C ∧ ‖ε‖ = 1 ∧ Differentiable ℂ Λ ∧
  (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ (∀ s, Λ s = 0 → s.re = 1 / 2) ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹)
    (Λ s * (μ.map fun x => (Gammaℝ (s + x))⁻¹).prod / ((C : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod))

abbrev ArchFamily : Type 1 := ∀ {K : Type} [Field K] [NumberField K], (K →+* ℂ) → Sys K → RealWeilGroup → ℂ

structure IsArch (A : (K →+* ℂ) → Sys K → RealWeilGroup → ℂ) : Prop where
  char : ∀ τ Y γ, Has Y γ → ComplexEmbedding.IsReal τ → Automorphic.IsChar Y.rank (A τ γ)
  off : ∀ τ γ w, IsWeaklyAutomorphic γ → ¬ ComplexEmbedding.IsReal τ → Outer w → A τ γ w = 0
  inf : ∀ τ γ l ζ, IsWeaklyAutomorphic γ → HasIsobaricInfinitesimalCharacter₂ γ l → A τ γ (FiniteCoverTheory.toWeil (expUnit₃ ζ)) = tx (l τ) ζ
  gamma : ∀ γ, IsWeaklyAutomorphic γ → ∃ μ, FiniteCoverTheory.HasShifts (∑ τ, A τ γ) μ ∧ Shifts γ μ
  twist : ∀ τ γ κ, IsWeaklyAutomorphic γ → Chr κ → A τ (tw γ κ) = A τ γ * A τ (ch κ)

def Datum.ValueInf (D : Datum K N) (A : ArchFamily) (τ : N →+* ℂ) (w : RealWeilGroup) (G : D.L) : Prop := (∀ y, τ (G.right y) = ac w (τ y)) ∧
  ∀ i (x : D.X i) (k : ℕ), G.right ^ k • x = x → cycleEntryTrace G i x k = A (τ.comp (D.em i x)) (D.δ i) (w ^ k)
def Datum.ExactInf (D : Datum K N) (A : ArchFamily) (r : D.L →* UnitaryMatrixGroup₂ m) (γ : Sys K) : Prop := ∀ (τ : N →+* ℂ) (w : RealWeilGroup),
  ((Outer w → ComplexEmbedding.IsReal (τ.comp (algebraMap K N))) → ∃ G, D.ValueInf A τ w G) ∧ ∀ G, D.ValueInf A τ w G → A (τ.comp (algebraMap K N)) γ w = (r G).val.trace

def IsTensor (R : Family) (f : RealIsobaricSum E) (δ : Sys E) (Y : RealIsobaricSum K) (γ : Sys K) : Prop := Has Y γ ∧ Y.rank = f.rank ^ Module.finrank K E ∧
    (∀ (v : Pl K) (a : Sys E), (∀ w : Pl E, w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ f.HasIsobaricSatakeParameters w (a w)) → ∃ b, Y.HasIsobaricSatakeParameters v b ∧ ∀ j : ℕ,
      FunctorialLifts₂.ps j b = ∏ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = v}, FunctorialLifts₂.ps (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (a w) ^ j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) ∧
    (∀ l l', HasIsobaricInfinitesimalCharacter₂ δ l → HasIsobaricInfinitesimalCharacter₂ γ l' → ∀ τ ζ, tx (l' τ) ζ = ∏ τ' : E →+* ℂ with τ'.comp (algebraMap K E) = τ, tx (l τ') ζ) ∧
    ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, ∀ T : Finset (E →+* PadicAlgCl p), Reps (weilActionOnEmbeddings g) {t' | t'.comp (algebraMap K E) = t} T →
      R t γ g = ∏ t' ∈ T, R t' δ (g ^ Function.minimalPeriod (weilActionOnEmbeddings g) t')
def IsAsai (R : Family) (c : Gal(E/K)) (s : ℂ) (f : RealIsobaricSum E) (δ : Sys E) (Y : RealIsobaricSum K) (γ : Sys K) : Prop := Has Y γ ∧ Y.rank = f.rank ^ 2 ∧
    (∀ (w : Pl E) a, f.HasIsobaricSatakeParameters w a →
      (∀ (w' : Pl E) a', w' ≠ w → w'.under (𝓞 K) = w.under (𝓞 K) → f.HasIsobaricSatakeParameters w' a' → Y.HasIsobaricSatakeParameters (w.under (𝓞 K)) (ten a a')) ∧
      (w.asIdeal.inertiaDeg (𝓞 K) = 2 → Y.HasIsobaricSatakeParameters (w.under (𝓞 K)) (a.map (s * ·) + (pairs a).bind (Polynomial.nthRoots 2))) ∧
      (w.asIdeal.ramificationIdx (𝓞 K) = 2 → lr γ (w.under (𝓞 K)) = pairs a + if s = 1 then a.map (· ^ 2) else 0)) ∧
    (∀ l l', HasIsobaricInfinitesimalCharacter₂ δ l → HasIsobaricInfinitesimalCharacter₂ γ l' → ∀ τ : E →+* ℂ, l' (τ.comp (algebraMap K E)) = (l τ).bind fun z => (l (τ.comp (c : E →+* E))).map (z + ·)) ∧
    ∀ (p : Nat.Primes) (t : E →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup (t.comp (algebraMap K E)),
      R (t.comp (algebraMap K E)) γ g = if g ∈ CompletionLanglandsSubgroup t then R t δ g * R (t.comp (c : E →+* E)) δ g else s * R t δ (g ^ 2)

def FunctorialInf (A : ArchFamily) : Prop := ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N)
  (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m) Y γ, IsContinuousOnDual r → Has Y γ → D.SatLift r Y → D.ExactInf A r γ

def TensorInf (R : Family) (A : ArchFamily) : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (f : RealIsobaricSum E) δ, Has f δ →
  ∃ (Y : RealIsobaricSum K) (γ : Sys K), IsTensor R f δ Y γ ∧ ∀ (τ : K →+* ℂ) w, ComplexEmbedding.IsReal τ → Outer w →
    A τ γ w = ∏ u : InfinitePlace E with u.embedding.comp (algebraMap K E) = τ, A u.embedding δ (w ^ u.mult)

def AsaiInf (R : Family) (A : ArchFamily) : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (c : Gal(E/K)),
  Module.finrank K E = 2 → c ≠ 1 → ∀ (f : RealIsobaricSum E) δ (s : ℂ), Has f δ → s = 1 ∨ s = -1 →
  ∃ (Y : RealIsobaricSum K) (γ : Sys K), IsAsai R c s f δ Y γ ∧ ∀ (τ : E →+* ℂ) w, ComplexEmbedding.IsReal (τ.comp (algebraMap K E)) → Outer w →
    A (τ.comp (algebraMap K E)) γ w = if ComplexEmbedding.IsReal τ then A τ δ w * A (τ.comp (c : E →+* E)) δ w else s * A τ δ (w ^ 2)

def ArchUnique : Prop := ∀ (K : Type) [Field K] [NumberField K] (A A' : (K →+* ℂ) → Sys K → RealWeilGroup → ℂ), IsArch A → IsArch A' → ∀ τ γ, IsWeaklyAutomorphic γ → A τ γ = A' τ γ

def EndArch : Prop := ArchUnique ∧ ∃ (R : Family) (A : ArchFamily), IsRec R ∧ (∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) ∧
  Functorial R ∧ FunctorialInf A ∧ TensorInf R A ∧ AsaiInf R A

def JoinArch : Prop := FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
  FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → AllWeakTransfers → EndArch

end GeneralLinearForms.Twisted
