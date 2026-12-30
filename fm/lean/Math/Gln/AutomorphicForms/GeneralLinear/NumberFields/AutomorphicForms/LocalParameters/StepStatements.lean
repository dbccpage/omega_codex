import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms LanglandsGroupTheory
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar ind)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

section
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
def TraceMatchesFrobenius {H : Type} [Group H] [TopologicalSpace H] (Fr : Pl K → H → Prop) (φ : C(H, ℂ)) (γ : Sys K) : Prop :=
  (∃ d, IsChar d φ) ∧ ∀ᶠ v in cofinite, ∀ u, Fr v u → ∀ j : ℕ, φ (u ^ j) = FunctorialLifts₂.ps j (γ v)
def mean (F : LG p → ℂ) (g : LG p) : ℂ := ⨍ τ : WeilGroup.inertia p, F (g * (τ.1, 1)) ∂Measure.haar
def Means (F : LG p → ℂ) (β : Multiset ℂ) : Prop := HasHalfIntegralWeights (p : ℕ) β ∧ ∀ (g : LG p) (k : ℕ+), WeilGroup.deg g.1 = (k : ℕ) → mean F g = (β.map (sp (p : ℕ) k g.2)).sum
def Deg (t : K →+* PadicAlgCl p) (v : Pl K) : Prop := (∀ g ∈ CompletionLanglandsSubgroup t, (primeDegreeK v : ℤ) ∣ WeilGroup.deg g.1) ∧ ∃ g ∈ CompletionLanglandsSubgroup t, WeilGroup.deg g.1 = primeDegreeK v
def Unr (t : K →+* PadicAlgCl p) (v : Pl K) (F : LG p → ℂ) (a : Multiset ℂ) : Prop := ∀ g ∈ CompletionLanglandsSubgroup t, ∀ j : ℕ, WeilGroup.deg g.1 = primeDegreeK v * j → F g = FunctorialLifts₂.ps j a
def move (w : WeilGroup p) (t : K →+* PadicAlgCl p) : K →+* PadicAlgCl p := (MulSemiringAction.toRingHom _ _ w).comp t
end

structure Model : Type 1 where
  Z : Flow
  gal : Z →ₜ* GalQ
  onto : Function.Surjective gal
  j : ∀ p : Nat.Primes, LG p →ₜ* Z
  e : ∀ p : Nat.Primes, Qbar →+* PadicAlgCl p
  usual : ∀ p g a, e p (gal (j p g) a) = g.1 • e p a
  ε : ∀ (K : Type) [Field K] [NumberField K], K →+* Qbar
  H : ∀ (K : Type) [Field K] [NumberField K], Subgroup Z
  mem : ∀ (K : Type) [Field K] [NumberField K] z, z ∈ H K ↔ ∀ a, gal z (ε K a) = ε K a
  isOpen : ∀ (K : Type) [Field K] [NumberField K], IsOpen (H K : Set Z)
  Fr : ∀ (K : Type) [Field K] [NumberField K], Pl K → H K → Prop
  ex : ∀ (K : Type) [Field K] [NumberField K], ∀ᶠ v in cofinite, ∃ u, Fr K v u
  frob : ∀ (K : Type) [Field K] [NumberField K] (A : Finset Qbar), ∀ᶠ v in cofinite, ∀ u, Fr K v u → ∃ (σ : GalQ) (P : Ideal (𝓞 Qbar)), (∀ a ∈ A, gal u a = σ a) ∧ P.IsPrime ∧
    P.comap (RingOfIntegers.mapRingHom (ε K)) = v.asIdeal ∧ ∀ x : 𝓞 Qbar, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P
  sys : ∀ (K : Type) [Field K] [NumberField K] (φ : C(H K, ℂ)) d, IsChar d φ → ∃ γ, TraceMatchesFrobenius (Fr K) φ γ
  aut : ∀ (K : Type) [Field K] [NumberField K] γ, IsWeaklyAutomorphic γ ↔ ∃ φ, TraceMatchesFrobenius (Fr K) φ γ
  means : ∀ (K : Type) [Field K] [NumberField K] φ γ, TraceMatchesFrobenius (Fr K) φ γ → ∀ (p : Nat.Primes) (w : Pl ℚ), ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal →
    Means (fun g => ind φ (j p g)) (inductionToRat (lr γ) w)
  ev : ∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K
  wt : AllWeakTransfers

namespace Model
variable (M : Model) {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
abbrev Tr (φ : C(M.H K, ℂ)) (γ : Sys K) : Prop := TraceMatchesFrobenius (M.Fr K) φ γ
def DefinesPadicEmbedding (x : M.Z) (t : K →+* PadicAlgCl p) : Prop := ∀ a, M.e p (M.gal x (M.ε K a)) = t a
def loc (t : K →+* PadicAlgCl p) (φ : M.H K → ℂ) (g : LG p) : ℂ := if h : ∃ x, M.DefinesPadicEmbedding x t then Automorphic.Curve.extend φ (h.choose⁻¹ * M.j p g * h.choose) else 0
def fam : Family := fun t γ => if h : ∃ φ, M.Tr φ γ then M.loc t h.choose else 0
variable (K)
structure TrRules : Prop where
  one : M.Tr (K := K) 1 (ch 1)
  mul : ∀ φ ψ (γ δ : Sys K), M.Tr φ γ → M.Tr ψ δ → M.Tr (φ * ψ) fun v => ten (γ v) (δ v)
  star : ∀ φ (γ : Sys K), M.Tr φ γ → M.Tr (star φ) (cj γ)
  congr : ∀ φ (γ δ : Sys K), M.Tr φ γ → (M.Tr φ δ ↔ γ =ᶠ[cofinite] δ)
  dim : ∀ φ (γ : Sys K) Y, M.Tr φ γ → Has Y γ → IsChar Y.rank φ ∧ φ 1 = Y.rank
  chr : ∀ κ : Pl K → ℂ, Chr κ → ∃ χ, M.Tr χ (ch κ) ∧ χ 1 = 1 ∧ ∀ u u', χ (u * u') = χ u * χ u'
variable (p)
structure LocRules : Prop where
  all : ∀ e : Qbar →+* PadicAlgCl p, ∃ x, ∀ a, M.e p (M.gal x a) = e a
  ex : ∀ t : K →+* PadicAlgCl p, ∃ x, M.DefinesPadicEmbedding x t
  mem : ∀ x (t : K →+* PadicAlgCl p) g, M.DefinesPadicEmbedding x t → (x⁻¹ * M.j p g * x ∈ M.H K ↔ g ∈ CompletionLanglandsSubgroup t)
  eq : ∀ x (t : K →+* PadicAlgCl p) (φ : M.H K → ℂ) g, M.DefinesPadicEmbedding x t → (∀ u w, φ (w * u * w⁻¹) = φ u) → M.loc t φ g = Automorphic.Curve.extend φ (x⁻¹ * M.j p g * x)
  hom : ∀ t : K →+* PadicAlgCl p, ∃ J : CompletionLanglandsSubgroup t →ₜ* M.H K, ∀ φ (g : CompletionLanglandsSubgroup t), M.loc t φ g = φ (J g)
  off : ∀ (t : K →+* PadicAlgCl p) φ, ∀ g ∉ CompletionLanglandsSubgroup t, M.loc t φ g = 0
  cont : ∀ (t : K →+* PadicAlgCl p) (φ : C(M.H K, ℂ)), Continuous (M.loc t φ)
  isOpen : ∀ t : K →+* PadicAlgCl p, IsOpen (CompletionLanglandsSubgroup t : Set (LG p)) ∧ (CompletionLanglandsSubgroup t).FiniteIndex
  conj : ∀ (t : K →+* PadicAlgCl p) (φ : M.H K → ℂ) (h g : LG p), (∀ u w, φ (w * u * w⁻¹) = φ u) → M.loc (move h.1 t) φ (h * g * h⁻¹) = M.loc t φ g
  ind : ∀ (φ : M.H K → ℂ) g, (∀ u w, φ (w * u * w⁻¹) = φ u) → ind φ (M.j p g) = ∑ t : K →+* PadicAlgCl p, M.loc t φ g
def Four : Prop := ∀ φ (γ : Sys K), M.Tr φ γ → (∀ v : Pl K, ((p : ℕ) : 𝓞 K) ∈ v.asIdeal → HasHalfIntegralWeights (q v) (lr γ v)) ∧ ∀ (g : LG p) (k : ℕ+), WeilGroup.deg g.1 = (k : ℕ) →
  ∑ t : K →+* PadicAlgCl p, mean (M.loc t φ) g = ∑ᶠ v ∈ {v : Pl K | ((p : ℕ) : 𝓞 K) ∈ v.asIdeal},
    if primeDegreeK v ∣ k then primeDegreeK v * ((lr γ v).map (sp (q v) (k / primeDegreeK v) g.2)).sum else 0
def Rules : Prop := ∀ (K : Type) [Field K] [NumberField K], LocalRootRules K ∧ LrTw K ∧ M.TrRules K ∧ ∀ p, M.LocRules K p ∧ M.Four K p
def Serves {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (t : K →+* PadicAlgCl p) (v : Pl K) : Prop := Deg t v ∧ ∀ φ γ, M.Tr φ γ → HasArtinLFactor t v (M.loc t φ) (lr γ v)
def EmbeddingsMatchPlaces₄ : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes), ∃ ν : (K →+* PadicAlgCl p) → Pl K,
  (∀ v : Pl K, ((p : ℕ) : 𝓞 K) ∈ v.asIdeal ↔ ∃ t, ν t = v) ∧ ∀ t, M.Serves t (ν t)
def PlacesHaveEmbeddings : Prop := ∀ (K : Type) [Field K] [NumberField K], (∀ v : Pl K, ∃ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v) ∧
  ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), (∃ v, PlaceOf t v) ∧ ∀ v, PlaceOf t v → M.Serves t v
def Well : Prop := ∀ (K : Type) [Field K] [NumberField K] φ (γ : Sys K), M.Tr φ γ → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), M.fam t γ = M.loc t φ
def Good : Prop := ∀ (K : Type) [Field K] [NumberField K] (Y : RealIsobaricSum K) γ, Has Y γ → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v a, PlaceOf t v → Y.HasIsobaricSatakeParameters v a → Unr t v (M.fam t γ) a
def Base : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (γ : Sys K), IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (res E γ) ∧
  ∀ (p : Nat.Primes) (t : E →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, M.fam t (res E γ) g = M.fam (t.comp (algebraMap K E)) γ g
end Model

def St_usual : Prop := ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Large L] (Z : Flow) (S : FiniteCoverTheory.Stage L Z), Equipped L →
  ∃ (ι : QuaternionForms.WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, LG p →ₜ* Z) (e : ∀ p : Nat.Primes, Qbar →+* PadicAlgCl p), (∀ p g a, e p (S.T.galois (j p g) a) = g.1 • e p a) ∧
    (∀ p g, Z.pos (j p g) = WeilGroup.deg g.1 * Real.log p) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (f : Z →ₜ* G), Galois.NoSmallSubgroups G → ∀ᶠ p : Nat.Primes in cofinite,
      (∀ g, WeilGroup.deg g.1 = 0 → f (j p g) = 1) ∧ ∀ g, WeilGroup.deg g.1 = 1 → IsConj (f (frob S.E.toCover p)) (f (j p g))) ∧
    ∀ (ρ : URep Z) (gamma : ℂ → ℂ) (M : Nat.Primes → ℂ → ℂ), FactorOf QuaternionForms.WeilReal.Basic (fun x => ρ.char (ι x)) gamma →
      (∀ p : Nat.Primes, FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) (M p)) → ∃ r, HasEquation gamma M r
def St_mean : Prop := ∀ (p : Nat.Primes) (X : Slices (LG p)), (∀ (χ : C(LG p, ℂ)) (M : ℂ → ℂ), FactorOf (WeilGroup.Basic p) χ M → ∃ A B : Multiset ℂ, (∀ z ∈ A + B, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧
    (∀ s : ℂ, 0 < s.re → M s = eulerFactorPolynomial B (((p : ℕ) : ℂ) ^ (-s)) / eulerFactorPolynomial A (((p : ℕ) : ℂ) ^ (-s))) ∧ ∀ k : ℕ+, X.E k χ = FunctorialLifts₂.ps k A - FunctorialLifts₂.ps k B) →
  ∀ (F : C(LG p, ℂ)) d β, IsChar d F → 0 ∉ β → (∀ k : ℕ+, X.E k F = FunctorialLifts₂.ps k β) → Means F β
def St_model : Prop := St_usual → St_mean → AllWeakTransfers → (∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K ∧
  ∀ (L : Lin) [World L] [Large L] (Θ : Theta L), Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) → Nonempty Model
def St_rules : Prop := ∀ M : Model, M.Rules
def PlaceMatchingStatement : Prop := ∀ M : Model, M.Rules → M.EmbeddingsMatchPlaces₄
def ParameterListMatch : Prop := ∀ M : Model, M.Rules → M.EmbeddingsMatchPlaces₄ → M.PlacesHaveEmbeddings
def St_pos : Prop := ∀ (p : Nat.Primes) (G : Subgroup (LG p)) (F F' : G → ℂ) d d', IsChar d F → IsChar d' F' → (∃ g ∈ G, 0 < WeilGroup.deg g.1) →
  (∀ g : G, 0 < WeilGroup.deg g.1.1 → F g = F' g) → F = F'
def St_well : Prop := St_pos → ∀ M : Model, M.Rules → M.PlacesHaveEmbeddings → M.Well
def St_good : Prop := St_pos → ∀ M : Model, M.Rules → M.PlacesHaveEmbeddings → M.Well → M.Good
def St_sph : Prop := ∀ M : Model, M.Rules → M.PlacesHaveEmbeddings → M.Well → M.Good → ∀ (K : Type) [Field K] [NumberField K], Spherical K M.fam
def St_base : Prop := ∀ M : Model, M.Rules → M.PlacesHaveEmbeddings → M.Well → M.Good → M.Base
def St_uniq : Prop := St_pos → (∀ (K : Type) [Field K] [NumberField K], (∀ γ : Sys K, IsWeaklyAutomorphic γ → (∃ Y, Has Y γ) ∧ ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], IsWeaklyAutomorphic (res E γ)) ∧
    ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∃ v, PlaceOf t v ∧ Deg t v) →
  ∀ R R' : Family, IsRec R → IsRec R' → ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) γ, IsWeaklyAutomorphic γ → ∀ g ∈ CompletionLanglandsSubgroup t, R' t γ g = R t γ g
def St_liftsRec : Prop := ∀ M : Model, M.Rules → M.PlacesHaveEmbeddings → M.Well → M.Good → ∀ (K : Type) [Field K] [NumberField K], Spherical K M.fam → LiftsRec K M.fam
def ExactLiftsAtFinitePlacesAllFields : Prop := ∀ M : Model, M.Rules → M.Well → ∀ (K : Type) [Field K] [NumberField K], ExactLiftsAtFinitePlaces K M.fam

end GeneralLinearForms.Local
