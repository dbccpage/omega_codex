import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations (Flow)
open QuaternionForms (WeilGroup)
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar ind)
open Automorphic.Curve (extend)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

def GoodField (K : Type) [Field K] [NumberField K] : Prop := WeakInduction ℚ K ∧ WeakBaseChange ℚ K
section
variable {K : Type} [Field K] [NumberField K]
def RankOne (γ : Sys K) : Prop := ∀ᶠ v in cofinite, (γ v).card = 1
def IsGoodFieldOrRankOne (γ : Sys K) : Prop := GoodField K ∨ RankOne γ
def IsArchOnAdmissible (A : ArchFamily) : Prop := ∀ (K : Type) [Field K] [NumberField K] (γ : Sys K) (τ : K →+* ℂ), IsWeaklyAutomorphic γ → IsGoodFieldOrRankOne γ →
  (∀ w, ¬ ComplexEmbedding.IsReal τ → Outer w → A τ γ w = 0) ∧ ∀ l ζ, HasIsobaricInfinitesimalCharacter₂ γ l → A τ γ (eW ζ) = tx (l τ) ζ
def IsRecOnAdmissible (R : Family) : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) Y γ, Has Y γ → IsGoodFieldOrRankOne γ →
  (IsChar Y.rank fun g : CompletionLanglandsSubgroup t => R t γ g) ∧ ∀ v, PlaceOf t v → HasArtinLFactor t v (R t γ) (lr γ v)
variable (K) (R : Family) (A : ArchFamily)
structure IsRecAt : Prop where
  char : ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) Y γ, Has Y γ → IsChar Y.rank fun g : CompletionLanglandsSubgroup t => R t γ g
  factor : ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v γ, IsWeaklyAutomorphic γ → PlaceOf t v → HasArtinLFactor t v (R t γ) (lr γ v)
  mul : ∀ γ δ : Sys K, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → IsWeaklyAutomorphic (fun v => ten (γ v) (δ v)) ∧
    ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, R t (fun v => ten (γ v) (δ v)) g = R t γ g * R t δ g
  zeta : ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], IsWeaklyAutomorphic (WhittakerExponentBound.ind E (ch 1) : Sys K) ∧ ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t,
    R t (WhittakerExponentBound.ind E (ch 1)) g = (Finset.univ.filter fun t' : E →+* PadicAlgCl p => t'.comp (algebraMap K E) = t ∧ g ∈ CompletionLanglandsSubgroup t').card
def RecUnique : Prop := ∀ R R' : Family, IsRecAt K R → IsRecAt K R' → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) γ, IsWeaklyAutomorphic γ → ∀ g ∈ CompletionLanglandsSubgroup t, R' t γ g = R t γ g
def LocalInductionOnAdmissible : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] (δ : Sys E), IsWeaklyAutomorphic δ → IsGoodFieldOrRankOne δ → IsWeaklyAutomorphic (WhittakerExponentBound.ind E δ : Sys K) ∧
  (∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, R t (WhittakerExponentBound.ind E δ) g = ∑ t' : E →+* PadicAlgCl p with t'.comp (algebraMap K E) = t ∧ g ∈ CompletionLanglandsSubgroup t', R t' δ g) ∧
  ∀ (τ : K →+* ℂ) w, A τ (WhittakerExponentBound.ind E δ) w = ∑ τ' : E →+* ℂ with τ'.comp (algebraMap K E) = τ, A τ' δ w
def FunctorialOnAdmissible : Prop := ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N), (∀ i, IsGoodFieldOrRankOne (D.δ i)) → D.Classes ∧
  ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m), IsContinuousOnDual r → ∃ (Y : RealIsobaricSum K) (γ : Sys K), Has Y γ ∧ Y.rank = m ∧ D.SatLift r Y ∧ D.Factor r γ ∧ D.Infty r γ ∧ D.Exact R r γ
def FunctorialInfOnAdmissible : Prop := ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N), (∀ i, IsGoodFieldOrRankOne (D.δ i)) →
  ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m) Y γ, IsContinuousOnDual r → Has Y γ → D.SatLift r Y → D.ExactInf A r γ
def LGroupLiftsOnAdmissible : Prop := ∀ [Algebra K Qbar] (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra K (E i)]
  (f : ∀ i, RealIsobaricSum (E i)) (δ : ∀ i, Sys (E i)), (∀ i, Has (f i) (δ i)) → (∀ i, IsGoodFieldOrRankOne (δ i)) → ∀ (m : ℕ) (r : LGroup K E (fun i => (f i).rank) →* unitaryGroup (Fin m) ℂ),
  (Continuous fun a : Dual K E (fun i => (f i).rank) × Gal(Qbar/K) => r ⟨a.1, a.2⟩) → ∃ Y γ, Has Y γ ∧ Y.rank = m ∧ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p),
    ∃ l : CompletionLanglandsSubgroup (e.comp (algebraMap K Qbar)) →* LGroup K E fun i => (f i).rank, (Continuous fun g => (l g).left) ∧ (Continuous fun g => (l g).right) ∧ ∀ g,
      (∀ a, e ((l g).right a) = g.1.1 • e a) ∧ (∀ i (x : E i →ₐ[K] Qbar), g.1 ∈ CompletionLanglandsSubgroup (e.comp x.toRingHom) → R (e.comp x.toRingHom) (δ i) g = ((l g).left i x).val.trace) ∧
      R (e.comp (algebraMap K Qbar)) γ g = (r (l g)).val.trace
def TensorInductionOnAdmissible : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] (f : RealIsobaricSum E) δ, Has f δ → IsGoodFieldOrRankOne δ →
  ∃ (Y : RealIsobaricSum K) (γ : Sys K), IsTensor R f δ Y γ ∧ ∀ (τ : K →+* ℂ) w, ComplexEmbedding.IsReal τ → Outer w →
    A τ γ w = ∏ u : InfinitePlace E with u.embedding.comp (algebraMap K E) = τ, A u.embedding δ (w ^ u.mult)
def AsaiOnAdmissible : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] (c : Gal(E/K)), Module.finrank K E = 2 → c ≠ 1 → ∀ (f : RealIsobaricSum E) δ (s : ℂ), Has f δ → IsGoodFieldOrRankOne δ → s = 1 ∨ s = -1 →
  ∃ (Y : RealIsobaricSum K) (γ : Sys K), IsAsai R c s f δ Y γ ∧ ∀ (τ : E →+* ℂ) w, ComplexEmbedding.IsReal (τ.comp (algebraMap K E)) → Outer w →
    A (τ.comp (algebraMap K E)) γ w = if ComplexEmbedding.IsReal τ then A τ δ w * A (τ.comp (c : E →+* E)) δ w else s * A τ δ (w ^ 2)
structure LocalAt : Prop where
  parameters : IsRecAt K R ∧ RecUnique K ∧ Spherical K R ∧ IsArch (A (K := K))
  places : ∀ v : Pl K, ∃ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v
  conductor : ∀ R' : Family, IsRecAt K R' → EpsilonFactors₂.Conductor K R'
  constants [RankinSelbergDefinitions.AdeleTopologyProperties K] : EpsilonFactors₂.Local K ∧ EpsilonFactors₂.Iwahori K ∧ EpsilonFactors₂.Product K ∧ ∀ R' : Family, IsRecAt K R' → EpsilonFactors₂.Equal K R'
  equation : ∀ γ : Sys K, IsWeaklyAutomorphic γ → ModelCorollaries.Statement.HasEquation γ
  induction : LocalInductionOnAdmissible K R A
  baseChange (E : Type) [Field E] [NumberField E] [Algebra K E] : GoodField E → MainTheorems₃.LocalBaseChange R A K E
  functoriality : FunctorialOnAdmissible K R ∧ FunctorialInfOnAdmissible K A ∧ LiftsRec K R ∧ LGroupLiftsOnAdmissible K R
  asai : TensorInductionOnAdmissible K R A ∧ AsaiOnAdmissible K R A
  artin : MainTheorems₃.StrongArtin R A K ∧ MainTheorems₃.HasArtin R A K ∧ ArtinEverywhere K
  sources : IsRecOnAdmissible R ∧ IsArchOnAdmissible A
end
def EndLocal : Prop := Descent.Core → ArchUnique ∧ AsaiPoles ∧ ∃ (R : Family) (A : ArchFamily), MainTheorems₃.LeastEigenvalueAtLevel R A ∧
  ∀ (K : Type) [Field K] [NumberField K], GoodField K → LocalAt K R A

def TrO {K H : Type} [Field K] [NumberField K] [Group H] [TopologicalSpace H] (Fr : Pl K → H → Prop) (φ : C(H, ℂ)) (γ : Sys K) : Prop :=
  (∃ d, IsChar d φ) ∧ (∀ᶠ v in cofinite, ∀ u, Fr v u → ∀ j : ℕ, φ (u ^ j) = FunctorialLifts₂.ps j (γ v)) ∧ IsGoodFieldOrRankOne γ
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
  sys : ∀ (K : Type) [Field K] [NumberField K] (φ : C(H K, ℂ)) d, IsChar d φ → GoodField K ∨ d = 1 → ∃ γ, TrO (Fr K) φ γ
  aut : ∀ (K : Type) [Field K] [NumberField K] γ, IsWeaklyAutomorphic γ ∧ IsGoodFieldOrRankOne γ ↔ ∃ φ, TrO (Fr K) φ γ
  means : ∀ (K : Type) [Field K] [NumberField K] φ γ, TrO (Fr K) φ γ → ∀ (p : Nat.Primes) (w : Pl ℚ), ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal →
    Means (fun g => ind φ (j p g)) (inductionToRat (lr γ) w)
namespace Model
variable (M : Model) {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
abbrev Tr (φ : C(M.H K, ℂ)) (γ : Sys K) : Prop := TrO (M.Fr K) φ γ
def GivesPadicEmbedding (x : M.Z) (t : K →+* PadicAlgCl p) : Prop := ∀ a, M.e p (M.gal x (M.ε K a)) = t a
def loc (t : K →+* PadicAlgCl p) (φ : M.H K → ℂ) (g : LG p) : ℂ := if h : ∃ x, M.GivesPadicEmbedding x t then Automorphic.Curve.extend φ (h.choose⁻¹ * M.j p g * h.choose) else 0
def fam : Family := fun t γ => if h : ∃ φ, M.Tr φ γ then M.loc t h.choose else 0
variable (K)
structure TrRules : Prop where
  one : M.Tr (K := K) 1 (ch 1)
  mul : ∀ φ ψ (γ δ : Sys K), M.Tr φ γ → M.Tr ψ δ → M.Tr (φ * ψ) fun v => ten (γ v) (δ v)
  star : ∀ φ (γ : Sys K), M.Tr φ γ → M.Tr (star φ) (cj γ)
  congr : ∀ φ (γ δ : Sys K), M.Tr φ γ → (M.Tr φ δ ↔ γ =ᶠ[cofinite] δ)
  dim : ∀ φ (γ : Sys K) Y, M.Tr φ γ → Has Y γ → IsChar Y.rank φ ∧ φ 1 = Y.rank
  chr : ∀ κ : Pl K → ℂ, Chr κ → ∃ χ, M.Tr χ (ch κ) ∧ χ 1 = 1 ∧ ∀ u u', χ (u * u') = χ u * χ u'
  rank : ∀ φ (γ : Sys K), M.Tr φ γ → RankOne γ → IsChar 1 φ
variable (p)
structure LocRules : Prop where
  all : ∀ e : Qbar →+* PadicAlgCl p, ∃ x, ∀ a, M.e p (M.gal x a) = e a
  ex : ∀ t : K →+* PadicAlgCl p, ∃ x, M.GivesPadicEmbedding x t
  mem : ∀ x (t : K →+* PadicAlgCl p) g, M.GivesPadicEmbedding x t → (x⁻¹ * M.j p g * x ∈ M.H K ↔ g ∈ CompletionLanglandsSubgroup t)
  eq : ∀ x (t : K →+* PadicAlgCl p) (φ : M.H K → ℂ) g, M.GivesPadicEmbedding x t → (∀ u w, φ (w * u * w⁻¹) = φ u) → M.loc t φ g = Automorphic.Curve.extend φ (x⁻¹ * M.j p g * x)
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
def EmbeddingsMatchPlaces₃ : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes), ∃ ν : (K →+* PadicAlgCl p) → Pl K,
  (∀ v : Pl K, ((p : ℕ) : 𝓞 K) ∈ v.asIdeal ↔ ∃ t, ν t = v) ∧ ∀ t, M.Serves t (ν t)
def EmbeddingsMatchPlaces : Prop := ∀ (K : Type) [Field K] [NumberField K], (∀ v : Pl K, ∃ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v) ∧
  ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), (∃ v, PlaceOf t v) ∧ ∀ v, PlaceOf t v → M.Serves t v
def Well : Prop := ∀ (K : Type) [Field K] [NumberField K] φ (γ : Sys K), M.Tr φ γ → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), M.fam t γ = M.loc t φ
def Good : Prop := ∀ (K : Type) [Field K] [NumberField K] (Y : RealIsobaricSum K) γ, Has Y γ → IsGoodFieldOrRankOne γ → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v a, PlaceOf t v → Y.HasIsobaricSatakeParameters v a → Unr t v (M.fam t γ) a
def Base : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (γ : Sys K), IsWeaklyAutomorphic γ → IsGoodFieldOrRankOne γ → GoodField E ∨ RankOne γ →
  (IsWeaklyAutomorphic (res E γ) ∧ IsGoodFieldOrRankOne (res E γ)) ∧
  ∀ (p : Nat.Primes) (t : E →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, M.fam t (res E γ) g = M.fam (t.comp (algebraMap K E)) γ g
end Model
structure RealPlace (M : Model) : Type 1 where
  ι : RealWeilGroup →ₜ* M.Z
  b : ∀ (K : Type) [Field K] [NumberField K], M.Z ⧸ M.H K ≃ (K →+* ℂ)
  named : ∀ (K : Type) [Field K] [NumberField K] φ (γ : Sys K) l, M.Tr φ γ → HasIsobaricInfinitesimalCharacter₂ γ l → ∀ (x : M.Z) ζ, extend φ (x⁻¹ * ι (eW ζ) * x) = tx (l (b K x)) ζ
  gamma : ∀ (K : Type) [Field K] [NumberField K] φ (γ : Sys K), M.Tr φ γ → ∃ μ, FiniteCoverTheory.HasShifts (fun w => ind φ (ι w)) μ ∧ CompletedInductionHasShifts γ μ
namespace RealPlace
variable {M : Model} (P : RealPlace M)
structure Natural : Prop where
  comp : ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] (g : K →+* E) (x y : M.Z),
    (∀ a, M.gal x (M.ε E (g a)) = M.gal y (M.ε K a)) → (P.b E x).comp g = P.b K y
  act : ∀ (K : Type) [Field K] [NumberField K] (x : M.Z) w, P.b K ↑(P.ι w * x) = (ac w).comp (P.b K x)
def Gives (A : ArchFamily) : Prop := ∀ (K : Type) [Field K] [NumberField K] φ (γ : Sys K), M.Tr φ γ → ∀ (x : M.Z) w, A (P.b K x) γ w = extend φ (x⁻¹ * P.ι w * x)
end RealPlace
structure GoodFieldModelHypotheses (M : Model) : Prop where
  rules : M.Rules
  named : M.EmbeddingsMatchPlaces
  well : M.Well
  good : M.Good
  base : M.Base
  char : ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) Y γ, Has Y γ → IsGoodFieldOrRankOne γ → IsChar Y.rank fun g : CompletionLanglandsSubgroup t => M.fam t γ g
  factor : ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v γ, IsWeaklyAutomorphic γ → IsGoodFieldOrRankOne γ → PlaceOf t v → HasArtinLFactor t v (M.fam t γ) (lr γ v)
  sph : ∀ (K : Type) [Field K] [NumberField K], GoodField K → Spherical K M.fam

def St_member : Prop := ∀ (K : Type) [Field K] [NumberField K] (γ : Sys K) l, Tm γ → RankOne γ → HasIsobaricInfinitesimalCharacter₂ γ l →
  ∃ f : RamanujanSelberg.Form K, (∀ᶠ v in cofinite, Sat v f.φ (γ v)) ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ (l τ)
def HeckeIff : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  ∀ (K : Type) [Field K] [NumberField K] (γ : Sys K), RankOne γ → (LanglandsGroupTheory.Represents Θ γ ↔ IsWeaklyAutomorphic γ)
def St_hecke : Prop := St_member → HeckeIff
def St_lrInd : Prop := ∀ (K : Type) [Field K] [NumberField K] (E : Type) [Field E] [NumberField E] [Algebra K E] (f : RamanujanSelberg.Form E) S c, Par f S c →
  IsWeaklyAutomorphic (WhittakerExponentBound.ind E c : Sys K) → lr (WhittakerExponentBound.ind E c : Sys K) = WhittakerExponentBound.ind E (lr c)
def AtInfinityOnAdmissible : Prop := ∀ (F : Frame4) (K : Type) [Field K] [NumberField K], ∃ b : F.Z ⧸ F.sub K ≃ (K →+* ℂ), ∀ (d : ℕ) (ρ : Param (F.sub K) d) α L, IsGoodFieldOrRankOne α → HasEig (F.Frob K) ρ α → HasIsobaricInfinitesimalCharacter₂ α L →
  ∀ (g : F.Z) (ζ : ℂ) (x : F.sub K), x.val = g⁻¹ * F.ι (toWeil (expUnit₃ ζ)) * g → (ρ x).val.charpoly.roots = (L (b g)).map (LanglandsGroupStatements.ex · ζ)
def St_name : Prop := St_member → AtInfinityOnAdmissible
def St_model : Prop := St_member → HeckeIff → St_lrInd → AtInfinityOnAdmissible → Descent.Core → ∃ (M : Model) (ι : QuaternionForms.WeilReal →ₜ* M.Z), EpsilonFactors₂.RationalConductorFormula ι M.j ∧ Nonempty (RealPlace M)
def ModelHypothesesOfLocalFactorInduction : Prop := St_lrInd → ∀ M, GoodFieldModelHypotheses M
def St_arch : Prop := ∀ M (P : RealPlace M), GoodFieldModelHypotheses M → P.Natural ∧ ∃ A : ArchFamily, P.Gives A ∧ IsArchOnAdmissible A ∧
  ∀ (K : Type) [Field K] [NumberField K], GoodField K → Link.CompletedRiemannHypothesisSystems K → IsArch (A (K := K))
def St_infty : Prop := ∀ A : ArchFamily, IsArchOnAdmissible A → ∀ (K : Type) [Field K] [NumberField K] (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m) γ,
  (∀ i, IsGoodFieldOrRankOne (D.δ i)) → IsWeaklyAutomorphic γ → IsGoodFieldOrRankOne γ → D.ExactInf A r γ → D.Infty r γ
def St_lifts : Prop := St_infty → ∀ M (P : RealPlace M) (A : ArchFamily), GoodFieldModelHypotheses M → P.Natural → P.Gives A → IsArchOnAdmissible A → ∀ (K : Type) [Field K] [NumberField K], GoodField K →
  (FunctorialOnAdmissible K M.fam ∧ FunctorialInfOnAdmissible K A ∧ LiftsRec K M.fam ∧ LGroupLiftsOnAdmissible K M.fam) ∧ (TensorInductionOnAdmissible K M.fam A ∧ AsaiOnAdmissible K M.fam A) ∧ LocalInductionOnAdmissible K M.fam A ∧
  (∀ (E : Type) [Field E] [NumberField E] [Algebra K E], GoodField E → MainTheorems₃.LocalBaseChange M.fam A K E) ∧ IsRecAt K M.fam
def St_fits : Prop := ∀ M (A : ArchFamily), GoodFieldModelHypotheses M → ∀ (K : Type) [Field K] [NumberField K], GoodField K → FunctorialOnAdmissible K M.fam → FunctorialInfOnAdmissible K A →
  ∀ (f : RamanujanSelberg.Form K) S a (d : ℕ) (r : GaloisGroup K →ₜ* GL (Fin d) ℂ), Par f S a → (Set.range r).Finite → (∀ᶠ v in cofinite, HasPolynomial r v (pol (a v))) →
    ∀ v x, Sat v f.φ x → HasPolynomial r v (pol x)
def Cut : Prop := ∀ (K : Type) [Field K] [NumberField K] (E : Type) [Field E] [NumberField E] [Algebra K E] (p : Nat.Primes) (t₁ : E →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t₁, 0 < WeilGroup.deg g.1 →
  ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra K E'), (∃ t' : E' →+* PadicAlgCl p, t'.comp (algebraMap K E') = t₁.comp (algebraMap K E) ∧ g ∈ CompletionLanglandsSubgroup t') ∧
    ∀ t' : E' →+* PadicAlgCl p, t'.comp (algebraMap K E') = t₁.comp (algebraMap K E) → ∀ h ∈ CompletionLanglandsSubgroup t', WeilGroup.deg h.1 = WeilGroup.deg g.1 →
      ∃ u : WeilGroup p, ((u, 1) : LG p) ∈ CompletionLanglandsSubgroup (t₁.comp (algebraMap K E)) ∧ (u, 1)⁻¹ * h * (u, 1) ∈ CompletionLanglandsSubgroup t₁
def St_cut : Prop := ∀ M, GoodFieldModelHypotheses M → Cut
def St_unique : Prop := Cut → ∀ M, GoodFieldModelHypotheses M → ∀ (K : Type) [Field K] [NumberField K], RecUnique K
def St_end : Prop := St_member → St_hecke → St_lrInd → St_name → St_model → ModelHypothesesOfLocalFactorInduction → St_arch → St_infty → St_lifts → St_fits → St_cut → St_unique → EndLocal
end GeneralLinearForms.GoodFieldModel
