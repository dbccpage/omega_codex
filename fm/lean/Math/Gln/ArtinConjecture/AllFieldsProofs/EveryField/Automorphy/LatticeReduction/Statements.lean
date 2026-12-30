import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Ordinary
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory MonoidalCategory
open ArtinSoluble ArtinSoluble.L

def ChartZeroIn : Prop := ∀ (p N : ℕ) [Fact p.Prime] (K R ι : Type) [Fintype ι] [Field K] [NumberField K] [CommRing R]
  [Sh.IsSt p R] (g : ι → Sh.Gen K) (η : ι → Polynomial R) (I : Ideal R), Sh.IsChart p g η I → p ≠ 2 → η = 0 →
  ∃ e : Sh.chart p N g η ≅ Sh.lat N R (Set.range fun j => (g j).w),
    ∀ j, Sh.Carries e.hom (Sh.chartT p N g η j) (Sh.latticeHecke N R (Set.range fun j => (g j).w) (g j).w)

def OrdIn : Prop := ∀ (p N : ℕ) [Fact p.Prime] [NeZero N] (K : Type) [Field K] [NumberField K] (V : An.Places p K)
  (𝒱 : Loc.Weight N) (k : V.ι → ℤ) (X : ArtinAllFields.Cx.Side p K), ∃ c : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R],
  IsNilpotent (p : R) → ∀ (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (δ : Fin N → (ArtinSoluble.Z.K.Af K)ˣ →* Rˣ) (a : V.ι → Fin N → Rˣ),
  V.IsOrd 𝒱 k j X δ a → ∃ f : V.test (V.alg 𝒱 k j) 0 (V.ordRoots 𝒱 a) ⟶ Sh.one.obj (Sh.ps X V.set δ), Sh.IsIsogenyQuasiIsoUpToScalar ((p : R) ^ c) f

def S1Sharp : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev) (R : ℕ → Type)
  [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p) (y : Sh.Datum D.N (Sh.StageRingProduct R) S) (Tw : Sh.Tower D.N 𝔫.K R)
  (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)),
  IsAbsentFromTowerComplex 𝔫 S x ((𝔫.charted y).obj Tw) ρ → IsAbsentFromTowerComplex 𝔫 S x ((𝔫.sharp y).obj Tw) ρ

def S1Deep : Prop := ChartZeroIn → ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫)
  (S : D.K.Lev), S.IsDeep → ∀ (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p))
  (L : V.Lift S δ ρ 0), IsConst V L → ∀ Tw : Sh.Tower D.N 𝔫.K (Sh.TruncatedStageRing L.B), Sh.IsTower (ArtinAllFields.Cx.wild p 𝔫.K) Tw →
  IsAbsentAtWildLevel 𝔫 S (L.f.comp (Sh.lim L.B)) Tw ρ → IsAbsentFromTowerComplex 𝔫 S (L.f.comp (Sh.lim L.B)) ((𝔫.charted L.y.st).obj Tw) ρ

def S1AlgMod : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev)
  (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (L : V.Lift S δ ρ 0),
  IsConst V L → ∀ (𝒱' : Loc.Weight D.N) (j : ℕ),
  Sh.IsMod V.set (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B j)).comp (L.j u)))

def S1Tower : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev)
  (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (L : V.Lift S δ ρ 0),
  IsConst V L → S.IsDeep → S1AlgMod → ∀ 𝒱' : Loc.Weight D.N,
  Sh.IsTower (ArtinAllFields.Cx.wild p 𝔫.K) ((𝔫.blkWild L.y.st V.blk).obj fun i => πΨ V 𝒱' L (Sh.TruncatedStageRing L.B i.1) (algebraMap _ _))

def S1Whole : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev)
  (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p)
  (L : V.Lift S δ ρ η) (𝒱' : Loc.Weight D.N),
  IsAbsentAtWildLevel 𝔫 S (L.f.comp (Sh.lim L.B)) (TwWhole 𝔫 S V L 𝒱') ρ →
  IsAbsentAtWildLevel 𝔫 S (L.f.comp (Sh.lim L.B)) ((𝔫.blkWild L.y.st V.blk).obj fun i => πΨ V 𝒱' L (Sh.TruncatedStageRing L.B i.1) (algebraMap _ _)) ρ

def OrdinaryAtOffPlaces : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev),
  S.IsDeep → ∀ (δ : Chars D (PadicAlgCl p)) (x : D.K.G → ArtinAllFields.Gal.Mat (2 * D.b) (PadicAlgCl p)), IsLiftQ x →
  (∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1) →
  (∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if ArtinAllFields.Gal.up v.1.1 then D.h i else -D.h i) →
  ∀ (L : V.Lift S δ x 0), IsConst V L →
  ∃ (V' : An.Places p 𝔫.K) (jB : ∀ u, NormalClosureIntegers (V'.𝒦 u) →+* L.B) (aa : ∀ i : Sh.StageIndex₂, V'.ι → Fin D.N → (Sh.TruncatedStageRing L.B i.1)ˣ),
    V'.set = ArtinAllFields.Cx.wild p 𝔫.K \ V.set ∧ (∀ u a, L.b.f (jB u a) = a) ∧ ∀ i,
    V'.IsOrd V.𝒱 (kOff 𝔫 V V') (fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)) 𝔫.X (𝔫.stageCharacter₂ L.y.st i) (aa i)

def S1OffOrd : Prop := OrdIn → S1AlgMod → ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫)
  (S : D.K.Lev) (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (L : V.Lift S δ ρ 0),
  IsConst V L → S.IsDeep → ∀ (𝒱' : Loc.Weight D.N) (V' : An.Places p 𝔫.K), V'.set = ArtinAllFields.Cx.wild p 𝔫.K \ V.set →
  ∀ (jB : ∀ u, NormalClosureIntegers (V'.𝒦 u) →+* L.B) (aa : ∀ i : Sh.StageIndex₂, V'.ι → Fin D.N → (Sh.TruncatedStageRing L.B i.1)ˣ),
  (∀ i, V'.IsOrd V.𝒱 (kOff 𝔫 V V') (fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)) 𝔫.X (𝔫.stageCharacter₂ L.y.st i) (aa i)) →
  IsAbsentAtWildLevel 𝔫 S (L.f.comp (Sh.lim L.B)) (TwTest 𝔫 S V L 𝒱' V' jB aa) ρ → IsAbsentAtWildLevel 𝔫 S (L.f.comp (Sh.lim L.B)) (TwWhole 𝔫 S V L 𝒱') ρ

def S1OffCone : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev)
  (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (L : V.Lift S δ ρ 0)
  (𝒱' : Loc.Weight D.N) (V' : An.Places p 𝔫.K) (jB : ∀ u, NormalClosureIntegers (V'.𝒦 u) →+* L.B)
  (aa : ∀ i : Sh.StageIndex₂, V'.ι → Fin D.N → (Sh.TruncatedStageRing L.B i.1)ˣ),
  IsAbsentAtWildLevel 𝔫 S (L.f.comp (Sh.lim L.B)) (TwInd 𝔫 S V L 𝒱' V' jB) ρ → IsAbsentAtWildLevel 𝔫 S (L.f.comp (Sh.lim L.B)) (TwTest 𝔫 S V L 𝒱' V' jB aa) ρ

def S1OffLat : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev)
  (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (L : V.Lift S δ ρ 0),
  IsConst V L → ∀ (𝒱' : Loc.Weight D.N) (V' : An.Places p 𝔫.K), V'.set = ArtinAllFields.Cx.wild p 𝔫.K \ V.set →
  ∀ (jB : ∀ u, NormalClosureIntegers (V'.𝒦 u) →+* L.B), (∀ u a, L.b.f (jB u a) = a) → ∀ ι : PadicAlgCl p ≃+* ℂ,
  LatAbsent 𝔫 S L.B L.b (L.f.comp (Sh.lim L.B)) ι ρ → IsAbsentAtWildLevel 𝔫 S (L.f.comp (Sh.lim L.B)) (TwInd 𝔫 S V L 𝒱' V' jB) ρ

def Step1J : Prop := ChartZeroIn → OrdIn → S1Sharp → S1Deep → S1AlgMod → S1Tower → S1Whole → OrdinaryAtOffPlaces → S1OffOrd → S1OffCone → S1OffLat → Step1L

end ArtinAllFieldsProofs.EfAuto.AlgebraicModule
