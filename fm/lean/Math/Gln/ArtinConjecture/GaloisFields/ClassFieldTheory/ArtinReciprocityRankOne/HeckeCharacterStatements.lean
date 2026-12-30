import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.LocalLanglandsBridge
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open NumberField.InfinitePlace.Completion
noncomputable section
namespace ArtinGalois.Fam.F8B_hk2
open LocalCorrespondence (lf)

section vocab
variable {K : Type} [Field K] [NumberField K]
def uF (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) : (RamanujanSelberg.Ad K)ˣ :=
  GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := 1) v (RamanujanSelberg.blockScalarDiagonal 1 x))
def uC (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ) : (RamanujanSelberg.Ad K)ˣ :=
  GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w (ringEquivComplexOfIsComplex hw) (RamanujanSelberg.blockScalarDiagonal 1 z))
def IsUnitaryHeckeCharacter₆ (c : (RamanujanSelberg.Ad K)ˣ →* Circle) : Prop :=
  Continuous c ∧ ∀ y : Kˣ, c (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom y) = 1
def toG (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (g : RamanujanSelberg.G K 1) : ℂ := (c (GeneralLinearGroup.det g) : ℂ)
def Cen {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) (c : (RamanujanSelberg.Ad K)ˣ →* Circle) : Prop :=
  ∀ z g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = (c z : ℂ) * φ g
end vocab

def HeckeCharTrivialOfAlmostAll : Prop := ∀ (K : Type) [Field K] [NumberField K] (c : (RamanujanSelberg.Ad K)ˣ →* Circle), IsUnitaryHeckeCharacter₆ c →
  (∀ᶠ v in cofinite, ∀ x, c (uF v x) = 1) → c = 1

def CenParC : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ) (c : (RamanujanSelberg.Ad K)ˣ →* Circle),
  0 < n → IsUnitaryHeckeCharacter₆ c → (∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, Cen ψ c) → ∀ (w : InfinitePlace K) (hw : w.IsComplex) (P : Multiset (ℤ × ℂ)),
    ArtinGalois.Aut.HasComplexLocalParameter w hw φ P → ∀ z : ℂˣ, (c (uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC P.sum.1 P.sum.2 z

def HeckeCharComplexParameter : Prop := ∀ (K : Type) [Field K] [NumberField K] (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (w : InfinitePlace K)
  (hw : w.IsComplex) (k : ℤ) (u : ℂ), IsUnitaryHeckeCharacter₆ c → (∀ z : ℂˣ, (c (uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC k u z) →
    ArtinGalois.Aut.HasComplexLocalParameter w hw (toG c) {(k, u)}

def IdeleNormProperties : Prop := ∀ (K K' : DworkFamily.St.Fld) [NumberField K] [NumberField K'] [IsTotallyComplex K] (h : K ≤ K'),
  ∃ N : (RamanujanSelberg.Ad K')ˣ →* (RamanujanSelberg.Ad K)ˣ, Continuous N ∧
    (∀ (u : K'ˣ) (a : Kˣ), (letI := (IntermediateField.inclusion h).toRingHom.toAlgebra;
      (a : K) = Algebra.norm K (u : K')) →
      N (Units.map (algebraMap K' (RamanujanSelberg.Ad K')).toMonoidHom u) = Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom a) ∧
    (∀ (v : RamanujanSelberg.Pl K) (v' : RamanujanSelberg.Pl K'), ArtinGalois.Fam.PlaceLiesAbove v' v → ∃ e : LocalCorrespondence.Ext (lf v) (lf v'), ArtinGalois.Fam.EOv h e) ∧
    (∀ (v : RamanujanSelberg.Pl K) (v' : RamanujanSelberg.Pl K') (e : LocalCorrespondence.Ext (lf v) (lf v')), ArtinGalois.Fam.EOv h e →
      (∀ (b : (v'.adicCompletion K')ˣ) (a : (v.adicCompletion K)ˣ), (a : v.adicCompletion K) = e.nm b →
        N (uF v' b) = uF v a) ∧
      ∀ f : ℕ, Ideal.absNorm v'.asIdeal = Ideal.absNorm v.asIdeal ^ f → ∀ (b : v'.adicCompletion K') (m : ℤ),
        Valued.v b = WithZero.exp m → Valued.v (e.nm b) = WithZero.exp ((f : ℤ) * m)) ∧
    ∀ (w : InfinitePlace K) (hw : w.IsComplex) (w' : InfinitePlace K') (hw' : w'.IsComplex) (z : ℂˣ),
      (ArtinGalois.Fam.rs h w'.embedding = w.embedding → N (uC w' hw' z) = uC w hw z) ∧
      (ArtinGalois.Fam.rs h w'.embedding = ComplexEmbedding.conjugate w.embedding →
        N (uC w' hw' z) = uC w hw (Units.map (starRingEnd ℂ).toMonoidHom z))
def N_j2 : Prop := HeckeCharTrivialOfAlmostAll → CenParC → HeckeCharComplexParameter → IdeleNormProperties → NormCompositionOfLocalLanglands
def CentralCharLanglandsOfHeckeCharFacts : Prop := HeckeCharTrivialOfAlmostAll → CenParC → HeckeCharComplexParameter → CentralCharacterOfLocalLanglands
end ArtinGalois.Fam.F8B_hk2
