import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.ApproximantsStatement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum)
open DworkFamily.St (Gal)
set_option genInjectivity false
set_option genSizeOf false

structure FamilySystemData (B : Base) where
  d1 : I1
  d2 : I2 d1
  d3 : I3 B.p d1 d2
  d4 : I4 d3
  d5 : I5 d4
  d6 : I6 d5
  d7 : I7 d6
  d8 : I8 d7
  d9 : I9 d8
  d10 : AuxiliaryFieldDatum d9
  d11 : ReflectionTowerDatum d10
  base : ArtinGalois.Fam.BaseOf B d4
  toC : ∀ x, Qb.toC x = B.iC (B.jp x)
variable {B : Base}
structure Fits (Δ : FamilySystemData B) {D : Datum B} (A : F0 D) (S : Setting B.p) : Prop where
  E : ∀ g, g ∈ S.E.E ↔ toAbsoluteGalois B.p g ∈ Gal B.E
  P : ∃ v : QPlace, v.ideal = Δ.d3.P ∧ S.E.v = Place.ofQ B.p v
  F : ∀ g, g ∈ S.F ↔ toAbsoluteGalois B.p g ∈ Gal D.F
  K : ∀ g, g ∈ S.K ↔ toAbsoluteGalois B.p g ∈ Gal D.K
  ω : ∀ g, (S.ω g : ℤ) = A.ω (toAbsoluteGalois B.p g)
  rot : ∀ g ∈ S.F, S.rot g = A.cc (toAbsoluteGalois B.p g)
  c_L : toAbsoluteGalois B.p S.c ∈ Gal Δ.d1.L
  R : ∀ v, Place.ofSeq B.p v ∈ S.R ↔ ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n)
  d : S.d = A.dW
  ξ : ∀ g ∈ S.K, S.rot g = 0 → ∀ i, (S.ξ 0 g).toAdd i = A.a (toAbsoluteGalois B.p g) (Fin.cast d i)
def BelongsToGroundField (Δ : FamilySystemData B) {D : Datum B} (A : F0 D) : Prop :=
  ArtinGalois.Fam.DatumOf Δ.d11 D ∧ ArtinGalois.Fam.ArisesFromData D Δ.d8 A ∧ A.IsDisjointTotallyRealField Δ.d10.Ω
def Big (Δ : FamilySystemData B) (c : Coef B) : Prop := ∀ (D : Datum B) (A : F0 D), BelongsToGroundField Δ A → A.ValIn c
def IsCoord {G : Type} [CommGroup G] [TopologicalSpace G] (c : Coef B) (k : PadicCoefficientRing₂ B.p) {m : ℕ} (b : PadicIntPower B.p m → G)
    (e : WeightAlgebra k m ≃+* Iwasawa c.O G) : Prop :=
  (∀ (o : k.O) (o' : c.O), o.1 = o'.1 → e (MvPowerSeries.C o) = algebraMap _ _ o') ∧
  ∀ θ : PadicIntPower B.p m →* (WeightAlgebra k m)ˣ, IsUniv θ → ∀ y, e (θ y) = Iwasawa.of c.O (b y)
structure Bas (D : Datum B) (m : ℕ) where
  b : PadicIntPower B.p m ≃ₜ* WeightGroup D × Dg D
  adapted : ∃ J : Set (Fin m), ∀ y, (b y).1 = 1 ↔ ∀ i ∉ J, y.toAdd i = 0

variable [CanP]
structure LevelFamily (D : Datum B) (c : Coef B) where
  S : Finset (RamanujanSelberg.Pl D.F)
  h : D.S0 ⊆ S
  hq : ∀ i n, D.q i n ∉ S
  nn : Ideal (NumberField.RingOfIntegers D.F)
  hnn : nn ≠ ⊥
  φ : RamanujanSelberg.G D.K D.N → ℂ
  𝔊 : Loci (D.lev S h hq nn hnn) c
  𝓕 : FamilyThroughAnchor 𝔊 φ
  unr : ∀ w : RamanujanSelberg.Pl D.K, (B.p : NumberField.RingOfIntegers D.K) ∈ w.asIdeal → ¬ D.LiesAbovePlaceSet₂ D.P w → ArtinGalois.Fam.UnrAt w φ
def WOv {D D' : Datum B} {c : Coef B} {𝔊 : Loci D c} {𝔊' : Loci D' c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ') (𝓕 : FamilyThroughAnchor 𝔊 φ) (s : ArtinGalois.Fam.SrW D' c →+* ArtinGalois.Fam.SrW D c) (g : 𝓕'.HeckeRingScalarExtension →+* 𝓕.HeckeRingScalarExtension) : Prop :=
  ∀ x, g (𝓕'.sW x) = 𝓕.sW (s x)
def smW {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) : ArtinGalois.Fam.SrW D' c →+* ArtinGalois.Fam.SrW D c :=
  ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) L.ν L.cont
def Interp {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ) (w : RamanujanSelberg.Pl D.K)
    (η : Gal D.K →* ℂˣ) (H : 𝓕.TT[X]) : Prop := ∀ χ y Fs, 𝓕.Appr χ y Fs → ∃ P : ℕ → (DworkFamily.St.Ql B.p)[X],
  (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.EulTw B w (Fs n) η (P n)) ∧ ArtinGalois.Fam.PolynomialTendsto P (H.map y)
structure IsFam {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ) {S : Setting B.p}
    {k : PadicCoefficientRing₂ B.p} {m : ℕ} (e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (X : Fam S k m) where
  eT : X.T ≃+* 𝓕.TT
  alg : ∀ s, eT (algebraMap _ _ s) = algebraMap _ _ (e s)
  eW : X.TW ≃+* 𝓕.HeckeRingScalarExtension
  algW : ∀ t, eW (algebraMap _ _ t) = 𝓕.toW (eT t)
  H : ∀ v w, (∀ n, Lies (v n).ideal (w n)) → Off D w → (X.H (Place.ofSeq B.p v)).map eT.toRingHom = 𝓕.FamilyHeckePolynomial w
  lev : ∀ w, w ∈ X.lev ↔ Tame w ∧ w ∈ FamilyThroughAnchor.SR D
  ram : ∀ w, w ∈ X.ram ↔ w ∈ X.lev ∧ ∃ g ∈ S.K, ∃ (v : QPlace) (w₀ : RamanujanSelberg.Pl D.K), w = g • Place.ofQ B.p v ∧ Lies v.ideal w₀ ∧
    ¬ ArtinGalois.Fam.UnrAt w₀ φ
section
variable {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ} {S : Setting B.p} {k : PadicCoefficientRing₂ B.p} {m : ℕ}
  {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {X : Fam S k m} (l : IsFam 𝓕 e X) {A : F0 D} (a : Axis A 𝓕)
def OnAxis (ρ : Det S.GK (ZMod B.p) X.T) : Prop :=
  ∀ g : S.GK, (ρ.poly g).map (a.α.comp l.eT.toRingHom) = (A.InducedAxisMatrix c (toAbsoluteGalois B.p g)).charpolyRev
def IsAx {ρ : Det S.GK (ZMod B.p) X.T} (x : AxOn S X ρ) : Prop := ∃ (hd : S.d = A.dW) (eI : WeightAlgebra k S.d ≃+* A.AxisIwasawaAlgebra c),
  IsCoord c k (fun y => (Multiplicative.ofAdd fun i => y.toAdd (Fin.cast hd.symm i) : A.Wax)) eI ∧
    (∀ t, eI (x.ax t) = a.α (l.eT t)) ∧
    ∀ g ∈ S.K, S.rot g = 0 → (x.ψ 0 g : k.O).1 = (A.psiIntegral c (toAbsoluteGalois B.p g)).1
end
def IsFam.BCs {D D' : Datum B} {c : Coef B} {𝔊 : Loci D c} {𝔊' : Loci D' c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}
    {𝓕 : FamilyThroughAnchor 𝔊 φ} {𝓕' : FamilyThroughAnchor 𝔊' φ'} {S S' : Setting B.p} {k : PadicCoefficientRing₂ B.p} {m m' : ℕ} {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c}
    {e' : WeightAlgebra k m' ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c} {X : Fam S k m} {X' : Fam S' k m'} (l : IsFam 𝓕 e X) (l' : IsFam 𝓕' e' X')
    (s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c →+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (sW : ArtinGalois.Fam.SrW D' c →+* ArtinGalois.Fam.SrW D c) (b : X'.T →+* X.T) (bW : X'.TW →+* X.TW) :
    Prop := ArtinGalois.Fam.IsHeckeRootPowerMap 𝓕' 𝓕 s ((l.eT.toRingHom.comp b).comp l'.eT.symm.toRingHom) ∧
  WOv 𝓕' 𝓕 sW ((l.eW.toRingHom.comp bW).comp l'.eW.symm.toRingHom)
def IsFam.Pts {D D' : Datum B} {c : Coef B} {𝔊 : Loci D c} {𝔊' : Loci D' c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}
    {𝓕 : FamilyThroughAnchor 𝔊 φ} {𝓕' : FamilyThroughAnchor 𝔊' φ'} {S S' : Setting B.p} {k : PadicCoefficientRing₂ B.p} {m m' : ℕ} {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c}
    {e' : WeightAlgebra k m' ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c} {X : Fam S k m} {X' : Fam S' k m'} (l : IsFam 𝓕 e X) (l' : IsFam 𝓕' e' X')
    (b : X'.T →+* X.T) : Prop :=
  ArtinGalois.Fam.FixedComponentDescentParts.CarriesClassicalPointsToBaseChange 𝓕' 𝓕 ((l.eT.toRingHom.comp b).comp l'.eT.symm.toRingHom)
structure Pt (Δ : FamilySystemData B) where
  D : Datum B
  A : F0 D
  gr : BelongsToGroundField Δ A
  c : Coef B
  𝔊 : Loci D c
  φ : RamanujanSelberg.G D.K D.N → ℂ
  seed : ArtinGalois.Fam.Seed A c φ
  𝓕 : FamilyThroughAnchor 𝔊 φ
  a : Axis A 𝓕
  S : Setting B.p
  fits : Fits Δ A S
  k : PadicCoefficientRing₂ B.p
  hk : k.O = ArtinGalois.Fam.Oof B c.Ep
  m : ℕ
  bas : Bas D m
  e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c
  he : IsCoord c k bas.b e
  X : Fam S k m
  l : IsFam 𝓕 e X
structure Recip (Δ : FamilySystemData B) : Prop where
  ex : ∀ x : Pt Δ, ∃ ρ, DeterminantProperties x.X ρ ∧ OnAxis x.l x.a ρ
  bc : ∀ (x x' : Pt Δ) (f : x'.𝓕.TT →+* x.𝓕.TT), Ext x.S x'.S → IsLocalHom f →
    (∀ w' w, Off x'.D w' → Off x.D w → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.LiesOverWithResidueDegree (w' n) (w n) 1) → (x'.𝓕.FamilyHeckePolynomial w').map f = x.𝓕.FamilyHeckePolynomial w) →
    ∀ ρ ρ', IsRho x.X ρ → IsRho x'.X ρ' → ∀ (g' : x'.S.GK) (g : x.S.GK), (g : 𝔾 B.p) = g' →
      (ρ'.poly g').map (f.comp x'.l.eT.toRingHom) = (ρ.poly g).map x.l.eT.toRingHom

structure Sk (Δ : FamilySystemData B) (D₀ : Datum B) (I : Type) where
  D : I → Datum B
  A : ∀ i, F0 (D i)
  gr : ∀ i, BelongsToGroundField Δ (A i)
  all : ∀ F', ArtinGalois.Data.Ground Δ.d9.F Δ.d10.Ω F' → ∃ i, (D i).F = F'
  ov : ∀ i, Nonempty (DatumLiesOver D₀ (D i))
  coh : ∀ i i', ArtinGalois.Fam.Reach (D i).F (D i').F → Nonempty (DatumLiesOver (D i) (D i'))
  nn : ∀ i i' (L : DatumLiesOver (D i) (D i')),
    (D i').nn = (D i).nn.map (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion L.hF).toRingHom)
  not_split_in_extension : ∀ i a n P, Lies P ((D i).q a n) → ¬ DworkFamily.St.DecompositionGroupAt P ⊓ Gal (D i).F ≤ Gal (A i).TildeCompositumField
  φ : ∀ i, RamanujanSelberg.G (D i).K (D i).N → ℂ
  seed : ∀ i c, Big Δ c → ArtinGalois.Fam.Seed (A i) c (φ i)

set_option maxHeartbeats 800000 in
structure IsPadicFamilySystem (Δ : FamilySystemData B) (D₀ : Datum B) (𝓦 : FamilySystem B.p) extends Sk Δ D₀ 𝓦.I where
  fits : ∀ i, Fits Δ (A i) (𝓦.D i)
  bas : ∀ i, Bas (D i) (𝓦.m i)
  c : 𝓦.Kf → Coef B
  big : ∀ k, Big Δ (c k)
  exists_eq_of_big : ∀ c', Big Δ c' → ∃ k, c k = c'
  hk : ∀ k, (𝓦.cf k).O = ArtinGalois.Fam.Oof B (c k).Ep
  e : ∀ i k, WeightAlgebra (𝓦.cf k) (𝓦.m i) ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (D i) (c k)
  he : ∀ i k, IsCoord (c k) (𝓦.cf k) (bas i).b (e i k)
  𝔊 : ∀ i k, Loci (D i) (c k)
  𝓕 : ∀ i k, FamilyThroughAnchor (𝔊 i k) (φ i)
  a : ∀ i k, Axis (A i) (𝓕 i k)
  l₀ : ∀ i k, IsFam (𝓕 i k) (e i k) (𝓦.Y i k)
  lk : ∀ i k (j : 𝓦.J i k), Σ L : LevelFamily (D i) (c k), IsFam L.𝓕 (e i k) (𝓦.X i k j)
  levelFamilyMap_seed : ∀ i k, ∃ u, lk i k (𝓦.seed i k) =
    ⟨⟨(D i).S0, subset_rfl, (D i).qS, (D i).nn, (D i).hnn, φ i, 𝔊 i k, 𝓕 i k, u⟩, l₀ i k⟩
  levelFamilyMap_exhaustive : ∀ i k (L : LevelFamily (D i) (c k)), ∃ j, (lk i k j).1.S = L.S ∧ (lk i k j).1.nn = L.nn ∧ (lk i k j).1.φ = L.φ
  rho : ∀ i k, IsRho (𝓦.Y i k) (𝓦.ρ i k)
  ax : ∀ i k, IsAx (l₀ i k) (a i k) (𝓦.ax i k)
  L : ∀ {i' i}, 𝓦.le i' i → DatumLiesOver (D i) (D i')
  le : ∀ i' i, Nonempty (DatumLiesOver (D i) (D i')) → 𝓦.le i' i
  sm : ∀ {i' i} (h : 𝓦.le i' i) k s, e i k (𝓦.sm h k s) = (L h).sm (c k) (e i' k s)
  isBC : ∀ {i' i} (h : 𝓦.le i' i) k j β, 𝓦.isBC h k j β ↔
    (lk i k j).2.BCs (l₀ i' k) ((L h).sm (c k)) (smW (L h) (c k)) β.b β.bW ∧ (lk i k j).2.Pts (l₀ i' k) β.b
  eul : ∀ i k j z η H, 𝓦.eul i k j z η H ↔ ∀ g ∈ (𝓦.D i).K, ∀ (v : QPlace) (w₀ : RamanujanSelberg.Pl (D i).K) (η' : Gal (D i).K →* ℂˣ),
    z = g • Place.ofQ B.p v → Lies v.ideal w₀ → (∀ (x : (𝓦.D i).GK) hx, B.iC (η x : (𝓦.cf k).O).1 = η' ⟨toAbsoluteGalois B.p x, hx⟩) →
    Interp (lk i k j).1.𝓕 w₀ η' (H.map (lk i k j).2.eT.toRingHom)
  bc : ∀ {i' i} (h : 𝓦.le i' i) k, ArtinGalois.Fam.IsFamilyBaseChangeMap (𝓕 i' k) (𝓕 i k) (L h)
    (((l₀ i k).eT.toRingHom.comp (𝓦.bc h k).b).comp (l₀ i' k).eT.symm.toRingHom)
  bcW : ∀ {i' i} (h : 𝓦.le i' i) k, (l₀ i k).BCs (l₀ i' k) ((L h).sm (c k)) (smW (L h) (c k)) (𝓦.bc h k).b (𝓦.bc h k).bW
  enl : ∀ i k k' (h : (𝓦.cf k).O ≤ (𝓦.cf k').O),
    (∀ s : WeightAlgebra (𝓦.cf k) (𝓦.m i), 𝓦.enl i h (algebraMap _ _ s) =
      algebraMap (WeightAlgebra (𝓦.cf k') (𝓦.m i)) _ (MvPowerSeries.map (Subring.inclusion h) s)) ∧
    (∀ w ∉ (𝓦.D i).pR, ((𝓦.Y i k).H w).map (𝓦.enl i h) = (𝓦.Y i k').H w) ∧
    ∀ x', (𝓕 i k').LiesOverAnchor x' → (𝓕 i k).LiesOverAnchor (((x'.comp (l₀ i k').eT.toRingHom).comp (𝓦.enl i h)).comp (l₀ i k).eT.symm.toRingHom)

structure FIn : Prop where
  up : ArtinGalois.Fam.Up
  ins : ArtinGalois.Fam.AutomorphicInputs
  coefficientRingProperties₂ : ArtinGalois.Fam.CoefficientRingProperties
  weightRingProperties₂ : ArtinGalois.Fam.WeightRingProperties
  familyThroughAnchorTheorems₂ : ArtinGalois.Fam.FamilyThroughAnchorTheorems
  apiRec : ArtinGalois.Fam.ApiRec
  f0 : ArtinGalois.Fam.F0_join
  f80 : ArtinGalois.Fam.UltrapowerFamilyRingProperties
  f91 : ArtinGalois.Fam.FamilyBaseChangeTheorem
  familyChangeOfDatum₂ : ArtinGalois.Fam.FamilyChangeOfDatum
  familyGermAtOrigin₂ : ArtinGalois.Fam.FamilyGermAtOrigin
  axisWeightMapUnique₂ : ArtinGalois.Fam.AxisWeightMapUnique
  familyAxis : ArtinGalois.Fam.FamilyAxisTheorem
  axisCharacterTheorem₂ : ArtinGalois.Fam.AxisCharacterTheorem
  seed : ArtinGalois.Fam.SeedIsBaseChange
  fixedComponentBasic : ArtinGalois.Fam.CyclicGeneratorAction
  fixedComponentFirstClause : ArtinGalois.Fam.ComponentAnchorEtale
  fixedComponentCyclicDescentHolds : ArtinGalois.Fam.FixedComponentCyclicDescent
  familyComparison₂ : ArtinGalois.Fam.FamilyComparisonProposition
  fixedComponentDescentBaseChangeHolds : ArtinGalois.Fam.FixedComponentDescentBaseChange
def SetEx (Δ : FamilySystemData B) : Prop := ∀ (D : Datum B) (A : F0 D), BelongsToGroundField Δ A → ∃ S, Fits Δ A S
def K_sk : Prop := FIn → ∀ (B : Base) (Δ : FamilySystemData B) (D₀ : Datum B) (A₀ : F0 D₀), BelongsToGroundField Δ A₀ → D₀.F = Δ.d9.F →
  ∃ I, Nonempty (Sk Δ D₀ I)
def K_ext : Prop := ∀ (B : Base) (Δ : FamilySystemData B) (D D' : Datum B) (A : F0 D) (A' : F0 D') S S', BelongsToGroundField Δ A → BelongsToGroundField Δ A' → D.F ≤ D'.F →
  Fits Δ A S → Fits Δ A' S' → Ext S S'
def K_coord : Prop := FIn → ∀ B : Base, (∀ c : Coef B, ∃ k : PadicCoefficientRing₂ B.p, k.O = ArtinGalois.Fam.Oof B c.Ep) ∧
  (∀ D : Datum B, ∃ m, Nonempty (Bas D m)) ∧
  (∀ (c : Coef B) (k : PadicCoefficientRing₂ B.p), k.O = ArtinGalois.Fam.Oof B c.Ep → ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (m : ℕ)
    (b : PadicIntPower B.p m ≃ₜ* G), (∃! θ : PadicIntPower B.p m →* (WeightAlgebra k m)ˣ, IsUniv θ) ∧ ∃ e, IsCoord c k b e) ∧
  ∀ (Δ : FamilySystemData B) (c : Coef B) (T : Finset (PadicAlgCl B.p)), ∃ c', Big Δ c' ∧ c.Ep ≤ c'.Ep ∧ ∀ x ∈ T, x ∈ c'.Ep
def K_fam : Prop := FIn → SIn → ∀ (B : Base) (Δ : FamilySystemData B) (D : Datum B) (A : F0 D) (S : Setting B.p), BelongsToGroundField Δ A → Fits Δ A S →
  ∀ (c : Coef B) (L : LevelFamily D c) (k : PadicCoefficientRing₂ B.p) (m : ℕ) (b : Bas D m) (e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c),
    k.O = ArtinGalois.Fam.Oof B c.Ep → IsCoord c k b.b e → ∃ X : Fam S k m, Nonempty (IsFam L.𝓕 e X)
def K_ax : Prop := FIn → SIn → ConjugateFrobeniusLemma → K_coord → ∀ (B : Base) (Δ : FamilySystemData B) (x : Pt Δ) ρ, OnAxis x.l x.a ρ →
  ∃ y : AxOn x.S x.X ρ, IsAx x.l x.a y
def CoefficientEnlargement : Prop := FIn → ∀ (B : Base) (D : Datum B) (A : F0 D) (c c' : Coef B) (h : c.Ep ≤ c'.Ep) φ (𝔊 : Loci D c)
  (𝔊' : Loci D c') (𝓕 : FamilyThroughAnchor 𝔊 φ) (𝓕' : FamilyThroughAnchor 𝔊' φ), ArtinGalois.Fam.Seed A c φ → ArtinGalois.Fam.Seed A c' φ →
  ∃ f : 𝓕.TT →+* 𝓕'.TT, (∀ s, f (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) _ s) =
      algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c') _ (Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc h) s)) ∧
    (∀ w, Off D w → (𝓕.FamilyHeckePolynomial w).map f = 𝓕'.FamilyHeckePolynomial w) ∧ ∀ x', 𝓕'.LiesOverAnchor x' → 𝓕.LiesOverAnchor (x'.comp f)
def FamilyBaseChangeExistsUnique : Prop := FIn → ∀ (B : Base) (Δ : FamilySystemData B) (D D' : Datum B) (A : F0 D) (A' : F0 D') (L : DatumLiesOver D D') (c : Coef B) φ φ'
  (𝔊 : Loci D c) (𝔊' : Loci D' c) (𝓕 : FamilyThroughAnchor 𝔊 φ) (𝓕' : FamilyThroughAnchor 𝔊' φ'), BelongsToGroundField Δ A → BelongsToGroundField Δ A' → ArtinGalois.Fam.Seed A c φ → ArtinGalois.Fam.Seed A' c φ' →
  ∃ t₀, ArtinGalois.Fam.IsFamilyBaseChangeMap 𝓕' 𝓕 L t₀ ∧ ∀ t : 𝓕'.TT →+* 𝓕.TT, (∀ s, t (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) _ s) = t₀ (algebraMap _ _ s)) →
    ∀ Z : Set (RamanujanSelberg.Pl D.K), Z.Finite → (∀ w' w, w ∉ Z → ArtinGalois.Fam.PlaceLiesAbove w' w → (𝓕'.FamilyHeckePolynomial fun _ => w').map t = (𝓕'.FamilyHeckePolynomial fun _ => w').map t₀) →
    t = t₀
def FamilySystemExists : Prop := FIn → SIn → K_sk → K_ext → K_coord → K_fam → K_ax → ConjugateFrobeniusLemma → CoefficientEnlargement → FamilyBaseChangeExistsUnique →
  ∀ (B : Base) (Δ : FamilySystemData B) (D₀ : Datum B) (A₀ : F0 D₀), BelongsToGroundField Δ A₀ → D₀.F = Δ.d9.F → SetEx Δ → Recip Δ →
    ∃ 𝓦 : FamilySystem B.p, Nonempty (IsPadicFamilySystem Δ D₀ 𝓦)
section laws
variable {p : ℕ} [Fact p.Prime] (𝓦 : FamilySystem p)
def FamilySystemLaws.lev : Prop := ∀ i k, (𝓦.Y i k).lev = ∅
def FamilySystemLaws.r01 : Prop := ∀ i k, DeterminantProperties (𝓦.Y i k) (𝓦.ρ i k)
def FamilySystemLaws.et : Prop := ∀ i k, Algebra.IsEtaleAt (WeightAlgebra (𝓦.cf k) (𝓦.m i)) (𝓦.ax i k).seed
def FamilySystemLaws.und : Prop := ∀ i k, ∃ J : Set (Fin (𝓦.m i)), (𝓦.ax i k).P.comap (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _) =
    (maximalIdeal (𝓦.cf k).O).map MvPowerSeries.C ⊔ Ideal.span (MvPowerSeries.X '' J)
def FamilySystemLaws.ext : Prop := ∀ {i' i}, 𝓦.le i' i → Ext (𝓦.D i) (𝓦.D i')
def FamilySystemLaws.cyc : Prop := ∀ i n (C : Cyc (𝓦.D i).F (p ^ n)), ∃ i', 𝓦.le i' i ∧ C.Cuts (𝓦.D i').F
def FamilySystemLaws.deg : Prop := ∀ i w, Tame w → ∀ n, 0 < n → ∃ i', 𝓦.le i' i ∧ IsGaloisExt (𝓦.D i).F.toSubgroup (𝓦.D i').F ∧
    n * w.resDeg (𝓦.D i).F.toSubgroup ∣ w.resDeg (𝓦.D i').F.toSubgroup
def FamilySystemLaws.bc : Prop := ∀ {i' i} (h : 𝓦.le i' i) k, 𝓦.isBC h k _ (𝓦.bc h k)
def FamilySystemLaws.smoothnessLaw : Prop := ∀ {i' i} (h : 𝓦.le i' i) k (θ' : PadicIntPower p (𝓦.m i') →* (WeightAlgebra (𝓦.cf k) (𝓦.m i'))ˣ) (θ : PadicIntPower p (𝓦.m i) →* (WeightAlgebra (𝓦.cf k) (𝓦.m i))ˣ),
    IsUniv θ' → IsUniv θ → ∃ n : ℕ, ∀ x, ∃ y, 𝓦.sm h k (θ' y) = θ (x ^ p ^ n)
def FamilySystemLaws.rho : Prop := ∀ {i' i} (h : 𝓦.le i' i) k (g' : (𝓦.D i').GK) (g : (𝓦.D i).GK), (g : 𝔾 p) = g' →
    ((𝓦.ρ i' k).poly g').map (𝓦.bc h k).b = (𝓦.ρ i k).poly g
def FamilySystemLaws.enl : Prop := ∀ i k k' (h : (𝓦.cf k).O ≤ (𝓦.cf k').O), Function.Injective (𝓦.enl i h) ∧
    (∀ s : WeightAlgebra (𝓦.cf k) (𝓦.m i), 𝓦.enl i h (algebraMap _ _ s) = algebraMap (WeightAlgebra (𝓦.cf k') (𝓦.m i)) _ (MvPowerSeries.map (Subring.inclusion h) s)) ∧
    (∀ w, Tame w → ((𝓦.Y i k).H w).map (𝓦.enl i h) = (𝓦.Y i k').H w) ∧
    (∀ g, ((𝓦.ρ i k).poly g).map (𝓦.enl i h) = (𝓦.ρ i k').poly g) ∧
    ∀ t, (𝓦.ax i k').ax (𝓦.enl i h t) = MvPowerSeries.map (Subring.inclusion h) ((𝓦.ax i k).ax t)
def FamilySystemLaws.f12 : Prop := ∀ {i' i} (h : 𝓦.le i' i) n (C : Cyc (𝓦.D i).F (p ^ n)), C.Cuts (𝓦.D i').F → (∀ v ∈ pPlaces p, C.Split v) →
    (∀ v, ¬ C.Unr v → v.Split (𝓦.D i).F (𝓦.D i).K1) →
    ∀ τ : (𝓦.D i).GK, C.π ⟨τ, (𝓦.D i).K_le_F τ.2⟩ = .ofAdd 1 → ∀ k₀, ∃ k, (𝓦.cf k₀).O ≤ (𝓦.cf k).O ∧
      Nat.card (Multiplicative (ZMod (p ^ n)) →* (𝓦.cf k).Oˣ) = p ^ n ∧ ∃ γ, IsGam (𝓦.bc h k) (p ^ n) τ γ ∧
      (∀ (Q : Ideal (𝓦.Y i' k).T) [Q.IsPrime], Q.comap (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) _) = RingHom.ker (𝓦.sm h k) →
        Q ≤ (𝓦.ax i k).P.comap (𝓦.bc h k).b → Algebra.IsEtaleAt (WeightAlgebra (𝓦.cf k) (𝓦.m i')) Q) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (σ : WeightAlgebra (𝓦.cf k) (𝓦.m i) →+* L) (y : (𝓦.Y i' k).T →+* L),
        Function.Injective σ → (∀ s, y (algebraMap _ _ s) = σ (𝓦.sm h k s)) → (∀ a, y (γ a) = y a) →
        RingHom.ker y ≤ (𝓦.ax i k).P.comap (𝓦.bc h k).b → ∃ j β ι, 𝓦.Descends h k C σ y j β ι
def FamilySystemLaws.basicFamilyLaws : Prop := ∀ i k₀ u, Tame u → ∃ (P : (WeightAlgebra (𝓦.cf k₀) (𝓦.m i))[X]) (t : Place p × ℕ →₀ ℤ), P.Monic ∧
    (∀ x ∈ t.support, Tame x.1 ∧ x.1 ∉ u.prime (𝓦.D i).F) ∧ aeval ((𝓦.Y i k₀).op t) P = 0 ∧
    aeval ((𝓦.Y i k₀).op t) (derivative P) ≠ 0 ∧
    ∀ k (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) (L : Type) [Field L] (ι₀ : (𝓦.Y i k).T →+* L) j (ι : (𝓦.X i k j).T →+* L),
      (𝓦.X i k j).ram = ∅ → (∀ x ∈ t.support, x.1 ∉ (𝓦.X i k j).lev) → Function.Injective ι₀ → Function.Injective ι →
      ι.comp (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _) = ι₀.comp (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _) →
      P.eval₂ (ι₀.comp ((algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _).comp (MvPowerSeries.map (Subring.inclusion hk)))) (ι ((𝓦.X i k j).op t)) = 0 ∧
      (ι ((𝓦.X i k j).op t) = ι₀ ((𝓦.Y i k).op t) → ∀ i' (h : 𝓦.le i' i) β, 𝓦.isBC h k j β →
        ι.comp β.b = ι₀.comp (𝓦.bc h k).b)
end laws
def AllR (P : ∀ (p : ℕ) [Fact p.Prime], FamilySystem p → Prop) : Prop := FIn → SIn → K_ext → K_coord → FamilyBaseChangeExistsUnique →
  ∀ (B : Base) (Δ : FamilySystemData B), Recip Δ → ∀ D₀ (𝓦 : FamilySystem B.p), IsPadicFamilySystem Δ D₀ 𝓦 → P B.p 𝓦
def K_l1 : Prop := AllR fun _ _ 𝓦 => FamilySystemLaws.lev 𝓦 ∧ FamilySystemLaws.r01 𝓦 ∧ FamilySystemLaws.ext 𝓦 ∧ FamilySystemLaws.bc 𝓦 ∧ FamilySystemLaws.rho 𝓦
def K_l2 : Prop := AllR fun _ _ 𝓦 => FamilySystemLaws.et 𝓦 ∧ FamilySystemLaws.und 𝓦 ∧ FamilySystemLaws.smoothnessLaw 𝓦
def K_l3 : Prop := AllR fun _ _ 𝓦 => FamilySystemLaws.cyc 𝓦 ∧ FamilySystemLaws.deg 𝓦
def K_l4 : Prop := AllR fun _ _ 𝓦 => FamilySystemLaws.et 𝓦 → FamilySystemLaws.enl 𝓦
def K_l5 : Prop := AllR fun _ _ 𝓦 => FamilySystemLaws.enl 𝓦 → FamilySystemLaws.f12 𝓦
def K_l6 : Prop := AllR fun _ _ 𝓦 => FamilySystemLaws.enl 𝓦 → FamilySystemLaws.basicFamilyLaws 𝓦
def Fixed {Δ : FamilySystemData B} (x : Pt Δ) : Prop := ∀ ρ, IsRho x.X ρ → ∀ w, Tame w → ∀ g : x.S.GK, w.IsFrob x.S.K g →
  ∀ (L : Type) [Field L] [IsAlgClosed L] (y : x.X.T →+* L), Function.Injective y →
  ∃ α β : ZMod B.p → L, (x.X.H w).map y = ∏ l, (1 - C (α l) * Polynomial.X) ∧
    (ρ.poly g).map y = ∏ l, (1 - C (β l) * Polynomial.X) ∧
    ∀ l, α l ^ x.S.K1.toSubgroup.relIndex (w.D ⊓ x.S.K) = β l ^ x.S.K1.toSubgroup.relIndex (w.D ⊓ x.S.K)
def K_out : Prop := FIn → SIn → K_ext → FamilyBaseChangeExistsUnique → ∀ (B : Base) (Δ : FamilySystemData B), Recip Δ → ∀ x : Pt Δ, Big Δ x.c →
  x.D.F = Δ.d9.F → ∀ 𝓦 : FamilySystem B.p, IsPadicFamilySystem Δ x.D 𝓦 → 𝓦.Match → Fixed x
def Five (Δ : FamilySystemData B) : Prop := ∀ D₀ (𝓦 : FamilySystem B.p), IsPadicFamilySystem Δ D₀ 𝓦 → 𝓦.Laws → 𝓦.Cong ∧ ∀ 𝔰 : CyclicExtensionSetting 𝓦, 𝔰.Step1 → 𝔰.Down
def K_top : Prop := FIn → SIn → R0_2 → ConjugateFrobeniusLemma → K_sk → K_ext → K_coord → K_fam → K_ax → CoefficientEnlargement → FamilyBaseChangeExistsUnique → FamilySystemExists →
  K_l1 → K_l2 → K_l3 → K_l4 → K_l5 → K_l6 → K_out → ∀ (B : Base) (Δ : FamilySystemData B), SetEx Δ → Recip Δ → Five Δ →
  ∀ x : Pt Δ, Big Δ x.c → x.D.F = Δ.d9.F → Fixed x
end ArtinGalois.ReciprocityTheoremAssembly
