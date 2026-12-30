import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.GaloisProperties
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AuxiliaryFamilyStatement
import Gln.ArtinConjecture.SolubleLayers.Main.SliceLaws
noncomputable section
namespace ArtinSoluble.Main
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum)
open ArtinGalois.Fam (Coef Datum Lies)
open DworkFamily.St (Gal Ql)

instance (priority := low) trueLoci : ArtinGalois.Fam.CanP := ⟨fun _ D c 𝔊 => ∃ (W : ArtinGalois.Fam.BasicWeightData D) (C : ArtinGalois.Fam.Cx D c (ArtinGalois.Fam.RamifiedHeckeFunction D c W)),
  C.Spec2 W ∧ 𝔊 = C.loci⟩

structure Data (B : ArtinGalois.Fam.Base) where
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

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B}

variable (Δ c) in
structure Data.Large : Prop where
  ψ : ∀ (D : Datum B) (A : ArtinGalois.Fam.F0 D), ArtinGalois.Fam.DatumOf Δ.d11 D → ArtinGalois.Fam.ArisesFromData D Δ.d8 A → A.ValIn c
  K : ∀ τ : Qb →+* Ql B.p, ∀ x ∈ Δ.d9.K, τ x ∈ c.Ep

variable (Δ) in
structure Data.IsFlip {Bz : Z.Base B.p} (F : Z.Flip Bz) : Prop where
  k : ∀ g, g ∈ F.k ↔ g ∈ Gal Δ.d7.kk
  ne : ¬ ArtinGalois.Data.LieOverSamePlace Δ.d7.kk F.v.ideal Δ.d7.fv

open ArtinGalois.Fam in
structure FamilyTheorems : Prop where
  complexes : ∀ (B : ArtinGalois.Fam.Base) (D : Datum B) (c : Coef B), D.SatisfiesStandingConditions → ∃ 𝔊 : Loci D c, Canon 𝔊
  f0_join : F0_join
  f8_0 : UltrapowerFamilyRingProperties
  f8_1 : ScalarOperatorValueTheorem
  f8_2a : BlockPolynomialsStatement
  f8_2b : CentralCharacterStatement
  f8_2c : FamilyPolarisationStatement
  f9_1 : FamilyBaseChangeTheorem
  f9_2a : FamilyChangeOfDatum
  f9_2b : FamilyGermAtOrigin
  f10_0 : AxisWeightMapUnique
  f10_1 : FamilyAxisTheorem
  f10_2 : AxisGaloisImageOpen
  f10_3 : AxisOpenLocus
  f10_4 : AxisCharacterTheorem
  f11_1 : HidaFamilyLimitTheorem
  f11_slice : SliceBasicProperties
  f11_2a : SliceCompleteLocal
  f11_2b : SliceExistenceAndDensity
  f12_0 : CyclicGeneratorAction
  f12_1a : ComponentAnchorEtale
  cyclicDescentOfFixedComponent : FixedComponentCyclicDescent
  f13_0 : DescendedOldformExists
  f13_1 : SolubleDescentTheorem
  f1_1 : ToralCuspidalBaseChange
  f2_1 : FamilyThroughBasePointExists
  f2_2 : NonAbelianFiniteOrderPointTheorem
  f12_seed : SeedIsBaseChange
  f12_3 : FamilyComparisonProposition
  up : Up

variable (Δ c) in
structure Ground where
  D : Datum B
  datumOf : ArtinGalois.Fam.DatumOf Δ.d11 D
  A : ArtinGalois.Fam.F0 D
  initialFamilyOf : ArtinGalois.Fam.ArisesFromData D Δ.d8 A
  isOmega₂ : A.IsDisjointTotallyRealField Δ.d10.Ω
  𝔊 : ArtinGalois.Fam.Loci D c
  φ0 : RamanujanSelberg.G D.K D.N → ℂ
  seed : ArtinGalois.Fam.Seed A c φ0
  fam : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0
  axis : ArtinGalois.Fam.Axis A fam

namespace Ground
variable (G : Ground Δ c)

structure Fits (S : R.Setting B.p) : Prop where
  E : ∀ g, g ∈ S.E.E ↔ toAbsoluteGalois B.p g ∈ Gal B.E
  P : ∃ v : QPlace, v.ideal = Δ.d3.P ∧ S.E.v = Place.ofQ B.p v
  F : ∀ g, g ∈ S.F ↔ toAbsoluteGalois B.p g ∈ Gal G.D.F
  K : ∀ g, g ∈ S.K ↔ toAbsoluteGalois B.p g ∈ Gal G.D.K
  ω : ∀ g, (S.ω g : ℤ) = G.A.ω (toAbsoluteGalois B.p g)
  rot : ∀ g ∈ S.F, S.rot g = G.A.cc (toAbsoluteGalois B.p g)
  c_L : toAbsoluteGalois B.p S.c ∈ Gal Δ.d1.L
  R : ∀ v, Place.ofSeq B.p v ∈ S.R ↔ ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (G.D.q i n)
  d : S.d = G.A.dW
  ξ : ∀ g ∈ S.K, S.rot g = 0 → ∀ i, (S.ξ 0 g).toAdd i = G.A.a (toAbsoluteGalois B.p g) (Fin.cast d i)

structure IsPushedForwardFamily {Bz : Z.Base B.p} {S : R.Setting B.p} {Λ : Type} [CommRing Λ] (X : Z.Family Bz S.K Λ)
    (s : G.fam.HeckeRingScalarExtension →+* Λ) (Q : Set (Λ →+* Ultra ℂ_[B.p])) : Prop where
  rank : X.N = B.p
  level : X.S₀ = S.pR
  pts : ∀ x, x ∈ X.pts ↔ x ∈ Q ∧ G.fam.ClW (x.comp s)
  forms : ∀ x ∈ X.pts, ∃ χ y Fs, G.fam.Appr χ y Fs ∧ G.fam.Ext y (x.comp s) ∧ ∀ᶠ n in NatHyperfilter, (X.π x n).IsUnitaryFormOf (Fs n)
  H : ∀ v w, Place.ofSeq B.p v ∉ S.pR → (∀ n, Lies (v n).ideal (w n)) →
    X.H (Place.ofSeq B.p v) = (G.fam.FamilyHeckePolynomial w).map (s.comp G.fam.toW)

def Marks (q : Marked B.p) (w : ℕ → RamanujanSelberg.Pl G.D.K) (τ Φ : ∀ n, (LocalCorrespondence.lf (w n)).W) : Prop :=
  (∀ n, LocalCorrespondence.LF.deg (τ n) = 0 ∧ LocalCorrespondence.LF.deg (Φ n) = -1) ∧
  ∃ (v : ℕ → QPlace) (t f : ℕ → GQ),
    (∃ g ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D, g • q = ⟨Place.ofSeq B.p v, ofSeq B.p t, ofSeq B.p f⟩) ∧ ∀ᶠ n in NatHyperfilter,
    Lies (v n).ideal (w n) ∧ ∃ i : Qb →+* (LocalCorrespondence.lf (w n)).Kb, RegularReciprocity.St.Over (w n) i ∧
      (∀ u g, RegularReciprocity.St.IsWeilGroupImage i u g → g ∈ (v n).D) ∧ RegularReciprocity.St.IsWeilGroupImage i (τ n) (t n) ∧ RegularReciprocity.St.IsWeilGroupImage i (Φ n) (f n)

structure Model (Bz : Z.Base B.p) where
  base : Bz.Fits
  S : R.Setting B.p
  fits : G.Fits S
  X : Z.Family Bz S.K G.fam.HeckeRingScalarExtension
  fake : X.IsClassicalPointFamily G.fam
  level : X.S₀ = S.pR
  Y : R.Family S
  e : Y.𝕋 ≃+* G.fam.TT
  eW : Y.𝕋W ≃+* G.fam.HeckeRingScalarExtension
  eO : Y.O ≃+* c.O
  extendedEquiv_algebraMap : ∀ t, eW (algebraMap Y.𝕋 Y.𝕋W t) = G.fam.toW (e t)
  H : ∀ v w, Place.ofSeq B.p v ∉ S.pR → (∀ n, Lies (v n).ideal (w n)) →
    (Y.H (Place.ofSeq B.p v)).map e.toRingHom = G.fam.FamilyHeckePolynomial w
  H_smul : ∀ w, ∀ g ∈ S.K, Y.H (g • w) = Y.H w
  blocks : ∀ q : Marked B.p, q.w ∈ S.R → q.IsOver S.K → ∃ i w τ Φ, ArtinGalois.Fam.OvR G.D i w ∧ G.Marks q w τ Φ ∧
    G.fam.IsBlk w Φ ((Y.Hplus q).map e.toRingHom) ((Y.Hminus q).map e.toRingHom) ∧
    ∃ ar ε r δ, LocalCorrespondence.IsLocalLanglandsData ar ε r ∧ ArtinGalois.Fam.IsDiamondElement c ar i w τ δ ∧ e (Y.δ q) = algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) _ δ
  central : ∃ ζ, G.fam.IsCen ζ ∧ ∀ (g : S.GK) (g' : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D), g.1 = g'.1 → e (Y.central g) = ζ g'
  Θ : ∀ t T, Iwasawa.mapCoeff _ eW.toRingHom (Y.Θ t T) = X.meas t T (Z.eta S false le_rfl) (toCl _ T)
  toAxisHom : S.W →ₜ* G.A.Wax
  toWax_apply : ∀ x i, (toAxisHom x).toAdd (Fin.cast fits.d i) = x.toAdd i
  axis : ∀ t, Iwasawa.push c.O toAxisHom (Iwasawa.mapCoeff _ eO.toRingHom (Y.axis t)) = G.axis.α (e t)
  ψ : ∀ g ∈ S.kF, S.rot g = 0 → eO (Y.ψ 0 g) = G.A.psiIntegral c (toAbsoluteGalois B.p g)

variable {G} {Bz : Z.Base B.p} (M : G.Model Bz) {b : ArtinGalois.Fam.FiniteOrderDiamondBase G.D c} (Sl : ArtinGalois.Fam.Slice G.axis b)

def Model.IsTower (T : Z.Tower Bz M.S Sl.Λ) : Prop := G.IsPushedForwardFamily (T.fam _ (Z.reached_K M.S)) Sl.s {x | Sl.IsFiniteOrderSlicePoint x}

structure Model.Slice where
  X : R.Slice M.S
  e : Sl.Λ ≃+* X.Λ
  𝔓 : X.𝔓.comap e = Sl.P
  laws : SliceFamilyLaws X
  zeta : Z.Imports Bz X
  fake : G.IsPushedForwardFamily (zeta.fam _ (Z.reached_K M.S)) (e.toRingHom.comp Sl.s) {x | Sl.IsFiniteOrderSlicePoint (x.comp e.toRingHom)}
  classical : T.HasClassical (p := B.p) {x : X.Λ →+* T.UltrapowerIntegers B.p | ∃ y ∈ (zeta.fam _ (Z.reached_K M.S)).pts, ∀ a, y a = x a}
  sliceOf : X.Imports → ∃ s : R.SliceOf M.Y, ∀ a, s.f a = 0 ↔ Sl.s (M.eW a) = 0

def Model.Crystalline (P : Ideal AlgebraicIntegers₃) : Prop :=
  ∀ x (g : G.fam.TT →+* ArtinGalois.Fam.Germ G.D c), G.fam.LiesOverAnchor x → ArtinGalois.Fam.ToGerm x g →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra c.Ep A] [FiniteDimensional c.Ep A] (π : ArtinGalois.Fam.Germ G.D c →ₐ[c.Ep] A),
    Function.Surjective π → ∀ ρ, R.IsRho M.Y ρ → ∀ r : MatRep M.S.GK (ZMod B.p) A,
    ρ.map (π.toRingHom.comp (g.comp M.e.toRingHom)) = .of r → ∀ r' : GQ → GL (Fin B.p) A,
    (∀ s (h : ofAbsGaloisRat B.p s ∈ M.S.K) (i j : Fin B.p), (r' s).val i j = r ⟨_, h⟩ (i : ℕ) (j : ℕ)) →
    ArtinGalois.Loc.CrysAAt c.Ep A G.D.K P r'

structure Model.Reciprocity : Prop where
  imports : R.Imports M.Y
  r01 : R.Statement M.Y
  measures : M.X.HasMeasures

end Ground

variable (B) in
def weights : GQ → Finset ℤ := fun _ => (ArtinGalois.Data.stepWeights B.b B.κ).toFinset

variable (Δ) in
def MiddleAt : Prop := ∀ c : Coef B, Δ.Large c → ∀ G : Ground Δ c, G.D.F = Δ.d9.F → ∃ (Bz : Z.Base B.p) (M : G.Model Bz),
  R.Hecke M.Y ∧ R.HasRho M.Y ∧ R.FixedPrimes M.Y ∧ ∀ P, ArtinGalois.Data.Over B.p P → M.Crystalline P

def Cond := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6),
  I8 d7 → Prop

def Cond.spread : Cond := fun _ _ _ _ _ _ _ _ _ d8 => d8.Spread

def Middle (C : Cond) : Prop := ∀ (B : ArtinGalois.Fam.Base) (Δ : Data B), C _ _ _ _ _ _ _ _ Δ.d8 → MiddleAt Δ

end ArtinSoluble.Main
