import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LevelTowers
import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.AdmissibleLoci
import Gln.ArtinConjecture.GaloisFields.Statements.Families.AuxiliaryOperators
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGalois.ZZ
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J}
structure FitsZ (B : Base J.p) : Prop where
  ι : ∀ a : PadicAlgCl J.p, B.ι (J.iC a) = a
  E : B.E.toSubgroup = J.E.fixingSubgroup
def IsOf (π : Form) {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∃ pos cusp odd sph k inf, π = ⟨K, ⟨n, pos, φ, cusp⟩, 0, odd, sph, k, inf⟩
structure IsFakeZ {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {B : Base J.p} {L : LimitField J.p} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (X : Family B L 𝓕.HeckeRingScalarExtension) : Prop where
  pts : X.pts = {y | 𝓕.ClW y}
  rank : X.N = J.p
  forms : ∀ y ∈ X.pts, ∃ χ x Fs, 𝓕.Ext x y ∧ 𝓕.Appr χ x Fs ∧ ∀ᶠ m in NatHyperfilter, IsOf (X.π y m) (Fs m)
  old : ∀ y χ x φ, 𝓕.Cl χ x → 𝓕.Ext x y → ArtinGalois.Fam.IsOldFormLimitPoint χ (x.comp 𝓕.πT) φ →
    ∃ π : Form, IsOf π φ ∧ ∀ᶠ m in NatHyperfilter, π.IsConj 1 (X.π y m)
  level : ∀ (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), (∀ m, (v m).ideal.under _ = (w m).asIdeal) →
    (Place.ofSeq J.p v ∉ X.S₀ ↔ ArtinGalois.Fam.Off D w) ∧
    (ArtinGalois.Fam.Off D w → X.H (Place.ofSeq J.p v) = (𝓕.FamilyHeckePolynomial w).map 𝓕.toW)
def CoefficientSubring (c : Coef J) : Subring ℂ_[J.p] := (ArtinGalois.Fam.Oof J c.Ep).map (algebraMap (PadicAlgCl J.p) ℂ_[J.p])
def IsMixedPlaceSet (D : Datum J) (Mx : Set QPlace) : Prop :=
  ∀ v ∈ Mx, v.char = J.p ∧ ∀ u : RamanujanSelberg.Pl D.F, v.ideal.under _ = u.asIdeal → u ∉ D.P ∧ ¬ D.nn ≤ u.asIdeal
structure WeightsAndLatticeBasis (B : Base J.p) (c : Coef J) (W0 : BasicWeightData D) where
  k : (D.K →+* ℂ) → Fin D.N → ℤ
  nd : ℕ
  b : Module.Basis (Fin nd) c.O (ArtinGalois.Fam.DescendedBasicLattice c W0)
  V : FiniteAdelicGeneralLinear₂ D.K D.N → Matrix (Fin nd) (Fin nd) ℂ_[J.p]
  lat : IsLat B.ι k (CoefficientSubring c) V
  act : ∀ g : FiniteAdelicGeneralLinear₂ D.K D.N, ∀ i, ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) (ArtinGalois.Fam.pPart D g) (b i : ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0)) =
    ∑ j, Classical.epsilon (fun a : PadicAlgCl J.p => (a : ℂ_[J.p]) = V g j i) • (b j : ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0))
  wts : ∀ n (χ : Arith D) φ π, ArtinGalois.Fam.IsForm n χ φ → (∀ τ, χ.m τ = 0) → IsOf π φ → HasWeights₂ π D.K k
def CommensurableTensorLatticeExists : Prop := ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : Datum J) (c : Coef J) (W0 : BasicWeightData D), FitsZ B → ∃ Λ : WeightsAndLatticeBasis B c W0,
  ∀ (F : Flip B) res, IsRes B.ι res → D.K.fixingSubgroup ≤ F.k → ∃ (l : LocDat J.p) (h : l.N = D.N) (g : Fin l.n → GQ)
    (nd e : ℕ) (V : FiniteAdelicGeneralLinear₂ D.K D.N → Matrix (Fin nd) (Fin nd) ℂ_[J.p]) (M : Matrix (Fin Λ.nd) (Fin nd) ℂ_[J.p])
    (M' : Matrix (Fin nd) (Fin Λ.nd) ℂ_[J.p]), IsLat B.ι Λ.k (CoefficientSubring c) V ∧ IsLoc F res D.K l (h ▸ Λ.k) (CoefficientSubring c) (h ▸ V) g ∧
    (∀ i j, M i j ∈ CoefficientSubring c ∧ M' j i ∈ CoefficientSubring c) ∧ M * M' = (J.p : ℂ_[J.p]) ^ e • 1 ∧ M' * M = (J.p : ℂ_[J.p]) ^ e • 1 ∧
    ∀ u, Λ.V u * M = M * V u
def CommensurableLatticeOfLatticeExists : Prop := LatEx → CommensurableTensorLatticeExists
def complexGeometryAtModulus {B : Base J.p} {W0 : BasicWeightData D} (Λ : WeightsAndLatticeBasis B c W0) (rk : ℕ → ℕ) (star : Bool) (Mx S T : Set QPlace)
    (le : D.K.fixingSubgroup ≤ B.E) (odd : Odd D.N) (m : B.IsModulus star D.K.fixingSubgroup S T) (o : IsO (CoefficientSubring c)) :
    Geo B star Mx := ⟨D.K, le, D.N, odd, S, T, m, Λ.k, CoefficientSubring c, o, Λ.nd, Λ.V, Λ.lat, rk⟩
def TensoredComplexIsLevel : Prop := ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : Datum J) (c : Coef J) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
  (Λ : WeightsAndLatticeBasis B c W0) (n j : ℕ) star (Mx S T : Set QPlace) le odd m o, FitsZ B → D.SatisfiesStandingConditions → C.Spec2 W0 → IsMixedPlaceSet D Mx →
  (∀ v ∉ S, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w) →
  ∃ (Lv : Lev (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o)) (e : LevelWeightDiamondAlgebra D c n →+* Lv.R), Function.Surjective e ∧
    RingHom.ker e = aFree D c n j ∧
    (∀ (a : c.O) (b : CoefficientSubring c), (b : ℂ_[J.p]) = ((a : PadicAlgCl J.p) : ℂ_[J.p]) →
      e (algebraMap c.O (LevelWeightDiamondAlgebra D c n) a) = algebraMap (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o).O Lv.R b) ∧
    (∀ i, Lv.C.d i = (C.d n i).map e) ∧
    ∀ w ∉ auxiliaryObject₂ D.K S, ∀ k ≤ D.N, ∀ i, Lv.Tm w k i = (C.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w k)) i).map e
def TensoredLevelOfOperators : Prop := ArtinGalois.Fam.SpecFree → ArtinGalois.Fam.OpsIn2 → TensoredComplexIsLevel
def AllFake (P : ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : Datum J) (c : Coef J) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ),
    FamilyThroughAnchor 𝔊 φ0 → LimitField J.p → Prop) : Prop := ∀ J B D c 𝔊 φ0 𝓕 (L : LimitField J.p), FitsZ B →
  (∀ g, g ∈ L ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) → P J B D c 𝔊 φ0 𝓕 L
def FamF : Prop := AllFake fun _ B _ _ _ _ 𝓕 L => ∃ X : Family B L 𝓕.HeckeRingScalarExtension, IsFakeZ 𝓕 X
def FIn : Prop := ArtinGalois.Fam.Up ∧ ArtinGalois.Fam.AutomorphicInputs ∧ ArtinGalois.Fam.CoefficientRingProperties ∧ ArtinGalois.Fam.WeightRingProperties ∧ ArtinGalois.Fam.FamilyThroughAnchorTheorems ∧ ArtinGalois.Fam.UltrapowerFamilyRingProperties ∧ ArtinGalois.Fam.ScalarOperatorValueTheorem ∧
  ArtinGalois.Fam.CentralCharacterStatement ∧ ArtinGalois.Fam.SpecializedCohomologyLowDegrees
def FamFN : Prop := FIn → LocWell → AvatarLocalAgreement → FamF
end ArtinGalois.ZZ
