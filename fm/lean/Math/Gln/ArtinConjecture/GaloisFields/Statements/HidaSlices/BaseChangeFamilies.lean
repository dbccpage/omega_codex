import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheoremFamilies
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice Seed IsLimField CanP Lies PadicComplexUltrapower)
open DworkFamily.St (Fld Gal AbsGaloisRat cyc)
open ArtinGalois.ZW (Fits Reached RootsPow IsOf IsBase IsBaseChangeFamily)
open scoped Classical
noncomputable section
namespace ArtinGalois.ZX

def AllSl (P : ∀ [CanP] (J : ArtinGalois.Fam.Base) (D : Datum J) (c : Coef J) (A : F0 D) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ)
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) (a : Axis A 𝓕) (b : FiniteOrderDiamondBase D c), Slice a b → ArtinSoluble.Z.Base J.p → Prop) : Prop :=
  ∀ [CanP] J D c A 𝔊 φ0 𝓕 a b Sl Bz, Seed A c φ0 → cyc J.p ≤ D.K → (∃ Ω, A.IsDisjointTotallyRealField Ω) → D.N = J.p → Fits Bz →
    P J D c A 𝔊 φ0 𝓕 a b Sl Bz

section inst
variable [CanP] {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}
def InvolK (D : Datum J) (g : 𝔾 J.p) : Prop :=
  toAbsoluteGalois J.p g ∈ Gal D.F ∧ toAbsoluteGalois J.p g ∉ Gal J.E ∧ (J.p : ℤ_[J.p]) ∣ eps J.p g + 1 ∧ g * g ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D ∧
    ∀ h ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D, g * h * g⁻¹ ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D
def Invol (R : Reached D A) (g : 𝔾 J.p) : Prop := InvolK D g ∧ (∀ h ∈ R.L, g * h * g⁻¹ ∈ R.L) ∧ g * g ∈ R.L

structure PolarisedSliceFamilyTower (Bz : ArtinSoluble.Z.Base J.p) (Sl : Slice a b) where
  X0 : Family Bz (LimitField.ofField J.p D.K) Sl.Λ
  base : IsBase Sl X0
  fam : ∀ R : Reached D A, Family Bz R.L Sl.Λ
  isBaseChangeFamily_fam : ∀ R, IsBaseChangeFamily X0 R (fam R)
  polarised0 : ∀ g, InvolK D g → X0.Polarised g
  polarised : ∀ R g, Invol R g → (fam R).Polarised g

def PolarisedSliceFamilyTower.HasMeas {Bz : ArtinSoluble.Z.Base J.p} {Sl : Slice a b} (T : PolarisedSliceFamilyTower Bz Sl) : Prop :=
  T.X0.HasMeasures ∧ ∀ R, (T.fam R).HasMeasures

end inst
section nodes
def ApprExC : Prop := AllSl fun _ _ _ _ _ _ 𝓕 _ _ _ _ => ∀ χ x, 𝓕.Cl χ x → ∃ Fs, 𝓕.Appr χ x Fs

def BaseChangeApproximantConvergence : Prop := AllSl fun J D _ _ _ _ 𝓕 _ _ _ Bz => ∀ χ x Fs, 𝓕.Appr χ x Fs →
  (∀ᶠ n in NatHyperfilter, ∃ π : Form, IsOf π (Fs n)) ∧ ∀ (π : ℕ → Form) (X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower J.p), 𝓕.Ext x X →
    (∀ᶠ n in NatHyperfilter, IsOf (π n) (Fs n)) →
    ∀ (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), Place.ofSeq J.p v ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D → (∀ n, Lies (v n).ideal (w n)) →
      (∀ᶠ n in NatHyperfilter, (π n).Unr (v n)) ∧
      ∀ i, HasLim (fun n => ((π n).H Bz.ι (v n)).coeff i) (X (𝓕.toW ((𝓕.FamilyHeckePolynomial w).coeff i)))

def BaseChangeBaseFamily : Prop := AllSl fun _ D _ _ _ _ _ _ _ Sl Bz => ∃ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X
def BaseChangeBaseFamilyOfHypotheses : Prop := ∀ [CanP], ArtinGalois.ZW.FiniteOrderPointsDense₂ → ArtinGalois.ZW.FiniteOrderPointsCountable → ArtinGalois.Fam.SliceCompleteLocal → ApprExC → BaseChangeApproximantConvergence → BaseChangeBaseFamily

def ApproximantBaseChangeIsForm : Prop := AllSl fun _ D _ A _ _ 𝓕 _ _ _ _ => ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ (R : Reached D A), ∀ᶠ n in NatHyperfilter, letI := R.inst n;
  ∀ φ' : RamanujanSelberg.G (R.F R.m n) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) φ' → ∀ π : Form, IsOf π (Fs n) →
    ∃ π' : Form, IsOf π' φ' ∧ π.IsBC π'

def BaseChangeOpenLocus : Prop := AllSl fun _ D _ A _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ R : Reached D A, ∃ d ∈ nonZeroDivisors Sl.Λ, ∀ x ∈ X.pts, x d ≠ 0 → ∀ᶠ m in NatHyperfilter,
    ∃ π' : Form, π'.G = Gal (R.F R.m m) ∧ (X.π x m).IsBC π'
def BaseChangeOpenOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.AxisOpenLocus → ArtinGalois.Fam.SliceCompleteLocal → ApproximantBaseChangeIsForm → BaseChangeOpenLocus

def UnramifiedEulerBaseChangeSatake : Prop := ArtinGalois.Fam.BaseChangeTowerProperties → ArtinGalois.ZZ.LocWell → ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (π π' : Form)
  [IsTotallyComplex π.K] (v : QPlace), ArtinGalois.Fam.Reach π.K π'.K → π.x = 0 → π'.x = 0 → ¬ ((p : AlgebraicIntegers₃) ∈ v.ideal) →
  π.IsBC π' → π.Unr v → π'.Unr v ∧ RootsPow (resDeg π'.G v / resDeg π.G v) (π.H ι v) (π'.H ι v)

def SliceBaseChangeFamilyExists : Prop := AllSl fun _ D _ A _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ R : Reached D A, ∃ Y : Family Bz R.L Sl.Λ, IsBaseChangeFamily X R Y
def SliceBaseChangeFamilyStatement : Prop := ∀ [CanP], BaseChangeOpenLocus → ArtinGalois.Fam.BaseChangeTowerProperties → ArtinGalois.ZZ.LocWell → UnramifiedEulerBaseChangeSatake → ArtinGalois.ZW.PowPolyN → BaseChangeApproximantConvergence → SliceBaseChangeFamilyExists

def PolarC : Prop := AllSl fun _ D _ A _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  (∀ g, InvolK D g → X.Polarised g) ∧ ∀ (R : Reached D A) (Y : Family Bz R.L Sl.Λ), IsBaseChangeFamily X R Y → ∀ g, Invol R g → Y.Polarised g
def PolarN : Prop := ∀ [CanP], ArtinGalois.Fam.FamilyAxisTheorem → ArtinGalois.Fam.BlockPolynomialsStatement → ArtinGalois.Fam.CentralCharacterStatement → ArtinGalois.Fam.FamilyPolarisationStatement → BaseChangeApproximantConvergence → ApproximantBaseChangeIsForm → PolarC

def BaseChangeSliceTower : Prop := AllSl fun _ _ _ _ _ _ _ _ _ Sl Bz => Nonempty (PolarisedSliceFamilyTower Bz Sl)
def BaseChangeSliceTowerReduction : Prop := ∀ [CanP], BaseChangeBaseFamily → SliceBaseChangeFamilyExists → PolarC → BaseChangeSliceTower

def FamiliesAreSliced : Prop := AllSl fun _ _ _ _ _ _ _ _ _ Sl Bz => ∀ T : PolarisedSliceFamilyTower Bz Sl, ArtinGalois.ZZ.Sliced T.X0 ∧ ∀ R, ArtinGalois.ZZ.Sliced (T.fam R)
def BaseChangeSliceMeasures : Prop := AllSl fun _ _ _ _ _ _ _ _ _ Sl Bz => ArtinGalois.Z.KatzOp Bz → ArtinSoluble.Z.OneFormMeasureTheorem Bz → ∀ T : PolarisedSliceFamilyTower Bz Sl, T.HasMeas
def BaseChangeSliceMeasuresReduction : Prop := ∀ [CanP], ArtinGalois.ZZ.ZetaMeasuresOfKatzTower → ArtinGalois.ZZ.KatzTypeScalarEndomorphism → ArtinGalois.ZZ.ScalarTowerHidaElementExists → ArtinGalois.ZZ.TwEx → ArtinGalois.ZZ.LamEx → ArtinGalois.ZZ.Dens → ArtinGalois.ZZ.LocWell →
  FamiliesAreSliced → BaseChangeSliceMeasures
def FiniteOrderDenseAll : Prop := ∀ [CanP], ArtinGalois.ZW.FiniteOrderDenseAll
def FiniteOrderCountableAll : Prop := ∀ [CanP], ArtinGalois.ZW.FiniteOrderCountableAll
def ReachK : Prop := ∀ [CanP], ArtinGalois.ZW.ReachK
end nodes
end ArtinGalois.ZX
