import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.CharactersToralPlaces
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice Seed CanP Lies PadicComplexUltrapower)
open DworkFamily.St (Fld Gal AbsGaloisRat cyc)
open ArtinGalois.ZW (Fits Reached RootsPow IsOf IsBase IsBaseChangeFamily)
open ArtinGalois.ZX (InvolK Invol PolarisedSliceFamilyTower)
open scoped Classical
noncomputable section
namespace ArtinGalois.ZV
section concl
variable [CanP]
def AllSl (P : ∀ (J : ArtinGalois.Fam.Base) (D : Datum J) (c : Coef J) (A : F0 D) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ)
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) (a : Axis A 𝓕) (b : FiniteOrderDiamondBase D c), Slice a b → ArtinSoluble.Z.Base J.p → Prop) : Prop :=
  ∀ J D c A 𝔊 φ0 𝓕 a b Sl Bz, Seed A c φ0 → cyc J.p ≤ D.K → (∃ Ω, A.IsDisjointTotallyRealField Ω) → D.N = J.p → Fits Bz →
    P J D c A 𝔊 φ0 𝓕 a b Sl Bz
def ApprExC : Prop := AllSl fun _ _ _ _ _ _ 𝓕 _ _ _ _ => ∀ χ x, 𝓕.Cl χ x → ∃ Fs, 𝓕.Appr χ x Fs
def ApproximantEulerConvergence : Prop := AllSl fun J D _ _ _ _ 𝓕 _ _ _ Bz => ∀ χ x Fs, 𝓕.Appr χ x Fs →
  (∀ᶠ n in NatHyperfilter, ∃ π : Form, IsOf π (Fs n)) ∧ ∀ (π : ℕ → Form) (X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower J.p), 𝓕.Ext x X →
    (∀ᶠ n in NatHyperfilter, IsOf (π n) (Fs n)) →
    ∀ (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), Place.ofSeq J.p v ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D → (∀ n, Lies (v n).ideal (w n)) →
      (∀ᶠ n in NatHyperfilter, (π n).Unr (v n)) ∧
      ∀ i, HasLim (fun n => ((π n).H Bz.ι (v n)).coeff i) (X (𝓕.toW ((𝓕.FamilyHeckePolynomial w).coeff i)))
def SliceBaseFamily₂ : Prop := AllSl fun _ D _ _ _ _ _ _ _ Sl Bz => ∃ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X
def CuspidalBaseChangeIsForm : Prop := AllSl fun _ D _ A _ _ 𝓕 _ _ _ _ => ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ (R : Reached D A), ∀ᶠ n in NatHyperfilter,
  letI := R.inst n; ∀ φ' : RamanujanSelberg.G (R.F R.m n) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) φ' → ∀ π : Form, IsOf π (Fs n) →
    ∃ π' : Form, IsOf π' φ' ∧ π.IsBC π'
def BaseChangeOpenLocus : Prop := AllSl fun J D _ A _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ R : Reached D A, ∃ d ∈ nonZeroDivisors Sl.Λ, ∀ x ∈ X.pts, x d ≠ 0 → ∀ᶠ m in NatHyperfilter,
    ∃ π' : Form, π'.G = Gal (R.F R.m m) ∧ π'.x = 0 ∧ π'.N = J.p ∧ (X.π x m).IsBC π'
def BaseChangeFamilyExists₂ : Prop := AllSl fun _ D _ A _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ R : Reached D A, ∃ Y : Family Bz R.L Sl.Λ, IsBaseChangeFamily X R Y
def CentralCharacterCongruence : Prop := AllSl fun J _ _ A _ _ 𝓕 _ _ _ _ => ∀ ζ, 𝓕.IsCen ζ → ∀ (s : AbsGaloisRat) (h : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK _),
  h.1 = ArtinSoluble.ofAbsGaloisRat J.p s → 𝓕.IsInMaximalIdeal ((ζ h : 𝓕.TT) - (A.ω s : 𝓕.TT) ^ J.b)
def CenEx : Prop := AllSl fun J D _ A _ _ 𝓕 _ _ _ _ => ∀ χ x Fs, 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter, ∃ ρ, ArtinGalois.Fam.IsCentralCharacterAvatar J (Fs n) ρ) ∧
  ∀ R : Reached D A, ∀ᶠ n in NatHyperfilter, letI := R.inst n; ∀ φ' : RamanujanSelberg.G (R.F R.m n) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) φ' →
    ∃ ρ, ArtinGalois.Fam.IsCentralCharacterAvatar J φ' ρ
def PlacesToral : Prop := AllSl fun J D _ A _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  (∀ w ∈ X.S₀, w ∉ pPlaces J.p → X.Toral w) ∧
  ∀ (R : Reached D A) (Y : Family Bz R.L Sl.Λ), IsBaseChangeFamily X R Y → ∀ w ∈ Y.S₀, w ∉ pPlaces J.p → Y.Toral w
def PolarC : Prop := AllSl fun _ D _ A _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  (∀ g, InvolK D g → X.Polarised g) ∧ ∀ (R : Reached D A) (Y : Family Bz R.L Sl.Λ), IsBaseChangeFamily X R Y → ∀ g, Invol R g → Y.Polarised g
def SliceTower : Prop := AllSl fun _ _ _ _ _ _ _ _ _ Sl Bz => Nonempty (PolarisedSliceFamilyTower Bz Sl)
def FamiliesAreSliced : Prop := AllSl fun _ _ _ _ _ _ _ _ _ Sl Bz => ∀ T : PolarisedSliceFamilyTower Bz Sl, ArtinGalois.ZZ.Sliced T.X0 ∧ ∀ R, ArtinGalois.ZZ.Sliced (T.fam R)
def SliceMeasures : Prop := AllSl fun _ _ _ _ _ _ _ _ _ Sl Bz => ArtinGalois.Z.KatzOp Bz → ArtinSoluble.Z.OneFormMeasureTheorem Bz → ∀ T : PolarisedSliceFamilyTower Bz Sl, T.HasMeas
end concl

def SliceBaseFamilyOfHypotheses : Prop := ∀ [CanP], ArtinGalois.ZW.FiniteOrderPointsDense₂ → ArtinGalois.ZW.FiniteOrderPointsCountable → ArtinGalois.Fam.SliceCompleteLocal → ApprExC → ApproximantEulerConvergence → SliceBaseFamily₂
def BaseChangeOpenOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.AxisOpenLocus → CuspidalBaseChangeIsForm → BaseChangeOpenLocus
def BaseChangeFamilyStatement : Prop := ∀ [CanP], BaseChangeOpenLocus → ArtinGalois.Fam.BaseChangeTowerProperties → ArtinGalois.ZZ.LocWell → ArtinGalois.ZX.UnramifiedEulerBaseChangeSatake → ArtinGalois.ZW.PowPolyN → ApproximantEulerConvergence → BaseChangeFamilyExists₂
def PlacesToralOfHypotheses : Prop := ∀ [CanP], ArtinGalois.Fam.BlockPolynomialsStatement → ArtinGalois.Fam.BaseChangeTowerProperties → ApproximantEulerConvergence → CuspidalBaseChangeIsForm → PlacesToral
def PolarN : Prop := ∀ [CanP], ArtinGalois.Fam.CentralCharacterStatement → ArtinGalois.Fam.FamilyPolarisationStatement → ApproximantEulerConvergence → CuspidalBaseChangeIsForm → CentralCharacterCongruence → CenEx → PlacesToral → PolarC
def SliceTowerReduction : Prop := ∀ [CanP], SliceBaseFamily₂ → BaseChangeFamilyExists₂ → PolarC → SliceTower
def SliceMeasuresReduction : Prop := ∀ [CanP], ArtinGalois.ZZ.ZetaMeasuresOfKatzTower → ArtinGalois.ZZ.KatzTypeScalarEndomorphism → ArtinGalois.ZZ.ScalarTowerHidaElementExists → ArtinGalois.ZZ.TwEx → ArtinGalois.ZZ.LamEx → ArtinGalois.ZZ.Dens → ArtinGalois.ZZ.LocWell →
  FamiliesAreSliced → SliceMeasures
end ArtinGalois.ZV
