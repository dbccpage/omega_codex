import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.DatumProperties
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base}

structure Loci (D : Datum B) (c : Coef B) where
  rk : ℕ → ℕ → ℕ
  d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)
  opT : ∀ n, AbstractLevelHeckeAlgebra D c n → ∀ i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)
  occ : ∀ (L : Type) [Field L], (bT D c →+* L) → Prop
  simple : ∀ (L : Type) [Field L], (bT D c →+* L) → Prop
  good : ∀ (L : Type) [Field L], (bT D c →+* L) → Prop
def Cx.loci {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) : Loci D c where
  rk := C.rk
  d := C.d
  opT := C.opT
  occ _ _ y := C.OccursInDegree D.β y
  simple _ _ y := C.Simple D.β y
  good _ _ y := C.Good y
class CanP where
  Can : ∀ (B : Base) (D : Datum B) (c : Coef B), Loci D c → Prop
def Canon [CanP] {D : Datum B} {c : Coef B} (𝔊 : Loci D c) : Prop := CanP.Can B D c 𝔊
def Datum.SatisfiesStandingConditions (D : Datum B) : Prop := D.LevelSupportedAwayFromP ∧ D.Neat
def Datum.IsGal (D : Datum B) : Prop := ∀ g ∈ Gal D.F, ∀ x ∈ D.K, g x ∈ D.K

section rings
variable (D : Datum B) (c : Coef B)
def inW : WeightIwasawaAlgebra D c →+* WeightDiamondIwasawaAlgebra D c := iwasawaAlgebraMap (RingHom.id _) (MonoidHom.inl _ _) (Continuous.prodMk_left 1)
def liftLevelToIwasawa {n : ℕ} (s : LevelWeightDiamondAlgebra D c n) : WeightDiamondIwasawaAlgebra D c := ∑ e : DiamondGroupModPow D n, inW D c (MonoidAlgebra.coeff (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s) e) * ArtinSoluble.Iwasawa.of c.O (1, diamondRepresentativeLift e)
def IsLimS (s : bS D c) (x : WeightDiamondIwasawaAlgebra D c) : Prop := IsIwasawaUltralimit B.p (fun n => liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) x
def prT (n : ℕ) : bT D c →+* AbstractLevelHeckeAlgebra D c n := Pi.evalRingHom (fun n => AbstractLevelHeckeAlgebra D c n) n
def Off (w : ℕ → RamanujanSelberg.Pl D.K) : Prop := ∀ᶠ n in NatHyperfilter₂, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n)
abbrev Coef.Br : Type := Obr (Oof B c.Ep)
abbrev Coef.WW : Type := ArtinGalois.Fam.WW (Oof B c.Ep)
def integersToCompletedUnramified : c.O →+* c.Br := ((algebraMap (Ql B.p) ℂ_[B.p]).comp (Oof B c.Ep).subtype).codRestrict _ fun o =>
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl ⟨o.1, o.2, rfl⟩))
def oW : c.O →+* c.WW := ((cstQ B.p).comp (Oof B c.Ep).subtype).codRestrict _ fun o =>
  ⟨fun _ => (integersToCompletedUnramified c o : ℂ_[B.p]), fun _ => (integersToCompletedUnramified c o).2, ArtinSoluble.Ultra.HasLim.const _⟩
abbrev SrW : Type := ArtinSoluble.Iwasawa c.WW (WeightGroup D × Dg D)
instance : Algebra (WeightDiamondIwasawaAlgebra D c) (SrW D c) := (ArtinSoluble.Iwasawa.mapCoeff _ (oW c)).toAlgebra
end rings

section vocab
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}
def SatAt (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ) (a : Multiset ℂ) : Prop := ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat w ψ a
def UnrAt (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ) : Prop := ∃ a, SatAt w φ a
def LiesOverWithResidueDegree (w' : RamanujanSelberg.Pl K') (w : RamanujanSelberg.Pl K) (f : ℕ) : Prop :=
  PlaceLiesAbove w' w ∧ Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ^ f
def IsCuspidalBaseChange₃ (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ) : Prop :=
  RamanujanSelberg.IsCuspForm φ ∧ RamanujanSelberg.IsCuspForm φ' ∧ ArtinGalois.Aut.Sph φ ∧ ArtinGalois.Aut.Sph φ' ∧
  ∀ᶠ w' in cofinite, ∀ w f a, LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w' φ' (a.map (· ^ f))
def hp (B : Base) (a : Multiset ℂ) : (Ql B.p)[X] := (a.map fun z => 1 - C (B.iC.symm z) * X).prod
def PolynomialTendsto {p : ℕ} [Fact p.Prime] (P : ℕ → (Ql p)[X]) (Q : (Ql p)[X]) : Prop :=
  ∀ i, Tendsto (fun n => (P n).coeff i) NatHyperfilter₂ (𝓝 (Q.coeff i))
def PowRoots {R : Type} [CommRing R] (N f : ℕ) (P Q : R[X]) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (y : R →+* L), ∃ α : Fin N → L,
    P.map y = ∏ i, (1 - C (α i) * X) ∧ Q.map y = ∏ i, (1 - C (α i ^ f) * X)
def Reach (K K' : Fld) : Prop := Relation.ReflTransGen (fun A A' => ∃ e, ArtinGalois.Data.CycExt e A A') K K'
def IsCentralCharacterAvatar (B : Base) (φ : RamanujanSelberg.G K n → ℂ) (ρ : DworkFamily.St.Rep B.p 1) : Prop :=
  ∃ (φ1 : RamanujanSelberg.G K 1 → ℂ) (h : RamanujanSelberg.IsCuspForm φ1), (∀ z g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = φ1 (RamanujanSelberg.blockScalarDiagonal 1 z) * φ g) ∧
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, φ1, h⟩ ρ
def Polar (B : Base) (g : AbsGaloisRat) (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  (∀ᶠ w in cofinite, ∀ (P : Ideal Zb) (w' : RamanujanSelberg.Pl K) a, Lies P w → Lies (g • P) w' → RamanujanSelberg.Sat w φ a →
    RamanujanSelberg.Sat w' φ (a.map (·⁻¹))) ∧
  ∀ ρ, IsCentralCharacterAvatar B φ ρ → ∀ h ∈ Gal K, ρ ((g * h) ^ 2) = 1
def ProperSubsetEulerProduct {R : Type} [CommRing R] (α : Fin n → R) : R :=
  ∏ J ∈ (Finset.univ : Finset (Finset (Fin n))) with J ≠ ∅ ∧ J ≠ Finset.univ, (1 - ∏ i ∈ J, α i)
def NullSeq (w : ℕ → RamanujanSelberg.Pl K) : Prop := Function.Injective w ∧ (∀ m, (Ideal.absNorm (w m).asIdeal).Prime) ∧
  ∀ L : Fld, K ≤ L → FiniteDimensional ℚ L → (∀ a ∈ Gal K, ∀ b ∈ Gal K, a * b * a⁻¹ * b⁻¹ ∈ Gal L) →
    ∀ᶠ m in atTop, ∀ P, Lies P (w m) → DworkFamily.St.DecompositionGroupAt P ⊓ Gal K ≤ Gal L
def NonAbS {p : ℕ} [Fact p.Prime] (n : ℕ) (H : RamanujanSelberg.Pl K → (Ql p)[X]) : Prop :=
  ∃ (w : ℕ → RamanujanSelberg.Pl K) (α : ℕ → Fin n → Ql p), NullSeq w ∧ (∀ᶠ m in atTop, H (w m) = ∏ i, (1 - C (α m i) * X)) ∧
    ¬ Tendsto (fun m => ProperSubsetEulerProduct (α m)) atTop (𝓝 0)
def SysOf (B : Base) (φ : RamanujanSelberg.G K n → ℂ) (H : RamanujanSelberg.Pl K → (Ql B.p)[X]) : Prop :=
  ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat w φ a ∧ H w = hp B a
def NonAb (B : Base) (φ : RamanujanSelberg.G K n → ℂ) : Prop := ∃ H, SysOf B φ H ∧ NonAbS n H
def Toral (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V
end vocab
def Anchor {D : Datum B} (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  IsInv φ ∧ IsOld χ φ ∧ IsOfFinOrder χ.μ ∧ χ.δ = 1 ∧ NonAb B φ ∧ ∀ w, Toral w φ

variable {D : Datum B} {c : Coef B}
structure Cmp (D : Datum B) (c : Coef B) where
  A : Type
  [cr : CommRing A]
  [dom : IsDomain A]
  [alg : Algebra (WeightDiamondIwasawaAlgebra D c) A]
  π : bT D c →+* A
  surj : Function.Surjective π
  compat : ∀ s x, IsLimS D c s x → π (levelwiseAlgebraMap D c s) = algebraMap _ A x
attribute [instance] Cmp.cr Cmp.dom Cmp.alg
namespace Cmp
variable (Z : Cmp D c)
def gen : bT D c →+* FractionRing Z.A := (algebraMap Z.A _).comp Z.π
def LiesInOccurrenceLocus (𝔊 : Loci D c) : Prop := 𝔊.occ _ Z.gen
def IsComp (𝔊 : Loci D c) : Prop := Z.LiesInOccurrenceLocus 𝔊 ∧
  ∀ Z' : Cmp D c, Z'.LiesInOccurrenceLocus 𝔊 → RingHom.ker Z'.π ≤ RingHom.ker Z.π → RingHom.ker Z'.π = RingHom.ker Z.π
def H (w : ℕ → RamanujanSelberg.Pl D.K) : Z.A[X] := (LimitHeckePolynomial₂ D c w).map Z.π
def IsPt (χ : Arith D) (x : Z.A →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  IsOldFormLimitPoint χ (x.comp Z.π) φ ∧ ∀ a, x a ∈ Oof B c.Ep
def sys (x : Z.A →+* Ql B.p) (w : RamanujanSelberg.Pl D.K) : (Ql B.p)[X] := (Z.H fun _ => w).map x
end Cmp

structure FamilyThroughAnchor [CanP] (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) extends Cmp D c where
  can : Canon 𝔊
  ok : D.SatisfiesStandingConditions ∧ D.IsGal
  inj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) A)
  fin : Module.Finite (WeightDiamondIwasawaAlgebra D c) A
  good : 𝔊.good _ toCmp.gen
  χ0 : Arith D
  anc : Anchor χ0 φ0
  ico : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ0 V →
    ∀ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V → ∀ (i : Fin D.N) (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ),
      Valued.v (x : (LocalCorrespondence.lf w).K) = 1 → ChV ar (U i) x z → B.iC.symm z ∈ Oof B c.Ep
  x0 : A →+* Ql B.p
  hx0 : toCmp.IsPt χ0 x0 φ0

namespace FamilyThroughAnchor
variable [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
def TT : Type := integralClosure 𝓕.A (FractionRing 𝓕.A)
instance : CommRing 𝓕.TT := inferInstanceAs (CommRing (integralClosure 𝓕.A (FractionRing 𝓕.A)))
instance : IsDomain 𝓕.TT := inferInstanceAs (IsDomain (integralClosure 𝓕.A (FractionRing 𝓕.A)))
instance : Algebra 𝓕.A 𝓕.TT := inferInstanceAs (Algebra 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A)))
instance instAlgebraTwistedAdjointStarRingT : Algebra (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := ((algebraMap 𝓕.A 𝓕.TT).comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)).toAlgebra
def πT : bT D c →+* 𝓕.TT := (algebraMap 𝓕.A 𝓕.TT).comp 𝓕.π
def FamilyHeckePolynomial (w : ℕ → RamanujanSelberg.Pl D.K) : 𝓕.TT[X] := (LimitHeckePolynomial₂ D c w).map 𝓕.πT
def Good {L : Type} [Field L] (y : 𝓕.TT →+* L) : Prop := 𝔊.good L (y.comp 𝓕.πT)
def Cl (χ : Arith D) (x : 𝓕.TT →+* Ql B.p) : Prop :=
  𝓕.Good x ∧ IsOfFinOrder χ.μ ∧ EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT))
def Appr (χ : Arith D) (x : 𝓕.TT →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  𝓕.Cl χ x ∧ LimOf χ (x.comp 𝓕.πT) Fs ∧ ∀ᶠ n in NatHyperfilter₂, IsInv (Fs n)
def LiesOverAnchor (x : 𝓕.TT →+* Ql B.p) : Prop := x.comp (algebraMap 𝓕.A 𝓕.TT) = 𝓕.x0
def IsInMaximalIdeal (a : 𝓕.TT) : Prop := ¬ IsUnit a
abbrev HeckeRingScalarExtension : Type := 𝓕.TT ⊗[WeightDiamondIwasawaAlgebra D c] SrW D c
def toW : 𝓕.TT →+* 𝓕.HeckeRingScalarExtension := Algebra.TensorProduct.includeLeftRingHom
def sW : SrW D c →+* 𝓕.HeckeRingScalarExtension := (Algebra.TensorProduct.includeRight (R := WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT)).toRingHom
def Ext (x : 𝓕.TT →+* Ql B.p) (X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p) : Prop :=
  (∀ t, X (𝓕.toW t) = cstQ B.p (x t)) ∧
  ∀ w : c.WW, X (𝓕.sW (algebraMap c.WW (SrW D c) w)) = w.1
def ClW (X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p) : Prop := ∃ χ x, 𝓕.Cl χ x ∧ 𝓕.Ext x X
end FamilyThroughAnchor

def Coef.inc {c c' : Coef B} (h : c.Ep ≤ c'.Ep) : c.O →+* c'.O :=
  Subring.inclusion fun _ hx => ⟨h hx.1, hx.2⟩
structure FiniteOrderDiamondBase (D : Datum B) (c : Coef B) where
  c' : Coef B
  le : c.Ep ≤ c'.Ep
  δ : Dg D →* c'.Oˣ
  fin : IsOfFinOrder δ
def FiniteOrderDiamondBase.IsTo (b : FiniteOrderDiamondBase D c) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') : Prop :=
  f.comp (inW D c) = ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc b.le) ∧
  ∀ e : Dg D, f (ArtinSoluble.Iwasawa.of c.O (1, e)) = algebraMap b.c'.O _ (b.δ e : b.c'.O)
structure Over (b : FiniteOrderDiamondBase D c) (T : Type) [CommRing T] where
  Z : Type
  [cr : CommRing Z]
  [dom : IsDomain Z]
  [alg : Algebra (WeightIwasawaAlgebra D b.c') Z]
  ρ : T →+* Z
  inj : Function.Injective (algebraMap (WeightIwasawaAlgebra D b.c') Z)
  fin : Module.Finite (WeightIwasawaAlgebra D b.c') Z
  gen : Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range ρ) = ⊤
attribute [instance] Over.cr Over.dom Over.alg
abbrev Over.bar {b : FiniteOrderDiamondBase D c} {T : Type} [CommRing T] (Z : Over b T) : Type := integralClosure Z.Z (FractionRing Z.Z)
def FamilyThroughAnchor.IsGoodComponent [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {b : FiniteOrderDiamondBase D c} (Z : Over b 𝓕.A) : Prop :=
  (∀ f, b.IsTo f → ∀ s, Z.ρ (algebraMap _ _ s) = algebraMap _ Z.Z (f s)) ∧
  𝔊.good (FractionRing Z.Z) ((algebraMap Z.Z _).comp (Z.ρ.comp 𝓕.π))
def IsHida (𝔊 : Loci D c) {b : FiniteOrderDiamondBase D c} (n : ℕ) (Z : Over b (AbstractLevelHeckeAlgebra D c n)) : Prop := 1 ≤ n ∧
  (∀ e : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • e)) = 1) ∧
  (∀ f, b.IsTo f → ∀ s : LevelWeightDiamondAlgebra D c n, Z.ρ (algebraMap _ _ s) = algebraMap _ Z.Z (f (liftLevelToIwasawa D c s))) ∧
  𝔊.good (FractionRing Z.Z) ((algebraMap Z.Z _).comp (Z.ρ.comp (prT D c n)))

end ArtinGalois.Fam
