import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.Statement
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

def AllF (P : ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), FamilyThroughAnchor 𝔊 φ0 → Prop) : Prop :=
  ∀ B D c 𝔊 φ0 𝓕, P B D c 𝔊 φ0 𝓕

def UltrapowerFamilyRingProperties : Prop := AllF fun B _ _ _ _ 𝓕 =>
  IsDomain 𝓕.HeckeRingScalarExtension ∧ IsIntegrallyClosed 𝓕.HeckeRingScalarExtension ∧ IsLocalRing 𝓕.HeckeRingScalarExtension ∧ IsNoetherianRing 𝓕.HeckeRingScalarExtension ∧
  (∀ χ x, 𝓕.Cl χ x → ∃! X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p, 𝓕.Ext x X) ∧ ∀ f : 𝓕.HeckeRingScalarExtension, (∀ X, 𝓕.ClW X → X f = 0) → f = 0

section ops
variable (D c)
abbrev WeightDiamondModPow (n : ℕ) : Type := (WeightGroup D × Dg D) ⧸ (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range
abbrev Sbr (n : ℕ) : Type := ArtinSoluble.Iwasawa c.Br (WeightDiamondModPow D n)
def toBreveLevelRing (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) : Sbr D c n :=
  iwasawaAlgebraMap (integersToCompletedUnramified c) (QuotientGroup.mk' _) QuotientGroup.continuous_mk (liftLevelToIwasawa D c s)
variable {D c}
def IsEvalByCharacter (χ : Arith D) (n : ℕ) (e : Sbr D c n →+* ℂ_[B.p]) : Prop :=
  (∀ o : c.Br, e (algebraMap c.Br _ o) = o) ∧ ∀ g : WeightGroup D × Dg D,
    e (ArtinSoluble.Iwasawa.of c.Br (QuotientGroup.mk g)) = algebraMap (Ql B.p) ℂ_[B.p] ((χ.μ g.1 : Ql B.p) * χ.δ g.2)
variable (𝔊 : Loci D c)
def extendedDifferential (n i : ℕ) : Matrix (Fin (𝔊.rk n (i + 1))) (Fin (𝔊.rk n i)) (Sbr D c n) := (𝔊.d n i).map (toBreveLevelRing D c n)
def ActsBy (m n : ℕ) (u : Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)) (χ : Arith D)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) (z : ℂ_[B.p]) : Prop :=
  ∀ (e : Sbr D c n →+* ℂ_[B.p]) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsEvalByCharacter χ n e → EvF n χ φ f →
    ∀ x : Fin (𝔊.rk n (m + 1)) → ℂ_[B.p], (extendedDifferential 𝔊 n (m + 1)).map e *ᵥ x = 0 →
    (∀ t, ∃ k : ℕ, ∃ y, (((𝔊.opT n t (m + 1)).map (toBreveLevelRing D c n)).map e -
      algebraMap (Ql B.p) ℂ_[B.p] (f t) • 1) ^ k *ᵥ x = (extendedDifferential 𝔊 n m).map e *ᵥ y) →
    ∃ y, u.map e *ᵥ x - z • x = (extendedDifferential 𝔊 n m).map e *ᵥ y
def Scalar (m : ℕ) (u : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)) : Prop :=
  ∀ᶠ n in NatHyperfilter₂, ArtinGalois.FA.IsMid (extendedDifferential 𝔊 n m) (extendedDifferential 𝔊 n (m + 1)) (u n) ∧
    ∀ (χ : Arith D) φ, IsForm n χ φ → χ.μ ^ (B.p ^ n) = 1 → χ.δ ^ (B.p ^ n) = 1 → ∃ z, ActsBy 𝔊 m n (u n) χ φ z
def IsDefinedOverCoefficientRing (m : ℕ) (u : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)) : Prop :=
  ∀ᶠ n in NatHyperfilter₂, ∃ u0 : Matrix _ _ (LevelWeightDiamondAlgebra D c n), u n = u0.map (toBreveLevelRing D c n)
end ops
def FamilyThroughAnchor.Val {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (m : ℕ)
    (u : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)) (a : 𝓕.HeckeRingScalarExtension) : Prop :=
  ∀ χ x Fs X (z : ℕ → ℂ_[B.p]), 𝓕.Appr χ x Fs → 𝓕.Ext x X →
    (∀ᶠ n in NatHyperfilter₂, ActsBy 𝔊 m n (u n) χ (Fs n) (z n)) → ArtinSoluble.Ultra.HasLim z (X a)

def ScalarOperatorValueTheorem : Prop := AllF fun _ D _ 𝔊 _ 𝓕 => ∀ m, D.β = m + 1 → ∀ u, Scalar 𝔊 m u →
  (∃! a, 𝓕.Val m u a) ∧ (IsDefinedOverCoefficientRing 𝔊 m u → ∀ a, 𝓕.Val m u a → a ∈ 𝓕.toW.range)

def OvR (D : Datum B) (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) : Prop := ∀ᶠ n in NatHyperfilter₂, PlaceLiesAbove (w n) (D.q i n)
def Blocks (r : LocalCorrespondence.Rec) {w : RamanujanSelberg.Pl D.K} (Φ : (lf w).W) (φ : RamanujanSelberg.G D.K D.N → ℂ) (U : Fin D.N → LocalCorrespondence.WD (lf w) 1) : Prop :=
  (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V ∧ LocalCorrespondence.WD.IsSum U 0 V) ∧ ∀ j : Fin D.N,
    ‖B.iC.symm ((U j).ρ Φ 0 0) - (if j.val < B.b + 1 then 1 else -1)‖ < 1
def IsDiamondElement (c : Coef B) (ar : LocalCorrespondence.ArtinMapFamily) (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (τ : ∀ n, (lf (w n)).W) (δ : WeightDiamondIwasawaAlgebra D c) : Prop :=
  ∃ (t : ∀ n, (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ) (l : ℤ_[B.p]),
    (∀ᶠ n in NatHyperfilter₂, ∀ e : LocalCorrespondence.Ext (lf (D.q i n)) (lf (w n)), e.Over → ∃ y : 𝓞 D.F,
      (t n : 𝓞 D.F ⧸ (D.q i n).asIdeal) = Ideal.Quotient.mk _ y ∧
      Valued.v (e.nm (ar (lf (w n)) (τ n) : (lf (w n)).Kˣ) - algebraMap D.F ((D.q i n).adicCompletion D.F) (y : D.F)) < 1) ∧
    (∀ k, ∀ᶠ n in NatHyperfilter₂, (((Multiplicative.toAdd (D.lg i n (t n))).val : ℕ) : ZMod (B.p ^ k)) = PadicInt.toZModPow k l) ∧
    δ = ArtinSoluble.Iwasawa.of c.O (1, Multiplicative.ofAdd (Pi.single i
      (if ∀ᶠ n in NatHyperfilter₂, PlaceLiesAbove (w n) (D.qt i n) then l else -l)))
namespace FamilyThroughAnchor
variable {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
def IsBlk (w : ℕ → RamanujanSelberg.Pl D.K) (Φ : ∀ n, (lf (w n)).W) (Hp Hm : 𝓕.TT[X]) : Prop :=
  Hp.natDegree = B.b + 1 ∧ Hm.natDegree = B.b ∧
  (∀ i, 𝓕.IsInMaximalIdeal ((Hp - (1 - X) ^ (B.b + 1)).coeff i)) ∧ (∀ i, 𝓕.IsInMaximalIdeal ((Hm - (1 + X) ^ B.b).coeff i)) ∧
  ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r →
    (∀ᶠ n in NatHyperfilter₂, ∃ U, Blocks r (Φ n) (Fs n) U) ∧
    ∀ U : ∀ n, Fin D.N → LocalCorrespondence.WD (lf (w n)) 1, (∀ᶠ n in NatHyperfilter₂, Blocks r (Φ n) (Fs n) (U n)) →
      PolynomialTendsto (fun n => ∏ j with j.val < B.b + 1, (1 - C (B.iC.symm ((U n j).ρ (Φ n) 0 0)) * X)) (Hp.map x) ∧
      PolynomialTendsto (fun n => ∏ j with B.b + 1 ≤ j.val, (1 - C (B.iC.symm ((U n j).ρ (Φ n) 0 0)) * X)) (Hm.map x) ∧
      (∀ᶠ n in NatHyperfilter₂, ∀ j : Fin D.N, j.val < B.b + 1 → (U n j).Unr) ∧
      ∀ i τ δ, OvR D i w → (∀ n, LocalCorrespondence.LF.deg (τ n) = 0) → IsDiamondElement c ar i w τ δ → ∀ j : Fin D.N, B.b + 1 ≤ j.val →
        Tendsto (fun n => B.iC.symm ((U n j).ρ (τ n) 0 0)) NatHyperfilter₂ (𝓝 (x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT δ)))
abbrev GaloisSubgroupOfK (D : Datum B) : Subgroup (ArtinSoluble.𝔾 B.p) := (ArtinSoluble.LimitField.ofField B.p D.K : ArtinSoluble.LimitField B.p)
def SR (D : Datum B) : Set (ArtinSoluble.Place B.p) := {w | ∃ (g : ArtinSoluble.𝔾 B.p) (v : ℕ → ArtinSoluble.QPlace), g ∈ GaloisSubgroupOfK D ∧
  w = g • ArtinSoluble.Place.ofSeq B.p v ∧ ((∃ s ∈ D.S0, ∀ n, Lies (v n).ideal s) ∨ ∃ i, ∀ᶠ n in NatHyperfilter₂, Lies (v n).ideal (D.q i n))}
def IsCen (ζ : GaloisSubgroupOfK D →* 𝓕.TTˣ) : Prop :=
  (∀ k : ℕ, ∃ U : OpenSubgroup (GaloisSubgroupOfK D), ∀ g ∈ U, (ζ g : 𝓕.TT) - 1 ∈ Ideal.span {a | 𝓕.IsInMaximalIdeal a} ^ k) ∧
  (∀ g : GaloisSubgroupOfK D, g.1 ∈ ArtinSoluble.ramKer (GaloisSubgroupOfK D) (SR D) → ζ g = 1) ∧
  ∀ χ x Fs (ρ : ℕ → Rep B.p 1), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
    ∀ (s : ℕ → AbsGaloisRat) (g : GaloisSubgroupOfK D), (∀ n, s n ∈ Gal D.K) → g.1 = ArtinSoluble.ofSeq B.p s →
      Tendsto (fun n => (ρ n (s n)).val 0 0) NatHyperfilter₂ (𝓝 (x (ζ g)))
end FamilyThroughAnchor

def BlockPolynomialsStatement : Prop := AllF fun _ D c _ _ 𝓕 => ∀ i w, OvR D i w → ∀ Φ : ∀ n, (lf (w n)).W, (∀ n, LocalCorrespondence.LF.deg (Φ n) = -1) →
  (∃ Hp Hm, 𝓕.IsBlk w Φ Hp Hm) ∧ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ τ : ∀ n, (lf (w n)).W, (∀ n, LocalCorrespondence.LF.deg (τ n) = 0) →
    ∃ δ, IsDiamondElement c ar i w τ δ

def CentralCharacterStatement : Prop := AllF fun B D c _ φ0 𝓕 => (∃! ζ, 𝓕.IsCen ζ) ∧ ∀ ζ, 𝓕.IsCen ζ →
  (∀ (w : ℕ → RamanujanSelberg.Pl D.K) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat) (g : FamilyThroughAnchor.GaloisSubgroupOfK D), Off D w →
    (∀ n, Lies (P n) (w n) ∧ IsFrob D.K (P n) (f n)) → g.1 = ArtinSoluble.ofSeq B.p (fun n => (f n)⁻¹) →
    (ζ g : 𝓕.TT) = (-1) ^ D.N * (𝓕.FamilyHeckePolynomial w).coeff D.N) ∧
  ((∀ w : RamanujanSelberg.Pl D.K, (B.p : 𝓞 D.K) ∈ w.asIdeal → UnrAt w φ0) →
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl D.K) (i : Qb →+* (lf w).Kb) (u : (lf w).W) (s : AbsGaloisRat) (g : FamilyThroughAnchor.GaloisSubgroupOfK D),
      (B.p : 𝓞 D.K) ∈ w.asIdeal → RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s → g.1 = ArtinSoluble.ofAbsGaloisRat B.p s →
      (¬ D.LiesAbovePlaceSet₂ D.P w → ζ g = 1) ∧
      ∀ (v : D.P) (e : LocalCorrespondence.Ext (lf v.1) (lf w)) (y : (v.1.adicCompletionIntegers D.F)ˣ), e.Over →
        e.nm (ar (lf w) u : (lf w).Kˣ) = (y : v.1.adicCompletionIntegers D.F) →
        (ζ g : 𝓕.TT) = algebraMap (WeightDiamondIwasawaAlgebra D c) _ (ArtinSoluble.Iwasawa.of c.O
          (QuotientGroup.mk (atv v (if D.AbP w then y else y⁻¹)), 1)))

def FamilyPolarisationStatement : Prop := AllF fun B D _ _ _ 𝓕 => ∀ (g : AbsGaloisRat) (ω : AbsGaloisRat → ℤ) (ζ : FamilyThroughAnchor.GaloisSubgroupOfK D →* 𝓕.TTˣ),
  g ∈ Gal D.F → g ∉ Gal B.E → g ^ 2 ∈ Gal D.K →
  (∀ a, ω a = 1 ∨ ω a = -1) → (∀ a ∈ Gal D.F, ∀ b ∈ Gal D.F, ω (a * b) = ω a * ω b) → 𝓕.IsCen ζ →
  (∀ (s : AbsGaloisRat) (h : FamilyThroughAnchor.GaloisSubgroupOfK D), h.1 = ArtinSoluble.ofAbsGaloisRat B.p s → 𝓕.IsInMaximalIdeal ((ζ h : 𝓕.TT) - (ω s : 𝓕.TT) ^ B.b)) →
  ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ᶠ n in NatHyperfilter₂, Polar B g (Fs n) ∧
    ∀ (K' : Fld) [NumberField K'] (g' : AbsGaloisRat) (φ' : RamanujanSelberg.G K' D.N → ℂ), Reach D.K K' → g⁻¹ * g' ∈ Gal D.K →
      (∀ a ∈ K', g' a ∈ K') → g' ^ 2 ∈ Gal K' → IsCuspidalBaseChange₃ (Fs n) φ' → Polar B g' φ'
end ArtinGalois.Fam
