import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci

noncomputable section

namespace ArtinSoluble.Z

open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor)

variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

structure Base.Fits (B : Base J.p) : Prop where
  ι : ∀ a : PadicAlgCl J.p, B.ι (J.iC a) = a
  E : B.E.toSubgroup = J.E.fixingSubgroup

def Form.IsUnitaryFormOf (π : Form) {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∃ pos cusp odd sph k inf, π = ⟨K, ⟨n, pos, φ, cusp⟩, 0, odd, sph, k, inf⟩

variable [ArtinGalois.Fam.CanP]

structure Family.IsClassicalPointFamily {B : Base J.p} {L : LimitField J.p} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (X : Family B L 𝓕.HeckeRingScalarExtension) : Prop where
  pts : X.pts = {y | 𝓕.ClW y}
  rank : X.N = J.p
  forms : ∀ y ∈ X.pts, ∃ χ x Fs, 𝓕.Ext x y ∧ 𝓕.Appr χ x Fs ∧ ∀ᶠ m in NatHyperfilter, (X.π y m).IsUnitaryFormOf (Fs m)
  old : ∀ y χ x φ, 𝓕.Cl χ x → 𝓕.Ext x y → ArtinGalois.Fam.IsOldFormLimitPoint χ (x.comp 𝓕.πT) φ →
    ∃ π : Form, π.IsUnitaryFormOf φ ∧ ∀ᶠ m in NatHyperfilter, π.IsConj 1 (X.π y m)
  level : ∀ (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), (∀ m, (v m).ideal.under _ = (w m).asIdeal) →
    (Place.ofSeq J.p v ∉ X.S₀ ↔ ArtinGalois.Fam.Off D w) ∧
    (ArtinGalois.Fam.Off D w → X.H (Place.ofSeq J.p v) = (𝓕.FamilyHeckePolynomial w).map 𝓕.toW)

def FamilyHasMeasures (B : Base J.p) : Prop := B.Fits → ∀ (D : Datum J) c (𝔊 : Loci D c) φ0 (𝓕 : FamilyThroughAnchor 𝔊 φ0) (L : LimitField J.p),
  (∀ g, g ∈ L ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) → ∃ X : Family B L 𝓕.HeckeRingScalarExtension, X.IsClassicalPointFamily 𝓕 ∧ X.HasMeasures

def FlippedZetaForFamily {B : Base J.p} (𝒞 : Coeffs B) (F : Flip B) : Prop := B.Fits →
  ∀ (D : Datum J) c (𝔊 : Loci D c) φ0 (𝓕 : FamilyThroughAnchor 𝔊 φ0) (L : LimitField J.p) (X : Family B L 𝓕.HeckeRingScalarExtension), X.IsClassicalPointFamily 𝓕 →
  D.K.fixingSubgroup ≤ F.k.toSubgroup →
  (∀ v ∈ F.mixed, ∀ u : RamanujanSelberg.Pl D.F, v.ideal.under _ = u.asIdeal → u ∉ D.P ∧ ¬ D.nn ≤ u.asIdeal) →
  ∃ k, X.HasFlipped 𝒞 F k

def FlippedZetaForFamilyInAlgebra {B : Base J.p} (𝒞 : Coeffs B) (F : Flip B) : Prop := B.Fits →
  ∀ (D : Datum J) c (𝔊 : Loci D c) φ0 (𝓕 : FamilyThroughAnchor 𝔊 φ0) (L : LimitField J.p) (X : Family B L 𝓕.HeckeRingScalarExtension), X.IsClassicalPointFamily 𝓕 →
  D.K.fixingSubgroup ≤ F.k.toSubgroup →
  (∀ v ∈ F.mixed, ∀ u : RamanujanSelberg.Pl D.F, v.ideal.under _ = u.asIdeal → u ∉ D.P ∧ ¬ D.nn ≤ u.asIdeal) →
  ∃ (k : _) (Θ : Flipped X 𝒞 F k) (β : Θ.Boundary), (∀ i, Θ.e i ∈ 𝓕.toW.range) ∧ ∀ n, ↑(β.z n) ∈ 𝓕.toW.range

end ArtinSoluble.Z
