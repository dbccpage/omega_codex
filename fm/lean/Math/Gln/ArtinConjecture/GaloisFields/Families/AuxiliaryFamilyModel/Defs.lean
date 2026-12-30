import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.Model
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings
open ArtinSoluble.Main IsLocalRing Polynomial

def RingsT : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (G : Ground Δ c), FamilyTheorems →
  ∃ h : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal G.fam.TT, CharZero G.fam.TT ∧ Nonempty (ℤ_[B.p] →+* G.fam.TT) ∧
    (haveI := h; CharP (ResidueField G.fam.TT) B.p ∧ Finite (ResidueField G.fam.TT))

def RingsW : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (G : Ground Δ c), FamilyTheorems →
  ArtinSoluble.CA.IsCNL G.fam.HeckeRingScalarExtension ∧ IsLocalHom G.fam.toW ∧ Function.Injective G.fam.toW

def RingsO : Prop := ∀ {B : ArtinGalois.Fam.Base} (c : ArtinGalois.Fam.Coef B), FamilyTheorems →
  ∃ h : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal c.O, CharZero c.O ∧ (haveI := h; CharP (ResidueField c.O) B.p)

def HeckePolynomialOnPlaces : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (G : Ground Δ c), FamilyTheorems →
  ∀ {S : ArtinSoluble.R.Setting B.p}, G.Fits S → ∃ H : ArtinSoluble.Place B.p → G.fam.TT[X],
    (∀ v w, ArtinSoluble.Place.ofSeq B.p v ∉ S.pR → (∀ n, ArtinGalois.Fam.Lies (v n).ideal (w n)) → H (ArtinSoluble.Place.ofSeq B.p v) = G.fam.FamilyHeckePolynomial w) ∧
    (∀ w, ∀ g ∈ S.K, H (g • w) = H w)

def MarksEx : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (G : Ground Δ c), FamilyTheorems →
  ∀ {S : ArtinSoluble.R.Setting B.p}, G.Fits S → ∀ q : ArtinSoluble.Marked B.p, q.w ∈ S.R → q.IsOver S.K →
    ∃ i w τ Φ, ArtinGalois.Fam.OvR G.D i w ∧ G.Marks q w τ Φ

def HeckeToWeightInjective : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (G : Ground Δ c), FamilyTheorems →
  Function.Injective G.fam.toW

def PsiEx : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (G : Ground Δ c), FamilyTheorems →
  ∀ {S : ArtinSoluble.R.Setting B.p}, G.Fits S → ∃ ψ : ZMod B.p → ArtinSoluble.𝔾 B.p → c.Oˣ,
    (∀ j, ∀ g ∈ S.kF, ∀ h ∈ S.kF, ψ j (g * h) = ψ (S.act h j) g * ψ j h) ∧
    ∀ g ∈ S.kF, S.rot g = 0 → (ψ 0 g : c.O) = G.A.psiIntegral c (ArtinSoluble.toAbsoluteGalois B.p g)

end ArtinGaloisProofs.DeformationModelRings
