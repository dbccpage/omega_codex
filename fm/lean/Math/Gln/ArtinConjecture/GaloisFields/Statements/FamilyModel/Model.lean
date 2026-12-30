import Gln.ArtinConjecture.SolubleLayers.Main.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.Main.HeckeAlgebraModel
import Gln.ArtinConjecture.SolubleLayers.Main.FamilySlice
import Gln.ArtinConjecture.SolubleLayers.Main.LargeScalars
set_option autoImplicit false

namespace ArtinGalois.J3
open ArtinSoluble.Main

def F_R_model : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p},
  FamilyTheorems → Bz.Fits → ∀ {S : ArtinSoluble.R.Setting B.p}, G.Fits S → Nonempty (G.Model Bz)

def F_R_model_X : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p},
  FamilyTheorems → Bz.Fits → ∀ {S : ArtinSoluble.R.Setting B.p}, G.Fits S →
  ∃ X : ArtinSoluble.Z.Family Bz S.K G.fam.HeckeRingScalarExtension, X.IsClassicalPointFamily G.fam ∧ X.S₀ = S.pR

def F_R_model_Y : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p},
  FamilyTheorems → Bz.Fits → ∀ {S : ArtinSoluble.R.Setting B.p} (hS : G.Fits S),
  ∃ (Y : ArtinSoluble.R.Family S) (e : Y.𝕋 ≃+* G.fam.TT) (eW : Y.𝕋W ≃+* G.fam.HeckeRingScalarExtension) (eO : Y.O ≃+* c.O),
    (∀ t, eW (algebraMap Y.𝕋 Y.𝕋W t) = G.fam.toW (e t)) ∧
    (∀ v w, ArtinSoluble.Place.ofSeq B.p v ∉ S.pR → (∀ n, ArtinGalois.Fam.Lies (v n).ideal (w n)) →
      (Y.H (ArtinSoluble.Place.ofSeq B.p v)).map e.toRingHom = G.fam.FamilyHeckePolynomial w) ∧
    (∀ w, ∀ g ∈ S.K, Y.H (g • w) = Y.H w) ∧
    (∀ q : ArtinSoluble.Marked B.p, q.w ∈ S.R → q.IsOver S.K → ∃ i w τ Φ, ArtinGalois.Fam.OvR G.D i w ∧ G.Marks q w τ Φ ∧
      G.fam.IsBlk w Φ ((Y.Hplus q).map e.toRingHom) ((Y.Hminus q).map e.toRingHom) ∧
      ∃ ar ε r δ, LocalCorrespondence.IsLocalLanglandsData ar ε r ∧ ArtinGalois.Fam.IsDiamondElement c ar i w τ δ ∧ e (Y.δ q) = algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) _ δ) ∧
    (∃ ζ, G.fam.IsCen ζ ∧ ∀ (g : S.GK) (g' : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D), g.1 = g'.1 → e (Y.central g) = ζ g') ∧
    ∃ toAxisHom : S.W →ₜ* G.A.Wax, (∀ x i, (toAxisHom x).toAdd (Fin.cast hS.d i) = x.toAdd i) ∧
      (∀ t, ArtinSoluble.Iwasawa.push c.O toAxisHom (ArtinSoluble.Iwasawa.mapCoeff _ eO.toRingHom (Y.axis t)) = G.axis.α (e t)) ∧
      (∀ g ∈ S.kF, S.rot g = 0 → eO (Y.ψ 0 g) = G.A.psiIntegral c (ArtinSoluble.toAbsoluteGalois B.p g))

def F_R_hecke : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p},
  FamilyTheorems → ∀ M : G.Model Bz, ArtinSoluble.R.Hecke M.Y

def F_R_hecke_H : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p},
  FamilyTheorems → ∀ M : G.Model Bz, (∀ w ∉ M.S.pR, ∀ γ ∈ M.S.kF, M.Y.H (γ • w) = M.Y.H w) ∧ IsLocalHom M.Y.axis ∧
    (∀ w ∉ M.S.pR, ∀ φ : M.S.GK, w.IsFrob M.S.K φ → (M.Y.H w).map M.Y.axis = (M.Y.ind φ).charpolyRev)

def F_R_hecke_central : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p},
  FamilyTheorems → ∀ M : G.Model Bz, ArtinSoluble.IsCont M.Y.𝕋 (fun g => (M.Y.central g : M.Y.𝕋)) ∧
    (∀ g, M.Y.central (M.S.cK g) = (M.Y.central g)⁻¹) ∧
    (∀ w ∉ M.S.pR, ∀ φ : M.S.GK, w.IsFrob M.S.K φ → (M.Y.central φ : M.Y.𝕋) = (-1) ^ B.p * (M.Y.H w).coeff B.p)

def F_R_hecke_ψ : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p},
  FamilyTheorems → ∀ M : G.Model Bz, (∀ j, ArtinSoluble.IsCont M.Y.O (fun g : M.S.GK => (M.Y.ψ j g : M.Y.O))) ∧
    (∀ j, ∀ g ∈ M.S.kF, M.S.act g j = j → M.Y.ψ (-j) (M.S.c * g * M.S.c⁻¹) = (M.Y.ψ j g)⁻¹) ∧
    (∀ i j, i ≠ j → ∃ g ∈ M.S.K1, M.Y.ψ i g ≠ M.Y.ψ j g)

def LargeFieldHypothesesOfFamilies : Prop := ∀ {C : Cond}, FamilyTheorems → Middle C → ImpLarge C

def PartnerF : Prop := FamilyTheorems

def PartnerB2 : Prop := ∀ {B : ArtinGalois.Fam.Base} (Δ : Data B), PartB2 Δ

def PartnerB : Prop := ImpLarge .spread → ArtinGalois.BEnd.TheoremB0_3'

def PartnerA : Prop := ArtinGalois.BEnd.TheoremB0_3' → ArtinGalois.Top.W

def PartnerE : Prop := ArtinGalois.Top.W → ArtinGalois.TopX.MainTheoremsAbstractFields

def PartnerE_artin : Prop := ArtinGalois.Top.W → ArtinGalois.Top.ArtinAll ∧ ArtinGalois.Top.DedekindAll

def FamilyModelStatement : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p},
  FamilyTheorems → ArtinSoluble.Z.FamilyHasMeasures Bz → ∀ M : G.Model Bz, M.X.HasMeasures

def F_R_imports : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p},
  FamilyTheorems → ∀ M : G.Model Bz, ArtinSoluble.R.Hecke M.Y →
  (∀ b (Sl : ArtinGalois.Fam.Slice G.axis b), ∃ s : ArtinSoluble.R.SliceOf M.Y, ∀ a, s.f a = 0 ↔ Sl.s (M.eW a) = 0) → ArtinSoluble.R.Imports M.Y

def F_slice : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}
  {b : ArtinGalois.Fam.FiniteOrderDiamondBase G.D c} {M : G.Model Bz} {Sl : ArtinGalois.Fam.Slice G.axis b},
  FamilyTheorems → ArtinSoluble.Z.OneFormMeasureTheorem Bz → ArtinSoluble.C.KatzTypeMainConjecture Bz → M.X.HasMeasures → ∀ {T}, M.IsTower Sl T → ∃ s : M.Slice Sl, Truth s.X

def PartnerAuxiliaryStatement : Prop := ∀ {B : ArtinGalois.Fam.Base} {Bz : ArtinSoluble.Z.Base B.p} {Δ : Data B}, ArtinSoluble.Z.OneFormMeasureTheorem Bz → ArtinSoluble.Z.FamilyHasMeasures Bz → ArtinSoluble.Z.KatzThetaProperties Bz →
  (∀ c (G : Ground Δ c), Nonempty (G.Model Bz)) → (∀ c (G : Ground Δ c) (M : G.Model Bz), M.Reciprocity) →
  ∀ {c}, Δ.Large c → ∀ {G : Ground Δ c}, G.D.F = Δ.d9.F → ∀ M : G.Model Bz, ArtinSoluble.R.FixedPrimes M.Y

end ArtinGalois.J3
