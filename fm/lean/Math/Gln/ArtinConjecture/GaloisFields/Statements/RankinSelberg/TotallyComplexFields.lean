import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalRankBound
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.DeepPlaceCyclicExtension

def CycExTC : Prop := ArtinGalois.Pair.AllExt fun F K _ _ _ _ _ => IsTotallyComplex F → IsGalois F K → IsCyclic (K ≃ₐ[F] K) →
  ∀ f : RamanujanSelberg.Form F, ArtinGalois.Aut.Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, ArtinGalois.Aut.IsExactBaseChange f S

def NormalExt {x z : LocalCorrespondence.LF} (i₀ : LocalCorrespondence.Ext x z) : Prop :=
  ∀ (w' : z.W) (w g : x.W), i₀.Im w' w → ∃ w'' : z.W, i₀.Im w'' (g * w * g⁻¹)

def Compat {x y z : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (i : LocalCorrespondence.Ext y z) (i₀ : LocalCorrespondence.Ext x z) : Prop :=
  ∀ (w'' : z.W) (w' : y.W) (w : x.W), i.Im w'' w' → j.Im w' w → i₀.Im w'' w

def DistChars {z : LocalCorrespondence.LF} {n : ℕ} (Y : LocalCorrespondence.WD z n) : Prop := Y.N = 0 ∧
  ∃ χ : Fin n → (z.W →* ℂˣ), Function.Injective χ ∧
    ∃ X : GL (Fin n) ℂ, ∀ w, Y.ρ w * X.val = X.val * Matrix.diagonal fun a => ((χ a w : ℂˣ) : ℂ)

def BCDeepW : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → CycExTC →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N →
  ∃ (E : RamanujanSelberg.Pl k → LocalCorrespondence.LF) (i₀ : ∀ w : RamanujanSelberg.Pl k, LocalCorrespondence.Ext (LocalCorrespondence.lf w) (E w)), (∀ w, NormalExt (i₀ w)) ∧
  ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
    ∃ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, ArtinGalois.Aut.Sph (SK.f i).φ) ∧ ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK ∧
      ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ f : RamanujanSelberg.Form k, Tw.Member e t f →
      ∀ w ∈ Tw.Sd, ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n, ArtinGalois.Aut.Loc w f.φ σ →
      (∃ Y : LocalCorrespondence.WD (E w) f.n, LocalCorrespondence.WD.IsRes (i₀ w) (r _ f.n σ) Y ∧ DistChars Y) ∧
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
      ∀ (u : RamanujanSelberg.Pl K) (j : LocalCorrespondence.Ext (LocalCorrespondence.lf w) (LocalCorrespondence.lf u)), u.under (𝓞 k) = w → j.Over →
        ∃ (V : LocalCorrespondence.WD (LocalCorrespondence.lf u) f.n) (i : LocalCorrespondence.Ext (LocalCorrespondence.lf u) (E w)), ArtinGalois.Aut.IsobaricHasFiniteParameter r u SK V ∧ Compat j i (i₀ w) ∧
          ∀ Y : LocalCorrespondence.WD (E w) f.n, LocalCorrespondence.WD.IsRes (i₀ w) (r _ f.n σ) Y → LocalCorrespondence.WD.IsRes i V Y)

def LocRankW : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (x y z : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (j : LocalCorrespondence.Ext x y) (i : LocalCorrespondence.Ext y z) (i₀ : LocalCorrespondence.Ext x z)
  (V : LocalCorrespondence.WD y n) (Y : LocalCorrespondence.WD z n), (r x n σ).Irr → NormalExt i₀ → Compat j i i₀ → LocalCorrespondence.WD.IsRes i₀ (r x n σ) Y →
  DistChars Y → LocalCorrespondence.WD.IsRes i V Y → ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (U : ∀ i, LocalCorrespondence.WD y (d i)) (s : ι → ℂ),
  LocalCorrespondence.WD.IsSum U s V → ∀ i, 0 < d i → n ≤ j.deg * d i

def EntRankArithW : Prop := CycExTC → BCDeepW → LocRankW → ArtinGalois.EntirenessBoundedConductor.EllLoc → ArtinGalois.EntirenessBoundedConductor.EntRankArith
end ArtinGalois.DeepPlaceCyclicExtension
