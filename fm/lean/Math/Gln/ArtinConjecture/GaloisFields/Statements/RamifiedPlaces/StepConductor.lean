import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalLanglandsHypotheses
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.StepConductorPieces
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

abbrev pv {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K) : RamanujanSelberg.Pl F :=
  w.under (𝓞 F)

def ConductorDirectSum : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (k : ℕ) (d : Fin k → ℕ)
  (V : ∀ i, WD x (d i)) (N : ℕ) (U : WD x N), WD.IsSum V 0 U → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U = ∑ i, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (V i)

def TwistB : Prop := ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n : ℕ)
  (χ : WD x 1), ∃ c : ℕ, ∀ (V : WD x n) (U : WD x (n * 1)), V.IsTensorProductWD χ U →
    ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U : ℤ) - ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V).natAbs ≤ c

def ConductorInduction : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K)
  (e : LocalCorrespondence.Ext (lf (pv (F := F) w)) (lf w)), e.Over → ∀ m p : ℕ, ∃ c : ℕ,
  ∀ (V' : WD (lf w) m) (V : WD (lf (pv (F := F) w)) p), WD.IsInd (ι := Unit) (fun _ => e) (fun _ => V') V →
    ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V : ℤ) - (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V').natAbs ≤ c

def ConductorBoundOfGammaFactors : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (N : ℕ), ∃ c : ℕ,
  ∀ (D : LocalCorrespondence.Ms x) (Φ : x.W) (U U' V V' : WD x N), LocalCorrespondence.LF.deg Φ = -1 →
    (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) → U.IsDual U' → V.IsDual V' →
    (∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)) →
    ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U : ℤ) - ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V).natAbs ≤ c

def BaseChangeBaseCase : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.BaseChangeIntermediate.Base

def TwistedIsobaricSumNear : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.Main → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  IsTotallyComplex F → IsGalois F K → (Module.finrank F K).Prime →
  ∃ (η : Fin (Module.finrank F K) → RamanujanSelberg.Form F) (c : Fin (Module.finrank F K) → Fam F),
    (∀ j, (η j).n = 1 ∧ Sph (η j).φ ∧ OfForm r (η j) (c j) ∧ (c j).n = 1) ∧
    ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F) (X : Fam K), IsSum A → IsSum A' →
      EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X →
      ∃ (B : RamanujanSelberg.RealIsobaricSum F) (Φ θ : Fam F) (ζ : Fin (Module.finrank F K) → Fam F), IsSum B ∧ OfSum r B Φ ∧ Ind X θ ∧
        ArtinGalois.Par.Near θ Φ ∧ X.n = φ.n ∧ (∀ j, IsTensorFamily₃ φ (c j) (ζ j)) ∧ ∀ v, WD.IsSum (fun j => (ζ j).fin v) 0 (Φ.fin v)

def InductionSumFamilyLocalMatch : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.Main → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (A' : RamanujanSelberg.RealIsobaricSum K) (X : Fam K) (θ : Fam F) (B : RamanujanSelberg.RealIsobaricSum F) (Φ : Fam F), IsSum A' → OfSum r A' X → Ind X θ →
  IsSum B → OfSum r B Φ → ArtinGalois.Par.Near θ Φ → ∀ v : RamanujanSelberg.Pl F, ∃ (h : θ.n = Φ.n) (Θ' Ψ' : WD (lf v) Φ.n) (D : LocalCorrespondence.Ms (lf v))
    (Φ₀ : (lf v).W), (h ▸ θ.fin v : WD (lf v) Φ.n).IsDual Θ' ∧ (Φ.fin v).IsDual Ψ' ∧ LocalCorrespondence.LF.deg Φ₀ = -1 ∧
    (∀ m : ℤ, (∀ y : (lf v).K, ‖y‖ ≤ ((lf v).q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
    ∀ s, (h ▸ θ.fin v : WD (lf v) Φ.n).eps ε Φ₀ D.ψ s * (h ▸ θ.fin v : WD (lf v) Φ.n).WeilDeligneLFactorInv Φ₀ s * Ψ'.WeilDeligneLFactorInv Φ₀ (1 - s) =
      (Φ.fin v).eps ε Φ₀ D.ψ s * (Φ.fin v).WeilDeligneLFactorInv Φ₀ s * Θ'.WeilDeligneLFactorInv Φ₀ (1 - s)

def StepCondC2 : Prop := ConductorDirectSum → TwistB → ConductorInduction → ConductorBoundOfGammaFactors → BaseChangeBaseCase → TwistedIsobaricSumNear → InductionSumFamilyLocalMatch → ArtinGalois.TopFieldLocalInputs.StepCondC
end ArtinGalois.StepConductorPieces
