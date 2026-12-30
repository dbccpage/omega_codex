import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeBound
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground Cond Middle)
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.ContinuousJetModels

def ContinuousJetLiftExists : Prop := ∀ (U : At) (V : GermData U), Jets U V fun A _ _ _ π =>
  ∃ ρ, IsRhoOf U V π ρ ∧ ArtinGalois.BNodes33.IsContinuousIntegralSeedLift U.S A U.Q U.r₀ (fun i => π ((GermOf U V).δ i)) ρ

def IntegralRepOfContinuousLattice : Prop := ImpAt_ex → JetProjectorUpToConjugation → ImpAt_latticec → ContinuousJetLiftExists

def ImpAtC : Prop := ∀ (B : ArtinGalois.Fam.Base) (Δ : Data B), FamilyTheorems → MiddleAt Δ → ∀ c : ArtinGalois.Fam.Coef B, Δ.Large c →
  ∀ (S : NewtonLiftingData B.p) x₀ x₁ r₀ r₁, c.Ep ≤ S.E → ArtinGalois.BMid.AtData Δ.d10 S x₀ x₁ r₀ r₁ →
  ∀ (Q : ℕ → FrobeniusTameData Δ.d11.gs), (∀ m g, (Q m).P g = Δ.d11.q g m) → (∀ m, (Q m).Ok B.p m Δ.d9.F) →
  ∃ Gm : Germ S.E Δ.d11.gs, ArtinGalois.BNodes33.ContinuousDeformationInputs Δ.d9 S r₀ Q Gm ∧
    ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ Δ.d2.k ⊔ Δ.d9.F)], Δ.d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 Δ.d1.L →
      ImpF2 Δ.d8 Δ.d9 S.E Gm K0

def ContinuousJetModelAssembly : Prop := ImpAt_G → ImpAt_F1 → ContinuousJetLiftExists → ImpAt_pol → JetFrobeniusPolynomialsAgree → ImpAt_D → ImpAt_F2 → ImpAtC

def LargeScalarsOfContinuousJets : Prop := ArtinGalois.LargeScalars.DataEx → ArtinGalois.LargeScalars.LargeEx → ImpAtC → ∀ C : Cond, FamilyTheorems → Middle C → ArtinGalois.BNodes33.ImpLargeC C

end ArtinGalois.ContinuousJetModels
