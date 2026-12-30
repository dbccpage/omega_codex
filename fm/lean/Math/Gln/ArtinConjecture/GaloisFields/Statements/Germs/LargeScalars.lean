import Gln.ArtinConjecture.GaloisFields.Statements.Germs.ContinuousJetModels
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.Fam
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground Cond Middle)
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.IntegralGermMap

def H1G {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (Gr : Ground Δ c) (K0 : DworkFamily.St.Fld)
    [NumberField ↥(K0 ⊔ Δ.d2.k ⊔ Δ.d9.F)] : Prop :=
  ∀ φ1, Gr.A.IsDesc (K0 ⊔ Δ.d2.k ⊔ Δ.d9.F) φ1 → ∀ (w : RamanujanSelberg.Pl ↥(K0 ⊔ Δ.d2.k ⊔ Δ.d9.F)) a i,
    (B.p : 𝓞 ↥(K0 ⊔ Δ.d2.k ⊔ Δ.d9.F)) ∉ w.asIdeal → SatAt w φ1 a → (hp B a).coeff i ∈ Oof B c.Ep

def H2G {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (Gr : Ground Δ c) (K0 : DworkFamily.St.Fld) : Prop :=
  ∀ z : DworkFamily.St.Ql B.p, z ^ (DworkFamily.St.Gal Gr.D.K).relIndex (DworkFamily.St.Gal (K0 ⊔ Δ.d2.k ⊔ Δ.d9.F)) = 1 → z ∈ Oof B c.Ep

def LargeF2 {B : ArtinGalois.Fam.Base} (Δ : Data B) (c : ArtinGalois.Fam.Coef B) : Prop :=
  ∀ Gr : Ground Δ c, Gr.D.F = Δ.d9.F → ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ Δ.d2.k ⊔ Δ.d9.F)],
    Δ.d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 Δ.d1.L → H1G Gr K0 ∧ H2G Gr K0

def IsIntegralGermMap (U : At) (V : GermData U) : Prop :=
  ∀ s : WeightDiamondIwasawaAlgebra U.Gr.D U.c, ∃ u, V.j (V.g (algebraMap (WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.TT s)) = MvPowerSeries.map (toE U.S.E) u

def DescAt (U : At) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)] : Prop :=
  ∀ φ1, U.Gr.A.IsDesc (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) φ1 → ∀ (P : Ideal DworkFamily.St.Zb) (f : ℕ)
    (w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) (a : Multiset ℂ), P.IsMaximal → (U.B.p : DworkFamily.St.Zb) ∉ P →
    w.asIdeal = P.under (𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) →
    DworkFamily.St.qN (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ U.Δ.d6.Mt) P = DworkFamily.St.qN (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) P ^ f →
    ∀ φ, DworkFamily.St.IsFrob (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ U.Δ.d6.Mt) P φ → SatAt w φ1 a →
    IsRootPowerPolynomial f (reflect U.Gr.D.N (hp U.B a))
      (Finset.univ.val.map fun a => X - C ((U.Δ.d8.ψ ((U.Δ.d8.s a)⁻¹ * φ⁻¹ * U.Δ.d8.s a)).val 0 0 :
        DworkFamily.St.Ql U.B.p)).prod

def ImpAt_F2c : Prop := ∀ (U : At) (V : GermData U) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)],
  U.Δ.d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 U.Δ.d1.L → H1G U.Gr K0 → H2G U.Gr K0 → IsIntegralGermMap U V → DescAt U K0 →
  ImpF2 U.Δ.d8 U.Δ.d9 U.S.E (GermOf U V) K0

def GermMapIntegral : Prop := ∀ (U : At) (V : GermData U), IsIntegralGermMap U V

def ImpAt_desc : Prop := ArtinGalois.Fam.DescentsExistUnique → ∀ (U : At) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)],
  U.Δ.d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 U.Δ.d1.L → DescAt U K0

def ImpAtC2 : Prop := ∀ (B : ArtinGalois.Fam.Base) (Δ : Data B), FamilyTheorems → ArtinGalois.Fam.DescentsExistUnique → MiddleAt Δ →
  ∀ c : ArtinGalois.Fam.Coef B, Δ.Large c → LargeF2 Δ c →
  ∀ (S : NewtonLiftingData B.p) x₀ x₁ r₀ r₁, c.Ep ≤ S.E → ArtinGalois.BMid.AtData Δ.d10 S x₀ x₁ r₀ r₁ →
  ∀ (Q : ℕ → FrobeniusTameData Δ.d11.gs), (∀ m g, (Q m).P g = Δ.d11.q g m) → (∀ m, (Q m).Ok B.p m Δ.d9.F) →
  ∃ Gm : Germ S.E Δ.d11.gs, ArtinGalois.BNodes33.ContinuousDeformationInputs Δ.d9 S r₀ Q Gm ∧
    ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ Δ.d2.k ⊔ Δ.d9.F)], Δ.d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 Δ.d1.L →
      ImpF2 Δ.d8 Δ.d9 S.E Gm K0

def LargeScalarJetModelAssembly : Prop := ImpAt_G → ImpAt_F1 → ArtinGalois.ContinuousJetModels.ContinuousJetLiftExists → ImpAt_pol → JetFrobeniusPolynomialsAgree → ImpAt_D → ImpAt_F2c →
  GermMapIntegral → ImpAt_desc → ImpAtC2

def ExistsLargeScalarField : Prop := FamilyTheorems → ∀ (B : ArtinGalois.Fam.Base) (d1 : I1) (d2 : I2 d1) (d3 : I3 B.p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), (∀ x, ArtinSoluble.Qb.toC x = d3.ι (d3.j x)) →
  ∃ E₀ : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p), FiniteDimensional ℚ_[B.p] E₀ ∧
    ∀ Δ : Data B, Δ.d1 = d1 → HEq Δ.d2 d2 → HEq Δ.d3 d3 → HEq Δ.d4 d4 → HEq Δ.d5 d5 → HEq Δ.d6 d6 → HEq Δ.d7 d7 →
      HEq Δ.d8 d8 → HEq Δ.d9 d9 → ∀ c : ArtinGalois.Fam.Coef B, E₀ ≤ c.Ep → LargeF2 Δ c

def LargeScalarsOfScalarField : Prop := ArtinGalois.LargeScalars.DataEx → ArtinGalois.LargeScalars.LargeEx → ExistsLargeScalarField → ImpAtC2 →
  ∀ C : Cond, FamilyTheorems → ArtinGalois.Fam.DescentsExistUnique → Middle C → ArtinGalois.BNodes33.ImpLargeC C

end ArtinGalois.IntegralGermMap
