import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ConditionalHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.CyclotomicTower.RootsOfUnityInTower
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
open DworkFamily.St (Qb Ql)
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.TameLinkPieces

theorem nfLe {A B : DworkFamily.St.Fld} [NumberField B] (h : A ≤ B) : NumberField A := by
  have : FiniteDimensional ℚ A := FiniteDimensional.of_injective
    (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion_injective h)
  exact ⟨⟩

def QEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (d11 : ReflectionTowerDatum d10) [NumberField d9.F],
  (∀ g ∈ d11.gs, ∀ n : ℕ, g ∈ DworkFamily.St.Gal (DworkFamily.St.cyc (p ^ n))) → ∃ Q : ℕ → FrobeniusTameData d11.gs, (∀ m g, (Q m).P g = d11.q g m) ∧ ∀ m, (Q m).Ok p m d9.F

def SpecializationUnramifiedAwayFromP : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) → ∀ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ →
  ∀ K' : DworkFamily.St.Fld, d9.F ≤ K' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    RegularReciprocity.St.UnrAt K' P (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁)

def Heart : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) →
  (∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
    (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
    ∀ ρ ρ', DeformationOfType S.E A S.δ S.s d9.F Q r₀ d ρ → DeformationOfType S.E A S.δ S.s d9.F Q r₀ d ρ' →
      ∃ X : GL (Fin p) A, ∀ g ∈ EventuallyGaloisSequences d9.F, ρ' g = X * ρ g * th (ultralimitQuadraticCharacter S.δ g) X⁻¹) →
  PropB8_2 d10 → d4.f.Tempered →
  ∀ Gm : Germ S.E d11.gs, Imp d9 S r₀ Q Gm → ∀ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ →
  ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L → ImpF2 d8 d9 S.E Gm K0 →
  ∃ Sm : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k ⊔ d9.F), (∀ i, ArtinGalois.Aut.Sph (Sm.f i).φ) ∧ Sm.Unitary ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ a : Multiset ℂ,
      (∀ v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F), v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F)) → ArtinGalois.Aut.IsobaricHasSatakeParameter Sm v a) ∧
      ∀ f : ℕ, DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
        ∀ g, DworkFamily.St.IsFrob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P g →
          (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val.charpoly =
            (((a.map (· ^ f)).map fun z => X - C z).prod).map d3.ι.symm.toRingHom

def UnitarySumBaseChangeStep : Prop := ∀ (F K : DworkFamily.St.Fld) [NumberField F] [NumberField K], F ≤ K → IsTotallyComplexField F →
  (F = K ∨ ∃ e, e.Prime ∧ CycExt e F K) → ∀ Sm : RamanujanSelberg.RealIsobaricSum F, Sm.Unitary → (∀ i, ArtinGalois.Aut.Sph (Sm.f i).φ) →
  ∃ Sm' : RamanujanSelberg.RealIsobaricSum K, Sm'.Unitary ∧ (∀ j, ArtinGalois.Aut.Sph (Sm'.f j).φ) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ∀ a : Multiset ℂ,
      (∀ v : RamanujanSelberg.Pl F, v.asIdeal = P.under (𝓞 F) → ArtinGalois.Aut.IsobaricHasSatakeParameter Sm v a) →
      ∃ f : ℕ, DworkFamily.St.qN K P = DworkFamily.St.qN F P ^ f ∧
        ∀ w : RamanujanSelberg.Pl K, w.asIdeal = P.under (𝓞 K) → ArtinGalois.Aut.IsobaricHasSatakeParameter Sm' w (a.map (· ^ f))

def Chain : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (K0 : DworkFamily.St.Fld), d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)] [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)], ∃ M1 : DworkFamily.St.Fld, K0 ⊔ d2.k ⊔ d9.F ≤ M1 ∧ M1 ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt ∧ IsTotallyComplexField (K0 ⊔ d2.k ⊔ d9.F) ∧ IsTotallyComplexField M1 ∧
    (K0 ⊔ d2.k ⊔ d9.F = M1 ∨ ∃ e, e.Prime ∧ CycExt e (K0 ⊔ d2.k ⊔ d9.F) M1) ∧
    (M1 = K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt ∨ ∃ e, e.Prime ∧ CycExt e M1 (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt))

def BCChain : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (K0 : DworkFamily.St.Fld), d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)] [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)] (Sm : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k ⊔ d9.F)),
  (∀ i, ArtinGalois.Aut.Sph (Sm.f i).φ) → Sm.Unitary →
  ∃ Sm' : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt), Sm'.Unitary ∧
    ∀ P : Ideal Zb, P.IsMaximal → ∀ a : Multiset ℂ,
      (∀ v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F), v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F)) → ArtinGalois.Aut.IsobaricHasSatakeParameter Sm v a) →
      ∃ f : ℕ, DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f ∧
        ∀ w : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt), w.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)) →
          ArtinGalois.Aut.IsobaricHasSatakeParameter Sm' w (a.map (· ^ f))


def F2Props {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
    {d7 : I7 d6} (d8 : I8 d7) (d9 : I9 d8) (E : Cf p) {ι : Type} (Gm : Germ E ι) (K0 : DworkFamily.St.Fld)
    [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)] (T1 Sr : Type) [CommRing T1] [IsDomain T1] [IsLocalRing T1] [CommRing Sr]
    (sT : Sr →+* T1) (sO : Sr →+* Gm.O) (u : Sr →+* MvPowerSeries ι (OE E)) (o : Sr →+* E) (t : T1 →+* Gm.O)
    (H1 : Ideal Zb → T1[X]) : Prop :=
  (letI := sT.toAlgebra; Module.Finite Sr T1) ∧ t.comp sT = sO ∧ o = Gm.pt0.comp sO ∧
    (∀ x, Gm.e (sO x) = MvPowerSeries.map (toE E) (u x)) ∧
    (∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (p : Zb) ∉ P → DworkFamily.St.qN d9.K P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
      IsRootPowerPolynomial f ((H1 P).map t) (Gm.H P)) ∧
    (∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (p : Zb) ∉ P →
      DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
      ∀ φ, DworkFamily.St.IsFrob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P φ →
      IsRootPowerPolynomial f (((H1 P).map (Gm.pt0.comp t)).map (algebraMap E (AutomorphyLiftingStatement.Ql p)))
        (Finset.univ.val.map fun a => X - C ((d8.ψ ((d8.s a)⁻¹ * φ⁻¹ * d8.s a)).val 0 0 : AutomorphyLiftingStatement.Ql p)).prod) ∧
    ∀ y : T1 →+* AutomorphyLiftingStatement.Ql p, y.comp sT = (algebraMap E (AutomorphyLiftingStatement.Ql p)).comp o → ∃ Sm : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k ⊔ d9.F),
      ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F)), P.IsMaximal → (p : Zb) ∉ P →
        v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F)) → ∃ a, ArtinGalois.Aut.IsobaricHasSatakeParameter Sm v a ∧
          (H1 P).map y = ((a.map fun z => X - C z).prod).map d3.ι.symm.toRingHom

def Rigid {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
    {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8) {d10 : AuxiliaryFieldDatum d9} (S : NewtonLiftingData p) (r₀ : Rep p (OE S.E)) (d11 : ReflectionTowerDatum d10)
    (Q : ℕ → FrobeniusTameData d11.gs) : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
    (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
    ∀ ρ ρ', DeformationOfType S.E A S.δ S.s d9.F Q r₀ d ρ → DeformationOfType S.E A S.δ S.s d9.F Q r₀ d ρ' →
      ∃ X : GL (Fin p) A, ∀ g ∈ EventuallyGaloisSequences d9.F, ρ' g = X * ρ g * th (ultralimitQuadraticCharacter S.δ g) X⁻¹

def PointX1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) → Rigid d9 S r₀ d11 Q →
  PropB8_2 d10 → ∀ Gm : Germ S.E d11.gs, Imp d9 S r₀ Q Gm → ∀ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ →
  ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ (T1 Sr : Type) [CommRing T1] [IsDomain T1] [IsLocalRing T1] [CommRing Sr] (sT : Sr →+* T1) (sO : Sr →+* Gm.O)
    (u : Sr →+* MvPowerSeries d11.gs (OE S.E)) (o : Sr →+* S.E) (t : T1 →+* Gm.O) (H1 : Ideal Zb → T1[X]),
  F2Props d8 d9 S.E Gm K0 T1 Sr sT sO u o t H1 →
  ∃ y : T1 →+* AutomorphyLiftingStatement.Ql p, y.comp sT = (algebraMap S.E (AutomorphyLiftingStatement.Ql p)).comp o ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ f : ℕ,
      DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
      ∀ φ, DworkFamily.St.IsFrob (d9.K ⊔ d6.Mt) P φ → IsRootPowerPolynomial f ((H1 P).map y) (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ φ⁻¹).val.charpoly

def RootsStep : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → d4.f.Tempered → ∀ {ι : Type} (Gm : Germ S.E ι)
  (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ (T1 Sr : Type) [CommRing T1] [IsDomain T1] [IsLocalRing T1] [CommRing Sr] (sT : Sr →+* T1) (sO : Sr →+* Gm.O)
    (u : Sr →+* MvPowerSeries ι (OE S.E)) (o : Sr →+* S.E) (t : T1 →+* Gm.O) (H1 : Ideal Zb → T1[X]),
  F2Props d8 d9 S.E Gm K0 T1 Sr sT sO u o t H1 →
  ∀ y : T1 →+* AutomorphyLiftingStatement.Ql p, y.comp sT = (algebraMap S.E (AutomorphyLiftingStatement.Ql p)).comp o →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ f : ℕ,
      DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
      ∀ φ, DworkFamily.St.IsFrob (d9.K ⊔ d6.Mt) P φ → IsRootPowerPolynomial f ((H1 P).map y) (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ φ⁻¹).val.charpoly) →
  ∃ Sm : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k ⊔ d9.F), (∀ i, ArtinGalois.Aut.Sph (Sm.f i).φ) ∧ Sm.Unitary ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ a : Multiset ℂ,
      (∀ v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F), v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F)) → ArtinGalois.Aut.IsobaricHasSatakeParameter Sm v a) ∧
      ∀ f : ℕ, DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
        ∀ g, DworkFamily.St.IsFrob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P g →
          (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val.charpoly =
            (((a.map (· ^ f)).map fun z => X - C z).prod).map d3.ι.symm.toRingHom


open scoped Classical
open ArtinGalois.Data ArtinGalois.Newton
def TameEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : DworkFamily.St.Fld) [NumberField F] (P : Ideal DworkFamily.St.Zb), P.IsMaximal →
  (p : DworkFamily.St.Zb) ∉ P → ∃ τ, TameGen p F P τ

end ArtinGaloisProofs.TameLinkPieces


namespace ArtinGalois.BNodes34
def TameEx : Prop := ArtinGaloisProofs.TameLinkPieces.TameEx
def PointX1 : Prop := ArtinGaloisProofs.TameLinkPieces.PointX1
def RootsStep : Prop := ArtinGaloisProofs.TameLinkPieces.RootsStep
def LinkOfTamePieces : Prop := ArtinGaloisProofs.TameLinkPieces.TameEx → ArtinGaloisProofs.TameLinkPieces.PointX1 → ArtinGaloisProofs.TameLinkPieces.RootsStep → ArtinGalois.AutomorphyLiftingGlobalData.MuIn → ArtinGalois.BNodes3.LinkUnderCondition
end ArtinGalois.BNodes34
