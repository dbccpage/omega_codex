import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ConditionalHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings

set_option autoImplicit false

open scoped Classical NumberField Matrix Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3
open ArtinSoluble.Main (Cond)
open Filter
noncomputable section
namespace ArtinGalois.BNodes33
variable {p : ℕ} [Fact p.Prime]

structure IsContinuousTameTypeDeformation (E : Cf p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra E A] (δ s : Qb) (F : Fld) {ι : Type} (Q : ℕ → FrobeniusTameData ι)
    (r0 : Rep p (OE E)) (d : ι → A) (ρ : (ℕ → G) → GL (Fin p) A) : Prop where
  model : ∃ (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A) (ρ₀ : (ℕ → G) → GL (Fin p) A₀.R),
    (∀ o : OE E, f (algebraMap (OE E) A₀.R o) = algebraMap E A ⟨o, o.2.1⟩) ∧
    Module.Finite (OE E) (A₀.R ⧸ RingHom.ker f) ∧ LimLift p δ s F Q ρ₀ ∧
    (∀ g ∈ EventuallyGaloisSequences F, ρ g = Matrix.GeneralLinearGroup.map f (ρ₀ g)) ∧
    ∀ i, ∃ e₀, IsProj (ρ₀ fun n => (Q n).φ i) e₀ ∧ (ρ fun n => (Q n).τ i).val = 1 + (d i - 1) • e₀.map f
  red : ∀ g ∈ EventuallyGaloisSequences F, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE E,
    o - (r0 (g n)).val a b ∈ Ideal.span {(p : OE E) ^ j} ∧
    (ρ g).val a b - algebraMap E A ⟨o, o.2.1⟩ ∈ IsLocalRing.maximalIdeal A
  crys : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt E A F P fun g => ρ fun _ => g


structure IsContinuousIntegralSeedLift (S : NewtonLiftingData p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A] {ι : Type} (Q : ℕ → FrobeniusTameData ι)
    (r₀ : Rep p (OE S.E)) (d : ι → A) (ρ : (ℕ → G) → GL (Fin p) A) : Prop where
  model : ∃ (A₀ : CompleteNoetherianLocalAlgebra S.E) (f : A₀.R →+* A) (ρ₀ : (ℕ → G) → GL (Fin p) A₀.R),
    (∀ o : OE S.E, f (algebraMap (OE S.E) A₀.R o) = algebraMap S.E A ⟨o, o.2.1⟩) ∧
    Module.Finite (OE S.E) (A₀.R ⧸ RingHom.ker f) ∧ IsContinuousLimitLift S Q ρ₀ ∧
    (∀ g ∈ EventuallyGaloisSequences (kF S.δ S.F), ρ g = Matrix.GeneralLinearGroup.map f (ρ₀ g)) ∧
    ∀ i, ∃ e₀, IsProj (ρ₀ fun n => (Q n).φ i) e₀ ∧ (ρ fun n => (Q n).τ i).val = 1 + (d i - 1) • e₀.map f
  red : ∀ g ∈ EventuallyGaloisSequences (kF S.δ S.F), ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE S.E,
    o - (r₀ (g n)).val a b ∈ Ideal.span {(p : OE S.E) ^ j} ∧
    (ρ g).val a b - algebraMap S.E A ⟨o, o.2.1⟩ ∈ IsLocalRing.maximalIdeal A


section data
variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7}
  {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}
structure ContinuousDeformationInputs (d9 : I9 d8) (S : NewtonLiftingData p) (r₀ : Rep p (OE S.E)) {ι : Type} (Q : ℕ → FrobeniusTameData ι) (Gm : Germ S.E ι) : Prop where
  jets : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ π : Gm.O →ₐ[S.E] A,
    Function.Surjective π → ∃ ρ : (ℕ → G) → GL (Fin p) A, IsContinuousIntegralSeedLift S A Q r₀ (fun i => π (Gm.δ i)) ρ ∧
      (∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → ∃ X : GL (Fin p) A, ∀ g ∈ EventuallyGaloisSequences (kF S.δ S.F),
        ρ ((fun _ => c') * g * fun _ => c') = X * inverseTranspose₆ (ρ g) * X⁻¹) ∧
      (∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (p : Zb) ∉ P → DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN d9.K P ^ f →
        ∀ φ, IsFrob d9.K P φ → ∃ Hf : A[X], IsRootPowerPolynomial f ((Gm.H P).map π.toRingHom) Hf ∧
          IsRootPowerPolynomial f (ρ fun _ => φ⁻¹).val.charpoly Hf) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt S.E A d9.K P fun g => ρ fun _ => g


def PropB8_2c (d10 : AuxiliaryFieldDatum d9) : Prop := ∀ (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  ∀ Gm : Germ S.E d11.gs, ContinuousDeformationInputs d9 S r₀ Q Gm →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ π : Gm.O →ₐ[S.E] A, Function.Surjective π →
  ∃ ρ, IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ (fun i => π (Gm.δ i)) ρ ∧
    ∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (p : Zb) ∉ P → DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN d9.K P ^ f →
      ∀ φ, IsFrob (d9.K ⊔ d6.Mt) P φ → IsRootPowerPolynomial f ((Gm.H P).map π.toRingHom) (ρ fun _ => φ⁻¹).val.charpoly

end data
def LemmaB8_1Lc (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
    ∃ X : GL (Fin p) A, ∀ g ∈ EventuallyGaloisSequences d9.F, ρ' g = X * ρ g * th (ultralimitQuadraticCharacter S.δ g) X⁻¹


def ImpLargeC (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → (∀ x, ArtinSoluble.Qb.toC x = d3.ι (d3.j x)) →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E →
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) → ∃ Gm : ArtinGalois.BImp.Germ S.E d11.gs, ContinuousDeformationInputs d9 S r₀ Q Gm ∧
    ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L → ImpF2 d8 d9 S.E Gm K0


def ContinuousPolarizedExtension : Prop := PolExt → ArtinGalois.BNodes.ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ d9 d10 => PropB2_4 d9 d10) →
  ArtinGalois.BNodes.ForAllGlobalDataNine (fun _ _ _ _ _ _ _ _ _ _ d9 => CExists d9 ∧ AxisExist d9) →
  ArtinGalois.BNodes.ForAllGlobalDataTen fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2c d10
def LinkOfContinuousRigidity : Prop := ∀ C : Cond, LinkedTempered → ImpLargeC C → LemmaB8_1Lc C →
  ArtinGalois.BNodes.ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2c d10) → ArtinGalois.Newton.TheoremB7_4 → ArtinGalois.BMid.FullAll → DataExist →
  RegularReciprocity.St.LocalComponentsWellDefined → ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂ → ArtinGalois.BEnd.InCycBC → PropB8_3L C
def ImpWeak : Prop := ∀ C : Cond, ImpLargeC C → ArtinSoluble.Main.ImpLarge C
end ArtinGalois.BNodes33
