import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.DeformationType

set_option autoImplicit false

open scoped Matrix Classical Polynomial NumberField
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton Filter ArtinGalois.Data ArtinGalois.B8
noncomputable section
namespace ArtinGalois.BImp
variable {p : ℕ} [Fact p.Prime]

def IsRootPowerPolynomial {A : Type} [CommRing A] (f : ℕ) (H G : A[X]) : Prop :=
  ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) A), M.charpoly = H ∧ (M ^ f).charpoly = G

structure Germ (E : Cf p) (ι : Type) where
  O : Type
  [cr : CommRing O]
  [loc : IsLocalRing O]
  [alg : Algebra E O]
  e : O ≃ₐ[E] MvPowerSeries ι E
  δ : ι → O
  hδ : ∀ i, e (δ i) = 1 + MvPowerSeries.X i
  H : Ideal Zb → O[X]
attribute [instance] Germ.cr Germ.loc Germ.alg

section data
variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7}
  {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

def Germ.pt0 {E : Cf p} {ι : Type} (Gm : Germ E ι) : Gm.O →+* E :=
  (MvPowerSeries.constantCoeff (σ := ι) (R := E)).comp Gm.e.toRingEquiv.toRingHom

def toE (E : Cf p) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
structure IsContinuousLimitLift (S : NewtonLiftingData p) {A ι : Type} [CommRing A] (Q : ℕ → FrobeniusTameData ι) (ρ : (ℕ → G) → GL (Fin p) A) : Prop where
  hom : ∀ a ∈ EventuallyGaloisSequences (kF S.δ S.F), ∀ b ∈ EventuallyGaloisSequences (kF S.δ S.F), ρ (a * b) = ρ a * ρ b
  lev : ∀ j : ℕ, ∃ σ : ℕ → Rep p (A ⧸ Ring.jacobson A ^ j),
    (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), IsLift S.δ S.s (kF S.δ S.F) (σ n) ∧
      UnrOff S.δ (kF S.δ S.F) ((Q n).S p S.F) (σ n)) ∧
    ∀ g ∈ EventuallyGaloisSequences (kF S.δ S.F), ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _) (ρ g) = σ n (g n)
structure IsIntegralSeedLift (S : NewtonLiftingData p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A] {ι : Type} (Q : ℕ → FrobeniusTameData ι)
    (r₀ : Rep p (OE S.E)) (d : ι → A) (ρ : (ℕ → G) → GL (Fin p) A) : Prop where
  model : ∃ (A₀ : CompleteNoetherianLocalAlgebra S.E) (f : A₀.R →+* A) (ρ₀ : (ℕ → G) → GL (Fin p) A₀.R),
    (∀ o : OE S.E, f (algebraMap (OE S.E) A₀.R o) = algebraMap S.E A ⟨o, o.2.1⟩) ∧ IsContinuousLimitLift S Q ρ₀ ∧
    (∀ g ∈ EventuallyGaloisSequences (kF S.δ S.F), ρ g = Matrix.GeneralLinearGroup.map f (ρ₀ g)) ∧
    ∀ i, ∃ e₀, IsProj (ρ₀ fun n => (Q n).φ i) e₀ ∧ (ρ fun n => (Q n).τ i).val = 1 + (d i - 1) • e₀.map f
  red : ∀ g ∈ EventuallyGaloisSequences (kF S.δ S.F), ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE S.E,
    o - (r₀ (g n)).val a b ∈ Ideal.span {(p : OE S.E) ^ j} ∧
    (ρ g).val a b - algebraMap S.E A ⟨o, o.2.1⟩ ∈ IsLocalRing.maximalIdeal A

structure Imp (d9 : I9 d8) (S : NewtonLiftingData p) (r₀ : Rep p (OE S.E)) {ι : Type} (Q : ℕ → FrobeniusTameData ι) (Gm : Germ S.E ι) : Prop where
  jets : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ π : Gm.O →ₐ[S.E] A,
    Function.Surjective π → ∃ ρ : (ℕ → G) → GL (Fin p) A, IsIntegralSeedLift S A Q r₀ (fun i => π (Gm.δ i)) ρ ∧
      (∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → ∃ X : GL (Fin p) A, ∀ g ∈ EventuallyGaloisSequences (kF S.δ S.F),
        ρ ((fun _ => c') * g * fun _ => c') = X * inverseTranspose₆ (ρ g) * X⁻¹) ∧
      (∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (p : Zb) ∉ P → DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN d9.K P ^ f →
        ∀ φ, IsFrob d9.K P φ → ∃ Hf : A[X], IsRootPowerPolynomial f ((Gm.H P).map π.toRingHom) Hf ∧
          IsRootPowerPolynomial f (ρ fun _ => φ⁻¹).val.charpoly Hf) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt S.E A d9.K P fun g => ρ fun _ => g

structure ImpF2 (d8 : I8 d7) (d9 : I9 d8) (E : Cf p) {ι : Type} (Gm : Germ E ι) (K0 : Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)] :
    Prop where
  ex : ∃ (T1 Sr : Type) (_ : CommRing T1) (_ : IsDomain T1) (_ : IsLocalRing T1) (_ : CommRing Sr)
      (sT : Sr →+* T1) (sO : Sr →+* Gm.O) (u : Sr →+* MvPowerSeries ι (OE E)) (o : Sr →+* E) (t : T1 →+* Gm.O)
      (H1 : Ideal Zb → T1[X]),
    (letI := sT.toAlgebra; Module.Finite Sr T1) ∧ t.comp sT = sO ∧ o = Gm.pt0.comp sO ∧
    (∀ x, Gm.e (sO x) = MvPowerSeries.map (toE E) (u x)) ∧
    (∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (p : Zb) ∉ P → DworkFamily.St.qN d9.K P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
      IsRootPowerPolynomial f ((H1 P).map t) (Gm.H P)) ∧
    (∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (p : Zb) ∉ P →
      DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f → ∀ φ, IsFrob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P φ →
      IsRootPowerPolynomial f (((H1 P).map (Gm.pt0.comp t)).map (algebraMap E (Ql p)))
        (Finset.univ.val.map fun a => X - C ((d8.ψ ((d8.s a)⁻¹ * φ⁻¹ * d8.s a)).val 0 0 : Ql p)).prod) ∧
    ∀ y : T1 →+* Ql p, y.comp sT = (algebraMap E (Ql p)).comp o → ∃ Sm : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k ⊔ d9.F),
      ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F)), P.IsMaximal → (p : Zb) ∉ P →
        v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F)) → ∃ a, ArtinGalois.Aut.IsobaricHasSatakeParameter Sm v a ∧
          (H1 P).map y = ((a.map fun z => X - C z).prod).map d3.ι.symm.toRingHom

def PropB8_2 (d10 : AuxiliaryFieldDatum d9) : Prop := ∀ (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  ∀ Gm : Germ S.E d11.gs, Imp d9 S r₀ Q Gm →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ π : Gm.O →ₐ[S.E] A, Function.Surjective π →
  ∃ ρ, DeformationOfType S.E A S.δ S.s d9.F Q r₀ (fun i => π (Gm.δ i)) ρ ∧
    ∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (p : Zb) ∉ P → DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN d9.K P ^ f →
      ∀ φ, IsFrob (d9.K ⊔ d6.Mt) P φ → IsRootPowerPolynomial f ((Gm.H P).map π.toRingHom) (ρ fun _ => φ⁻¹).val.charpoly
def PropB8_3 (d10 : AuxiliaryFieldDatum d9) : Prop := ∀ (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ K0 : Fld, d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L → ∀ [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)],
  ∃ Sm : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt), ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)),
    P.IsMaximal → (p : Zb) ∉ P → v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)) →
      ArtinGalois.Aut.Matches d3.ι Sm (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁) P v
end data
end ArtinGalois.BImp
