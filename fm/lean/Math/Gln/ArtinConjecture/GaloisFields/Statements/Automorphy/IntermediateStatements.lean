import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.NewtonPolygonLifts
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.PotentialDiagonalisability.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGalois.DeformationLinkStatements
section
variable {n : ℕ} {A : Type} [CommRing A]
def op (J : Ideal A) (x : Matrix (Fin n) (Fin n) J) : Matrix (Fin n) (Fin n) A := 1 + x.map fun a => (a : A)
def Over (H : Subgroup G) (J : Ideal A) (σ : Rep n A) (ρ : Rep n (A ⧸ J)) : Prop :=
  ∀ g ∈ H, push (Ideal.Quotient.mk J) σ g = ρ g
def Sec (F : Fld) (S : Ideal Zb → Prop) (σ : Rep n A) : Prop :=
  σ 1 = 1 ∧ ∀ j : ℕ, C1S F S (push (Ideal.Quotient.mk (Ring.jacobson A ^ j)) σ)
def Defect (δ : Qb) (F : Fld) (J : Ideal A) (σ : Rep n A) (c : G → G → Matrix (Fin n) (Fin n) J) : Prop :=
  ∀ g ∈ Gal F, ∀ h ∈ Gal F, (σ g * th (chi δ g) (σ h)).val = op J (c g h) * (σ (g * h)).val
def LocHom (δ : Qb) (H : Subgroup G) (σ : Rep n A) : Prop := IsTwistedGroupHom (chi δ) H σ ∧ Cont H (Ring.jacobson A) σ
end
def AllSq (X : ∀ (p : ℕ) (δ s : Qb) (F : Fld) (A : Type) [CommRing A] (J : Ideal A), Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (A : Type) [CommRing A] (J : Ideal A), 7 ≤ p → Ok δ s F → IsCompleteNoetherianLocal₅ p A →
    Finite J → J * J = ⊥ → X p δ s F A J
def ObstructionCocycleExists : Prop := AllSq fun p δ s F A _ J => ∀ (S : Ideal Zb → Prop) (ρ : Rep p (A ⧸ J)), IsLift δ s F ρ → UnrOff δ F S ρ →
  ∃ (σ : Rep p A) (c : G → G → Matrix (Fin p) (Fin p) J), Over (Gal F) J σ ρ ∧ Sec F S σ ∧ Defect δ F J σ c ∧
    Z2S F S (adM δ σ) c ∧ ∀ H ≤ Gal F, ∀ σ', LocHom δ H σ' → Over H J σ' ρ → B2 H (adM δ σ) c
def LiftOfCoboundaryDefect : Prop := AllSq fun p δ s F A _ J => ∀ (S : Ideal Zb → Prop) (ρ : Rep p (A ⧸ J)) (σ : Rep p A) c z,
  IsLift δ s F ρ → UnrOff δ F S ρ → Over (Gal F) J σ ρ → Sec F S σ → Defect δ F J σ c → C1S F S z →
  (∀ g ∈ Gal F, ∀ h ∈ Gal F, c g h = d1 (adM δ σ) z g h) →
  ∃ ρ' : Rep p A, IsLift δ s F ρ' ∧ UnrOff δ F S ρ' ∧ Over (Gal F) J ρ' ρ
def LiftsDifferByCocycle : Prop := AllSq fun p δ _ F A _ J => ∀ H ≤ Gal F, ∀ σ : Rep p A, LocHom δ H σ →
  (∀ σ', LocHom δ H σ' → Over H J σ' (push (Ideal.Quotient.mk J) σ) →
    ∃ z, Z1 H (adM δ σ) z ∧ IsLocallyConstantOnSubgroup H z ∧ ∀ g ∈ H, (σ' g).val = op J (z g) * (σ g).val) ∧
  (∀ z, Z1 H (adM δ σ) z → IsLocallyConstantOnSubgroup H z → ∃ σ', LocHom δ H σ' ∧ ∀ g, (σ' g).val = op J (z g) * (σ g).val) ∧
  ∀ (σ' : Rep p A) (x : Matrix (Fin p) (Fin p) J), (∀ g ∈ H, (σ' g).val = op J (adM δ σ g x - x) * (σ g).val) →
    ∃ X : GL (Fin p) A, ∀ g ∈ H, σ' g = X * σ g * th (chi δ g) X⁻¹
def LocQ : Prop := AllSq fun p δ s F A _ J => ∀ (ρ : Rep p (A ⧸ J)) (Q : FrobeniusTameData Unit) (n : ℕ) (d : A), IsLift δ s F ρ →
  Q.Ok p n F → loc F (Q.P ()) ≤ Gal (kF δ F) → Q.φ () s ≠ s → (∀ g ∈ Ine (Q.P ()) ⊓ Gal F, g s = s) →
  d - 1 ∈ Ring.jacobson A → d ^ p ^ n = 1 → IsTameProjectorForm (ρ (Q.φ ())) (ρ (Q.τ ())) (Ideal.Quotient.mk J d) →
  ∃ σ, LocHom δ (loc F (Q.P ())) σ ∧ Over (loc F (Q.P ())) J σ ρ ∧ IsTameProjectorForm (σ (Q.φ ())) (σ (Q.τ ())) d
def LocUnr : Prop := AllSq fun p δ s F A _ J => ∀ (ρ : Rep p (A ⧸ J)) (P : Ideal Zb), IsLift δ s F ρ → P.IsMaximal →
  (∀ g ∈ Ine P ⊓ Gal F, ρ g = 1 ∧ g δ = δ) →
  ∃ σ, LocHom δ (loc F P) σ ∧ Over (loc F P) J σ ρ ∧ ∀ g ∈ Ine P ⊓ Gal F, σ g = 1
def LiftingIterationStepStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : NewtonLiftingData p) (n i : ℕ) (ι : Type) [Finite ι] (Q : FrobeniusTameData ι) (𝔟 : Ideal S.B.R)
  (ρ : Rep p (S.B.R ⧸ (𝔟 ⊔ pa p i S.𝔞))), S.m + 2 * S.ν ≤ i → i < n → Q.Ok p n S.F → S.Full Q.φ → 𝔟 ≤ S.𝔞 →
  Module.Finite (OE S.E) (S.B.R ⧸ 𝔟) → Module.Free (OE S.E) (S.B.R ⧸ 𝔟) → S.IsTameProjectorLift Q _ ρ →
  Agree (Gal S.F) _ _ (𝔟 ⊔ pa p S.m S.𝔞) ρ S.r' →
  ∃ ρ' : Rep p (S.B.R ⧸ (𝔟 ⊔ pa p (i + 1) S.𝔞)), S.IsTameProjectorLift Q _ ρ' ∧ Agree (Gal S.F) _ _ (𝔟 ⊔ pa p (i - 2 * S.ν) S.𝔞) ρ' ρ

section
variable {p : ℕ} [Fact p.Prime]
structure IsPt (E : Cf p) (d t : ℕ) (A : CompleteNoetherianLocalAlgebra E) (ι : A.R →+* MvPowerSeries (Fin d) E) : Prop where
  inj : Function.Injective ι
  lin : ∀ o : OE E, ι (algebraMap _ _ o) = MvPowerSeries.C (⟨o, o.2.1⟩ : E)
  rng : ∀ f, f ∈ ι.range ↔ ∀ a : Fin d →₀ ℕ,
    ‖((MvPowerSeries.coeff a f : E) : Ql p)‖ * ‖(p : Ql p)‖ ^ (∑ i, a i / t) ≤ 1
end
def PtRing : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (d : ℕ), FiniteDimensional ℚ_[p] E →
  (∀ t, ∃ A ι, IsPt E d t A ι) ∧ ∀ t A₀ ι₀ A ι, 1 ≤ t → IsPt E d 0 A₀ ι₀ → IsPt E d t A ι →
    ∃ j : A₀.R →ₐ[OE E] A.R, (∀ a, ι (j a) = ι₀ a) ∧
      ((algebraMap A.R (Localization.Away (p : A.R))).comp (j : A₀.R →+* A.R)).Flat ∧
      (∃ k, (IsLocalRing.maximalIdeal A₀.R ^ k).map j ≤ Ideal.span {(p : A.R)}) ∧
      ∀ x : A₀.R →ₐ[OE E] OE E, (∀ i a, ι₀ a = MvPowerSeries.X i → ‖(x a : Ql p)‖ ^ t < ‖(p : Ql p)‖) →
        ∃ y : A.R →ₐ[OE E] OE E, y.comp j = x
def PtIrr : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (d : ℕ) A₀ ι₀ (Φ : Polynomial A₀.R), FiniteDimensional ℚ_[p] E →
  IsPt E d 0 A₀ ι₀ → Φ.Monic → Irreducible (Φ.map (algebraMap _ (FractionRing A₀.R))) →
  ∃ t₀, ∀ t ≥ t₀, ∀ A ι (j : A₀.R →+* A.R), IsPt E d t A ι → (∀ a, ι (j a) = ι₀ a) →
    Irreducible (Φ.map ((algebraMap _ (FractionRing A.R)).comp j))
def CohenNN : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (D : CompleteNoetherianLocalAlgebra E), FiniteDimensional ℚ_[p] E → IsDomain D.R →
  (p : D.R) ≠ 0 → ∃ d A₀ ι₀, IsPt E d 0 A₀ ι₀ ∧ ∃ j : A₀.R →ₐ[OE E] D.R, Function.Injective j ∧ (j : A₀.R →+* D.R).Finite

def FormLiftImplication : Prop := ProjFacts → PropB4_2form
def SeedLiftImplication : Prop := ProjFacts → PropB4_2seed
def N_b43 : Prop := ProjFacts → B4_3
def AutomorphyIntermediateImplication : Prop := LemmaB5_1 → LemmaB5_1T
def N_b54 : Prop := KisinCrystallineLiftingRings → PropB5_4
def N_b55 : Prop := PtRing → PtIrr → CohenNN → LemmaB5_5
def N_b62 : Prop := ProjFacts → LemmaB6_2
def N_b71 : Prop := ProjFacts → LemmaB7_1
def N_b72 : Prop := ProjFacts → PTTame → LemmaB7_1 → LemmaB7_2
def IterationStepImplication : Prop := ProjFacts → LemmaB7_2 → ObstructionCocycleExists → LiftOfCoboundaryDefect → LiftsDifferByCocycle → LocQ → LiftingIterationStepStatement
def N_b73 : Prop := ProjFacts → LiftingIterationStepStatement → PropB7_3
def N_b74 : Prop := ProjFacts → PropB7_3 → TheoremB7_4
end ArtinGalois.DeformationLinkStatements
