import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.TamePoitouTateDuality
import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PoitouTateDuality
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical Pointwise
noncomputable section
namespace ArtinGalois.Sel
section
open ArtinSoluble ArtinSoluble.PoitouTate₃
def GreenbergWilesTotallyReal : Prop := ∀ (p : ℕ) [Fact p.Prime] (M M' A : Type) [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  (ρ : GQ → M →+ M) (ρ' : GQ → M' →+ M') (B : M →+ M' →+ A) (U : Subgroup GQ) (ι : Type) [Fintype ι] (v : ι → QPlace) (a : ℕ),
  p ≠ 2 → ArtinGalois.Newton.NumberFieldLevel p U v → IsDual (ratCyclotomicCharacter p) U ρ ρ' B → Triv ρ (InertiaOutsidePlaces U v) →
  (∀ g : GQ, g * Qb.conj * g⁻¹ ∈ U ∧ Nat.card {m : M // ρ (g * Qb.conj * g⁻¹) m = m} = a) →
  numClasses ρ U (SelmerCocycles₃ ρ U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) Finset.univ) * Nat.card (H0 ρ' U) * a ^ U.index *
      ∏ i, Nat.card (H0 ρ ((v i).D ⊓ U)) ≤
    numClasses ρ' U (SelmerCocycles₃ ρ' U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) ∅) * Nat.card (H0 ρ U)
end
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
section fin
variable (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Fld) {X : Type} [AddCommGroup X] (a : G → X →+ X)
def cut (H : Subgroup G) {Y : Type} [Zero Y] (z : G → Y) : G → Y := fun g => if g ∈ H then z g else 0
def cup (z : G → X) (y : G → X →+ ZMod (p ^ m)) (g h : G) : ZMod (p ^ m) := epm p m g * y h (a g⁻¹ (z g))
def Orth (H : Subgroup G) (z : G → X) (y : G → X →+ ZMod (p ^ m)) : Prop :=
  B2 H (fun g t => epm p m g * t) (cup p m a z y)
def Reps (V : Finset (Ideal Zb)) : Prop := PlP p F V ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ P' ∈ V, Same F P P'
def TorsionSelmerCocycles (V : Finset (Ideal Zb)) (L : Ideal Zb → AddSubgroup (G → X)) : Set (G → X) :=
  {z | Z1 (Gal F) (fun g => a g) z ∧ C1S F (fun P => (p : Zb) ∈ P) z ∧ cut (Gal F) z = z ∧ ∀ P ∈ V, cut (loc F P) z ∈ L P}
def TorsionDualSelmerCocycles (V : Finset (Ideal Zb)) (L : Ideal Zb → AddSubgroup (G → X)) : Set (G → X →+ ZMod (p ^ m)) :=
  {y | Z1d p m (Gal F) (fun g => a g) y ∧ C1S F (fun P => (p : Zb) ∈ P) y ∧ cut (Gal F) y = y ∧
    ∀ P ∈ V, ∀ z ∈ L P, Orth p m a (loc F P) z y}
def Mod : Prop := Finite X ∧ p ≠ 2 ∧ FiniteDimensional ℚ F ∧ (∀ x : X, p ^ m • x = 0) ∧ (∀ x, a 1 x = x) ∧
  (∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x)) ∧ C1S F (fun P => (p : Zb) ∈ P) a
end fin
def GreenbergWilesSelmerCount : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Fld) (X : Type) [AddCommGroup X] (a : G → X →+ X)
  (V : Finset (Ideal Zb)) (L : Ideal Zb → AddSubgroup (G → X)) (r : ℕ), Mod p m F a → TotReal F → Reps p F V →
  (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → Nat.card {x : X // a c x = x} = r) →
  (∀ P ∈ V, (∀ z ∈ L P, Z1 (loc F P) (fun g => a g) z ∧ IsLocallyConstantOnSubgroup (loc F P) z ∧ cut (loc F P) z = z) ∧
    ∀ x, cut (loc F P) (fun g => a g x - x) ∈ L P) →
  (TorsionSelmerCocycles p F a V L).Finite ∧ (TorsionDualSelmerCocycles p m F a V L).Finite ∧ (∀ P ∈ V, Finite (L P)) ∧
  (TorsionSelmerCocycles p F a V L).ncard * r ^ Module.finrank ℚ F * Nat.card X ^ V.card ≤ (TorsionDualSelmerCocycles p m F a V L).ncard * ∏ P ∈ V, Nat.card (L P)
def AuxiliaryPlaceReciprocity : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Fld) (X : Type) [AddCommGroup X] (a : G → X →+ X)
  (V : Finset (Ideal Zb)) (Q : FrobeniusTameData Unit) (E : AddSubgroup X) (y : G → X →+ ZMod (p ^ m)), Mod p m F a → Reps p F V → Q.Ok p m F →
  (∀ x ∈ E, ∀ g ∈ loc F (Q.P ()), a g x = x) → Z1d p m (Gal F) (fun g => a g) y → C1S F (fun P => (p : Zb) ∈ P) y →
  (∀ x ∈ E, ∃ z, Z1 (Gal F) (fun g => a g) z ∧ C1S F (Q.S p F) z ∧ z (Q.τ ()) = x ∧ ∀ P ∈ V, Orth p m a (loc F P) z y) →
  ∀ x ∈ E, y (Q.φ ()) x = 0
section O
variable {p : ℕ} [Fact p.Prime] (E : Cf p)
abbrev IntegersModPrimePow₃ (m : ℕ) : Type := OE E ⧸ Ideal.span {(p : OE E) ^ m}
def adA {n : ℕ} {A : Type} [CommRing A] (δ : Qb) (ρ : Rep n A) (g : G) : Matrix (Fin n) (Fin n) A →+ Matrix (Fin n) (Fin n) A :=
  AddMonoidHom.mk' (adM δ ρ g) fun x y => by
    ext i j
    by_cases h : g δ = δ <;> simp [adM, h, mul_add, add_comm, Finset.sum_add_distrib]
def aO (δ : Qb) (r₀ : Rep p (OE E)) (g : G) : Matrix (Fin p) (Fin p) (OE E) →+ Matrix (Fin p) (Fin p) (OE E) :=
  adA δ r₀ g
def am (δ : Qb) (r₀ : Rep p (OE E)) (m : ℕ) (g : G) : Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E m) →+ Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E m) :=
  adA δ (push (Ideal.Quotient.mk _) r₀) g
def red (m : ℕ) (z : G → Matrix (Fin p) (Fin p) (OE E)) : G → Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E m) :=
  fun g => (z g).map (Ideal.Quotient.mk _)
def IsContinuousIntegralCocycle (δ : Qb) (r₀ : Rep p (OE E)) (H : Subgroup G) (z : G → Matrix (Fin p) (Fin p) (OE E)) : Prop :=
  Z1 H (fun g => aO E δ r₀ g) z ∧ ∀ m, IsLocallyConstantOnSubgroup H (red E m z)
def IsCrystallineCocycle (r₀ : Rep p (OE E)) (F : Fld) (P : Ideal Zb) (z : G → Matrix (Fin p) (Fin p) (OE E)) : Prop :=
  ∃ ρ : Rep p (DualNumber E), CrysAAt E (DualNumber E) F P ρ ∧ ∀ g ∈ loc F P,
    (ρ g).val = (1 + (z g).map fun o => TrivSqZeroExt.inr (toE E o)) * (r₀ g).val.map fun o => algebraMap E (DualNumber E) (toE E o)
end O
def CrisBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (P : Ideal Zb) (b κ : ℕ),
  Loc.IsPadicPlace p F P → FiniteDimensional ℚ_[p] E → Large E F P → (∀ g ∈ loc F P, g δ = δ) → IsHom (loc F P) r₀ →
  (∀ m : ℕ, IsLocallyConstantOnSubgroup (loc F P) (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀)) →
  2 * b + 1 = p → 0 < κ → CrysAt F P (push (toPadicAlgClosure E) r₀) →
  (∀ j, DworkFamily.St.Ind j P → ∀ γ, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (push (toPadicAlgClosure E) r₀)) γ (stepWeights b κ)) →
  ∃ (d : ℕ) (w : Fin d → G → Matrix (Fin p) (Fin p) (OE E)), d ≤ p ^ 2 + (Gal F).relIndex (Dec P) * (p * (p - 1) / 2) ∧
    (∀ i, IsContinuousIntegralCocycle E δ r₀ (loc F P) (w i) ∧ cut (loc F P) (w i) = w i) ∧
    (∀ x, cut (loc F P) (fun g => aO E δ r₀ g x - x) ∈ Submodule.span (OE E) (Set.range w)) ∧
    ∀ z, IsContinuousIntegralCocycle E δ r₀ (loc F P) z → IsCrystallineCocycle E r₀ F P z → cut (loc F P) z ∈ Submodule.span (OE E) (Set.range w)
def JetCocyclesModPow : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (ι : Type) [Finite ι]
  (Q : ℕ → FrobeniusTameData ι) (i : ι) (V : Finset (Ideal Zb)) ρ, 7 ≤ p → Ok δ s F → FiniteDimensional ℚ F → FiniteDimensional ℚ_[p] E →
  IsLift δ s F r₀ → UnrOff δ F (fun P => (p : Zb) ∈ P) r₀ → PlP p F V → (∀ P ∈ V, loc F P ≤ Gal (kF δ F)) →
  (∀ n, (Q n).Ok p n F ∧ ∀ j, (Q n).φ j δ = δ ∧ (Q n).φ j s ≠ s) →
  DeformationOfType E (DualNumber E) δ s F Q r₀ (fun j => if j = i then 1 + DualNumber.eps else 1) ρ →
  ∃ (c : ℕ) (z₀ : G → Matrix (Fin p) (Fin p) (OE E)), (∀ P ∈ V, IsContinuousIntegralCocycle E δ r₀ (loc F P) z₀ ∧ IsCrystallineCocycle E r₀ F P z₀) ∧
    ∀ m, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∃ z e, Z1 (Gal F) (fun g => am E δ r₀ m g) z ∧
      C1S F (fun P => (p : Zb) ∈ P ∨ Same F P ((Q n).P i)) z ∧ IsProj (push (Ideal.Quotient.mk _) r₀ ((Q n).φ i)) e ∧
      z ((Q n).τ i) = (p : IntegersModPrimePow₃ E m) ^ c • e ∧ ∀ P ∈ V, ∀ g ∈ loc F P, z g = red E m z₀ g
def DualBd : Prop := ForAllGlobalDataTen fun p _ _ _ _ _ _ _ _ _ d9 d10 => ∀ (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ c : ℕ, ∃ C : ℕ, ∀ (m : ℕ) (ι : Type) (φ : ι → G), (∀ i, φ i ∈ Gal (cyc (p ^ m))) → S.Full φ →
    {y : G → Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ S.E m) →+ ZMod (p ^ m) | Z1d p m (Gal d9.F) (fun g => am S.E S.δ r₀ m g) y ∧
      C1S d9.F (fun P => (p : Zb) ∈ P) y ∧ cut (Gal d9.F) y = y ∧ ∀ i e, IsProj (push (Ideal.Quotient.mk _) r₀ (φ i)) e →
        ∀ x : IntegersModPrimePow₃ S.E m, y (φ i) (((p : IntegersModPrimePow₃ S.E m) ^ c * x) • e) = 0}.ncard ≤ C * Nat.card (Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ S.E m))
def S_dual : Prop := ProjFacts → LemmaB7_1 → DualBd
def S_count : Prop := InvEx → GreenbergWilesTotallyReal → GreenbergWilesSelmerCount
def S_rec : Prop := InvEx → AuxiliaryPlaceReciprocity
def S_jet : Prop := ProjFacts → JetCocyclesModPow
def S_zero : Prop := GreenbergWilesSelmerCount → AuxiliaryPlaceReciprocity → CrisBound → JetCocyclesModPow → DualBd → ProjFacts → SeedStep →
  ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2 d10) → ArtinGaloisProofs.SelmerVanishingRigidity.Claims8 →
  ∀ C : ArtinSoluble.Main.Cond, ArtinSoluble.Main.ImpLarge C → ArtinGaloisProofs.SelmerVanishingRigidity.AdjointSelmerVanishes C
end ArtinGalois.Sel
