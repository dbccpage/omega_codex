import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.ContinuousModelVanishing
set_option autoImplicit false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGalois.Sel

def ExtractZ : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E))
  (ρ : Rep p (DualNumber E)), FiniteDimensional ℚ_[p] E → FiniteDimensional ℚ F → Ok δ s F → IsLift δ s F r₀ →
  IsTwistedGroupHom (chi δ) (Gal F) ρ →
  ContinuousOn (fun g => (ρ g).val.map fun x => ((x.snd : E) : Ql p)) (Gal F) →
  (∀ g ∈ Gal F, (ρ g).val.map TrivSqZeroExt.fst = (r₀ g).val.map fun o => (⟨o, o.2.1⟩ : E)) →
  UnrOff δ F (fun P => (p : Zb) ∈ P) ρ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt E (DualNumber E) F P ρ) →
  ∃ (k : ℕ) (z : G → Matrix (Fin p) (Fin p) (OE E)),
    (∀ g ∈ Gal F, (p : E) ^ k • (ρ g).val.map TrivSqZeroExt.snd = (z g).map (toE E) * (r₀ g).val.map (toE E)) ∧
    cut (Gal F) z = z ∧ IsContinuousIntegralCocycle E δ r₀ (Gal F) z ∧ (∀ m, C1S F (fun P => (p : Zb) ∈ P) (red E m z)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsCrystallineCocycle E r₀ F P z

def LocDeg : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) (V : Finset (Ideal Zb)), FiniteDimensional ℚ F →
  ArtinGalois.Sel.Reps p F V → ∑ P ∈ V, (Gal F).relIndex (Dec P) ≤ Module.finrank ℚ F

def ComplexConjugationFixedCount : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (m : ℕ),
  p ≠ 2 → Ok δ s F → IsLift δ s F r₀ → ∀ c, RegularReciprocity.St.IsComplexConjugationElement c →
  Nat.card {x : Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E m) // am E δ r₀ m c x = x} = Nat.card (IntegersModPrimePow₃ E m) ^ (p * (p - 1) / 2)

def AdjointH0UniformlyBounded : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : NewtonLiftingData p) (x₀ x₁ : S.B.R →ₐ[OE S.E] OE S.E) (r₀ r₁ : Rep p (OE S.E)),
  Pts S x₀ x₁ r₀ r₁ → ∃ ν : ℕ, ∀ (m : ℕ) (x : Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ S.E m)),
    (∀ g ∈ Gal S.F, am S.E S.δ r₀ m g x = x) → (p : IntegersModPrimePow₃ S.E m) ^ ν • x = 0

def CobLim : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E))
  (z : G → Matrix (Fin p) (Fin p) (OE E)), FiniteDimensional ℚ_[p] E →
  (∀ m, ∃ x : Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E m), ∀ g ∈ Gal F, red E m z g = am E δ r₀ m g x - x) →
  ∃ x : Matrix (Fin p) (Fin p) (OE E), ∀ g ∈ Gal F, z g = aO E δ r₀ g x - x

def S_zero2 : Prop := ExtractZ → LocDeg → ComplexConjugationFixedCount → AdjointH0UniformlyBounded → CobLim → ContinuousSelmerVanishingOfCount
end ArtinGalois.Sel
