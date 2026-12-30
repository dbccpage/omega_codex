import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace LarsenPink

noncomputable def integersToResidueClosure {p : ℕ} [Fact p.Prime] (E : PadicCoeffField p) : OE E →+* kl p :=
  (IsLocalRing.residue (Ol p)).comp ((OE E).val.toRingHom.codRestrict (Ol p) fun a => by
    have := a.2.2
    rw [Valuation.mem_valuationSubring_iff]
    exact_mod_cast this)

def LocRatio (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n h e : ℕ) (K E : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (OE E)) (π : Qp p) (g : Γ p),
    FiniteDimensional ℚ_[p] K → FiniteDimensional ℚ_[p] E → (∀ γ : Γ p, ∀ a ∈ K, γ a ∈ E) →
    Crys K.fixingSubgroup (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) →
    (∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace K.fixingSubgroup
      (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h) →
    IsUnif K π → ‖π‖ ^ e = ‖(p : Qp p)‖ → n * (e * h) + 1 < p → g ∈ K.fixingSubgroup →
    (∀ x : Qp p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1) →
    (∀ N : ℕ, N.Coprime p → ∀ z : Qp p, z ^ N = π → IsPrimitiveRoot (g z / z) N) →
    ∀ μ μ' : kl p, ((ρ g).val.map (integersToResidueClosure E)).charpoly.IsRoot μ →
      ((ρ g).val.map (integersToResidueClosure E)).charpoly.IsRoot μ' → ∀ c : ℕ, 0 < c → c ≤ n → μ ^ c = μ' ^ c → μ = μ'

def Transport : Prop :=
  ∀ m : ℕ, (∀ (p : ℕ) [Fact p.Prime], LocRatio p) → TameRatio m (PadicHodge.cris m) (PadicHodge.eta m)

def PotCrystallineOfPeriodRings : Prop :=
  ∀ (m : ℕ) (W : World m), W.cris = PadicHodge.cris m → W.pct = PadicHodge.pct m → PotCrystallineBecomesCrystalline W

end LarsenPink
