import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.Statement
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace ExistenceStatements

open HE

def S1 : Prop := ∀ (K : Type) [Field K] (p : ℕ), p.Prime → CharP (Cl K) p →
  ∀ (g : GK K) (u : ValuationSubring (Cl K)) (n j : ℕ), 1 ≤ j → Fr p g u n → Fr p (g ^ j) u (n * j)

def S2 : Prop := ∀ (K : Type) [Field K] (H N : Subgroup (GK K)), IsOpen (N : Set (GK K)) → N ≤ H →
  ∃ N' : Subgroup (GK K), N' ≤ N ∧ IsOpen (N' : Set (GK K)) ∧ N'.Normal ∧
    Finite (H ⧸ N'.subgroupOf H)

def S3 : Prop := ∀ (K : Type) [Field K] (H N : Subgroup (GK K)) (Th : GK K → ℂ),
  OpenNormalIn H N → DiffChar H N Th → (∀ g ∈ H, ‖Th g‖ = 1) → Th 1 = 1 →
    ∀ g ∈ H, ∀ h ∈ H, Th (g * h) = Th g * Th h

def S5 : Prop := ∀ (F : Type) [Field F] [Finite F] (z z' : Fˣ),
  (∀ om : Fˣ →* ℂˣ, om z = om z') → z = z'

end ExistenceStatements
end G
end PadicSections
