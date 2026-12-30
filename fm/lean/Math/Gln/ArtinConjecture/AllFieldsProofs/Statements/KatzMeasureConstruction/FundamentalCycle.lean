import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X

def stdList {G : Type} [CommGroup G] {n : ℕ} (u : Fin n → G) (π : Equiv.Perm (Fin n)) : List G :=
  (List.range (n + 1)).map fun i => ∏ j : Fin n, if j.val < i then u (π j) else 1

def HeadCycle : Prop :=
  ∀ (G : Type) [CommGroup G] (A : Type) [AddCommGroup A] (n : ℕ) (u : Fin n → G) (c : List G → A), c [] = 0 →
    (∀ γ ∈ Subgroup.closure (Set.range u), ∀ s : List G, c (s.map (γ * ·)) = c s) →
    ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) • ArtinSoluble.Z.K.cob c (stdList u π) = 0

end ArtinAllFieldsProofs.Z.X
