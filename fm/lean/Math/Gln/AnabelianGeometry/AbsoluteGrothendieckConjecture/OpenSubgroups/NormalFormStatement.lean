import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsNormalizedForCharacter {F : Type} [Group F] {U : Subgroup F} (ch : U →* Multiplicative (ZMod p)) {g : ℕ}
    (a b : Fin g → U) : Prop :=
  (∀ i : Fin g, i.val = 0 → ch (a i) = Multiplicative.ofAdd (1 : ZMod p)) ∧
  (∀ i : Fin g, i.val ≠ 0 → ch (a i) = 1) ∧ ∀ i : Fin g, ch (b i) = 1

def SurfaceSystemNormalForm : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U : Subgroup F) (g : ℕ) (a b : Fin g → U)
    (ch : U →* Multiplicative (ZMod p)), IsLocallyConstant ch → Function.Surjective ch →
    SurfSys p U g a b →
    ∃ a' b' : Fin g → U, SurfSys p U g a' b' ∧ IsNormalizedForCharacter p ch a' b' ∧
      ∀ l l', IsHom p U l → IsHom p U l' → om p a' b' l l' = om p a b l l'

def NormalizedSurfaceStep : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U U' : Subgroup F) (g : ℕ) (a b : Fin g → U)
    (ch : U →* Multiplicative (ZMod p)), IsOpen (U : Set F) → U' ≤ U → IsLocallyConstant ch →
    Function.Surjective ch → (∀ x : U, (x : F) ∈ U' ↔ ch x = 1) →
    SurfSys p U g a b → IsNormalizedForCharacter p ch a b →
    ∃ (g' : ℕ) (a' b' : Fin g' → U'), SurfSys p U' g' a' b' ∧
      ∀ l l', IsHom p U l → IsHom p U l' → om p a' b' l l' = (p : ℤ_[p]) * om p a b l l'

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
