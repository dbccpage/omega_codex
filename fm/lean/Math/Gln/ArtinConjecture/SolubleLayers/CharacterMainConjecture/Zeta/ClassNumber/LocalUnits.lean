import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber
open Z PadicHodge
variable {p : ℕ} [Fact p.Prime]

def units (H : Subgroup (Γ p)) : Subgroup (Qp p)ˣ where
  carrier := {u | ‖u.1‖ = 1 ∧ ∀ s ∈ H, s u.1 = u.1}
  one_mem' := by simp
  mul_mem' a b := ⟨by simp [a.1, b.1], fun s h => by simp [a.2 s h, b.2 s h]⟩
  inv_mem' a := ⟨by simp [a.1], fun s h => by simp [a.2 s h]⟩

abbrev locGrp (B : Base p) (F : IntermediateField ℚ Qb) (g : GQ) : Subgroup (Γ p) := (grp F).comap (B.locHom g).toMonoidHom

structure Coords (H : Subgroup (Γ p)) [Fintype (Γ p ⧸ H)] where
  μ : Type
  [grp : CommGroup μ]
  [fin : Finite μ]
  e : μ × Multiplicative (Γ p ⧸ H → ℤ_[p]) ≃* units H
  M : Matrix (Γ p ⧸ H) (Γ p ⧸ H) (Qp p)
  log : ∀ z (s : Γ p ⧸ H), P.padicLogarithm (s.out (e z).1.1) = ∑ a, z.2.toAdd a • M a s

attribute [instance] Coords.grp Coords.fin

end ArtinSoluble.C.Zeta.TateFactorsClassNumber
