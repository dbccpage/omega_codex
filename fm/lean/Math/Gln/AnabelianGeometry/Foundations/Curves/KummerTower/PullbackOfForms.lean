import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.SeparablePullback

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem towerPullback_injective_holds : TowerFormPullbackInjective := by
  intro p l a k F E₁ E _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ hl hlp _ _ _ _ c _ f _ hdeg η hη
  have hcop : Nat.Coprime l p := (Nat.coprime_primes hl hp).2 hlp
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : CharP E₁ p := charP_of_injective_algebraMap (algebraMap k E₁).injective p
  have hpos : 0 < l ^ (a - 1) := pow_pos hl.pos _
  have hsep1 := PadicSections.Z.separableOfCoprimeDegreeUnconditional_holds.{0} p F E₁ hp (l ^ (a - 1)) hpos (hcop.pow_left _) hdeg
  have hsep2 := PadicSections.Z.separableOfCoprimeDegreeUnconditional_holds.{0} p E₁ E hp l hl.pos hcop c.deg
  have hfin1 : FiniteDimensional F E₁ := Module.finite_of_finrank_pos (by rw [hdeg]; exact hpos)
  have hfin2 : FiniteDimensional E₁ E := Module.finite_of_finrank_pos (by rw [c.deg]; exact hl.pos)
  have inj1 := PadicSections.Z.formPullbackInjSeparableUnconditional_holds.{0} p k F E₁ hfin1 hsep1
  have inj2 := PadicSections.Z.formPullbackInjSeparableUnconditional_holds.{0} p k E₁ E hfin2 hsep2
  intro h
  apply hη
  apply inj1
  apply inj2
  rw [h, map_zero, map_zero]

end G
end PadicSections
