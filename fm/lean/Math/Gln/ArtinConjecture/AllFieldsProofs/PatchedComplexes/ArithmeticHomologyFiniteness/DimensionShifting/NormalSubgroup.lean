import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DimensionShifting.InductiveStep
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finite_of_normal {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)} {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ)
    {J J' : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) (h' : IsCompactOpenSubgroupAt S J') (le : J' ≤ J) (nor : (J'.subgroupOf J).Normal) (fi : (J'.subgroupOf J).FiniteIndex)
    (fin' : ∀ (W' : Rep.{0} R J') [Module.Finite R W'] (i : ℤ), Module.Finite R ((functionChainComplex X S (typedJ S J' W') A).homology i))
    (W : Rep.{0} R J) [Module.Finite R W] (i : ℤ) : Module.Finite R ((functionChainComplex X S (typedJ S J W) A).homology i) := by
  have all : ∀ n : ℕ, ∀ (V : Rep.{0} R J) [Module.Finite R V],
      Module.Finite R ((functionChainComplex X S (typedJ S J V) A).homology (1 - (n : ℤ))) := by
    intro n
    induction n with
    | zero => intro V _; exact fin_pos X _ _ (by norm_num)
    | succ n ihn =>
      intro V _
      refine step_fin X hA h h' le nor fi fin' (1 - ((n + 1 : ℕ) : ℤ)) (fun V' _ => ?_) V
      rw [show 1 - ((n + 1 : ℕ) : ℤ) + 1 = 1 - (n : ℤ) by push_cast; ring]
      exact ihn V'
  by_cases hi : i > 0
  · exact fin_pos X _ i hi
  · have := all (1 - i).toNat W
    rwa [show 1 - (((1 - i).toNat : ℕ) : ℤ) = i by rw [Int.toNat_of_nonneg (by omega)]; ring] at this

end ArtinAllFieldsProofs.NeatLevelResolution
