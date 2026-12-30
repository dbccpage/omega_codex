import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places

open CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T

theorem local_galois_inertia_holds : ReciprocityOnInertia := by
  intro F _ w P h
  obtain ⟨h1, h2, -, -⟩ := TameTaylorWilesSystems.T.rc F w P h
  refine ⟨h1, fun y hy => ?_⟩
  have y0 : y ≠ 0 := by
    intro e
    simp [e] at hy
  obtain ⟨g, hg, hr, hi, -⟩ := h2 (Units.mk0 y y0)
  exact ⟨g, ⟨hi hy, hg.2⟩, hr⟩

theorem localCondition_weight_holds : LgW := by
  intro F _ w P φ ϖ h hφ hu
  obtain ⟨-, h2, -, -⟩ := TameTaylorWilesSystems.T.rc F w P h
  obtain ⟨g, hg, hr, -, hf⟩ := h2 ϖ
  refine ⟨g, hg, hr, ?_⟩
  have hW : g ∈ (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt h).W := TameTaylorWilesSystems.ParahoricReciprocityLemmas.mem_of_ne h (by rw [hr]; exact ϖ.ne_zero)
  have hφW := TameTaylorWilesSystems.ParahoricReciprocityLemmas.frob_mem h hφ
  have d1 : WeilDeligneTheory.deg F P g⁻¹ = 1 := ((WeilDeligneTheory.weil.ker (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt h) _ (inv_mem hW)).2).2 (hf hu)
  have d2 : WeilDeligneTheory.deg F P φ = 1 := ((WeilDeligneTheory.weil.ker (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt h) _ hφW).2).2 hφ
  have d3 : WeilDeligneTheory.deg F P (g⁻¹ * φ⁻¹) = WeilDeligneTheory.deg F P g⁻¹ + WeilDeligneTheory.deg F P φ⁻¹ :=
    WeilDeligneTheory.weil.mul (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt h) _ (inv_mem hW) _ (inv_mem hφW)
  refine ((WeilDeligneTheory.weil.ker (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt h) _ (mul_mem (inv_mem hW) (inv_mem hφW))).1).1 ?_
  show WeilDeligneTheory.deg F P (g⁻¹ * φ⁻¹) = 0
  rw [d3, d1, TameTaylorWilesSystems.ParahoricReciprocityLemmas.deg_inv h hφW, d2]
  rfl

theorem local_galois_cyclotomic_holds : CyclotomicTrivialOnInertia := by
  intro l _ E P hP hl g hg
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have e := PolarisedDeformation.quotientKrullDim.cyclotomic_eq_one_on_inertia (l := l) (K := ⊥) hP hl (g := g) ⟨hg, AutomorphyLiftingStatement.Gal_bot g⟩
  have e1 : PolarisedDeformation.integralCyclotomicChar E g = 1 := Subtype.ext e
  rw [e1, map_one]

theorem cyclotomicUnitValues_holds : CyclotomicUnitValues := fun _ _ E g h => ⟨IwahoriTameCharacter₂.isUnit_epsO E g, PolarisedDeformation.df3.integralCyclotomicChar_mul g h⟩

theorem localConditionAtS_holds : LgS := fun F _ _ h => IwahoriTameCharacter₂.exS F h

end LocalGlobalTorsion.T
