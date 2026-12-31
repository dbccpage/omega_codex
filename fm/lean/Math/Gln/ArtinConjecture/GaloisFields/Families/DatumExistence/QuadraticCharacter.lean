import Gln.ArtinConjecture.GaloisFields.Families.Statements.DatumProperties
set_option autoImplicit false
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
noncomputable section
namespace ArtinGaloisProofs.F0_join

theorem gal_sup (A B : Fld) : Gal (A ⊔ B) = Gal A ⊓ Gal B :=
  IntermediateField.fixingSubgroup_sup

theorem sq_spec (a : ℚ) : (ArtinGalois.Data.sq a) ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem g_sq (a : ℚ) (g : AbsGaloisRat) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = - ArtinGalois.Data.sq a := by
  have h1 : (g (ArtinGalois.Data.sq a)) ^ 2 = (ArtinGalois.Data.sq a) ^ 2 := by
    rw [← map_pow, sq_spec, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h1

theorem quad_mul (a : ℚ) (g h : AbsGaloisRat) : ArtinGalois.Data.quad a (g * h) = ArtinGalois.Data.quad a g * ArtinGalois.Data.quad a h := by
  unfold ArtinGalois.Data.quad
  set s := ArtinGalois.Data.sq a with hs
  by_cases h0 : s = 0
  · simp [h0]
  have hne : -s ≠ s := by
    intro e; apply h0; linear_combination (-1/2 : Qb) * e
  have hne' : s ≠ -s := fun e => hne e.symm
  rw [AlgEquiv.mul_apply]
  rcases g_sq a h with hh | hh <;> rcases g_sq a g with hg | hg <;> rw [← hs] at hh hg <;>
    simp [hh, hg, map_neg, hne, hne']

theorem quad_eq_one_or_neg_one (a : ℚ) (g : AbsGaloisRat) : ArtinGalois.Data.quad a g = 1 ∨ ArtinGalois.Data.quad a g = -1 := by
  unfold ArtinGalois.Data.quad; split_ifs <;> simp

end ArtinGaloisProofs.F0_join
