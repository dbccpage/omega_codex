import Gln.Functoriality.SmallRank.LFunctions.Hecke.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.AutomorphicForms.Level.Main
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace WeilDeligneDictionary.DiscriminantStandardCharacter
open CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.F
open AdelicSymplecticBasics (Pl)
variable {k : Fld} [NumberField k]
abbrev standardCharacterExponent (v : Pl k) : ℤ := nPsi (ptV k v) (psi (ptV k v))
theorem vol_sq (v : Pl k) : ClassFieldsTheory.H.vol v ^ 2 * ((ptV k v).q : ℝ) ^ (standardCharacterExponent v : ℝ) = 1 := by
  have q := ClassFieldsTheory.H.q_pos (ptV k v)
  rw [ClassFieldsTheory.H.vol, (psi'.sd _ _ (psi_good _)).2, ← Real.rpow_natCast, ← Real.rpow_mul q.le, ← Real.rpow_add q]
  simp
theorem q_rpow_standardCharacterExponent (v : Pl k) : ((ptV k v).q : ℝ) ^ (standardCharacterExponent v : ℝ) = (ClassFieldsTheory.H.vol v ^ 2)⁻¹ := by
  have := vol_sq v
  have h0 : ClassFieldsTheory.H.vol v ^ 2 ≠ 0 := pow_ne_zero _ (ClassFieldsTheory.H.vol_pos).ne'
  exact (eq_inv_of_mul_eq_one_right this)
theorem disc_psi (k : Fld) [NumberField k] :
    ∏ᶠ v : Pl k, ((ptV k v).q : ℝ) ^ (standardCharacterExponent v : ℝ) = |(discr k : ℝ)| := by
  have c := ClassFieldsTheory.H.cst_one ClassFieldsTheory.theta k
  have c' : ClassFieldsTheory.H.Cst k = 1 := by exact_mod_cast c
  have hs : (Function.mulSupport fun v : Pl k => ClassFieldsTheory.H.vol v).Finite :=
    (Filter.eventually_cofinite.1 (psi'.ae k)).subset fun v hv h => hv (ClassFieldsTheory.H.vol_one h)
  have hd : 0 < |(discr k : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero k)
  have e : ∏ᶠ v : Pl k, ClassFieldsTheory.H.vol v = (√|(discr k : ℝ)|)⁻¹ := by
    rw [ClassFieldsTheory.H.Cst, inv_eq_one] at c'
    exact eq_inv_of_mul_eq_one_right c'
  simp_rw [q_rpow_standardCharacterExponent]
  rw [finprod_inv_distrib, ← finprod_pow hs, e, inv_pow, inv_inv, Real.sq_sqrt hd.le]
end WeilDeligneDictionary.DiscriminantStandardCharacter
theorem WeilDeligneDictionary.discPsi (k : CharactersWithLocalConditions.Fld) [NumberField k] : ∏ᶠ v : AdelicSymplecticBasics.Pl k, ((WeilDeligneTheory.ptV k v).q : ℝ) ^ (WeilDeligneTheory.nPsi (WeilDeligneTheory.ptV k v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) : ℝ) =
    |(discr k : ℝ)| := WeilDeligneDictionary.DiscriminantStandardCharacter.disc_psi k
end
end
section
namespace WeilDeligneDictionary
theorem everything (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : Main ∧ Conductors ∧ Levels ∧ WeilDeligneDictionary₂ ∧ CondFun :=
  ⟨main_of_supercuspidalCorrespondence S, conductorsS S, levelsS S, dictionary_of_supercuspidal_correspondence S, condFunS S⟩
end WeilDeligneDictionary
end
