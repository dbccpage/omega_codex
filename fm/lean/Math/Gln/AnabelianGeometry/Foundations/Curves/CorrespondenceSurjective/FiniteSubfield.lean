import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConstantFieldFinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.ConstantFieldChange
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.RootsFixed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.ConjugatesInLevelZero
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main

noncomputable section

namespace PadicSections
namespace G
namespace LevelFiniteSubfield

open HE ConstantsValuationRigidity

variable {p : ℕ} [hp : Fact p.Prime]

def primeSubfieldOfDatum {K : Type} [Field K] (D : Datum K) [CharP D.Om p] : Subfield D.Om where
  carrier := CkP p D
  zero_mem' := by
    show (0 : D.Om) ^ p = 0
    exact zero_pow hp.out.ne_zero
  one_mem' := by
    show (1 : D.Om) ^ p = 1
    exact one_pow _
  add_mem' := fun {a b} ha hb => by
    have ha' : a ^ p = a := ha
    have hb' : b ^ p = b := hb
    show (a + b) ^ p = a + b
    rw [add_pow_char, ha', hb']
  mul_mem' := fun {a b} ha hb => by
    have ha' : a ^ p = a := ha
    have hb' : b ^ p = b := hb
    show (a * b) ^ p = a * b
    rw [mul_pow, ha', hb']
  neg_mem' := fun {a} ha => by
    have ha' : a ^ p = a := ha
    show (-a) ^ p = -a
    have h := (frobenius D.Om p).map_neg a
    rw [frobenius_def, frobenius_def] at h
    rw [h, ha']
  inv_mem' := fun a ha => by
    have ha' : a ^ p = a := ha
    show a⁻¹ ^ p = a⁻¹
    rw [inv_pow, ha']

theorem finite_CkP {K : Type} [Field K] (D : Datum K) : (CkP p D).Finite := by
  classical
  apply ((Polynomial.X ^ p - Polynomial.X : Polynomial D.Om).roots.toFinset.finite_toSet).subset
  intro x hx
  have hx' : x ^ p = x := hx
  have hne := FiniteField.X_pow_card_sub_X_ne_zero D.Om hp.out.one_lt
  simp [Polynomial.mem_roots hne, hx']

theorem roots_fd {K : Type} [Field K] (l b : ℕ) (hl : 0 < l) :
    FiniteDimensional K (adjRoots (K := K) l b) := by
  classical
  have hfin : {x : Cl K | x ^ (l ^ b) = 1}.Finite := by
    apply ((Polynomial.nthRoots (l ^ b) (1 : Cl K)).toFinset.finite_toSet).subset
    intro x hx
    have hx' : x ^ (l ^ b) = 1 := hx
    simp [Polynomial.mem_nthRoots (pow_pos hl b), hx']
  haveI : Finite {x : Cl K | x ^ (l ^ b) = 1} := hfin.to_subtype
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

end LevelFiniteSubfield
end G
end PadicSections

end
