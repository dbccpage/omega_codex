import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.Statements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.PrimeStep
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.PrimeDegreeCyclicChain
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam

theorem frobUp_aux (K K1 : Fld) [NumberField K] [NumberField K1] (hle : K ≤ K1) (w : RamanujanSelberg.Pl K) (P : Ideal Zb) (f : AbsGaloisRat)
    (hP : Lies P w) (hf : IsFrob K P f) (hm : f ∈ Gal K1) :
    ∃ u : RamanujanSelberg.Pl K1, Lies P u ∧ IsFrob K1 P f ∧ LiesOverWithResidueDegree u w 1 := by
  have hPm := hP.1
  haveI := hPm.isPrime
  obtain ⟨d, d0, hd⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hle P
  have hw : f ∈ WeilDeligneTheory.WW K1 P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) hle ▸ Subgroup.mem_inf.2 ⟨WeilDeligneTheory.mem_weilGroup_of_isFrob hf, hm⟩
  have hdeg := WeilDeligneTheory.deg_sub hle hd hw
  rw [WeilDeligneTheory.deg_frob hf] at hdeg
  obtain rfl : d = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) hdeg.symm
  refine ⟨TotallyRealModularity.pl K1 P hPm, ArtinGaloisProofs.DescendedBaseChange.lies_pl_of_isMaximal hPm, (WeilDeligneTheory.deg_eq_one hw).1 (by simpa using hdeg.symm), ?_⟩
  rw [ArtinGaloisProofs.DescendedBaseChange.eq_place_of_lies hP]
  exact ArtinGaloisProofs.DescendedBaseChange.liesOverWithResidueDegree_pl hPm hd

end ArtinGaloisProofs.PrimeDegreeCyclicChain
end
