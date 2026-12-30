import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Weights
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.WeightComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.AssociatedFormParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.SphericalVector
import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.StepFromParameters
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.BasicWeightAtInfinity
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

def bw (b κ N : ℕ) : Multiset ℂ := (Finset.univ : Finset (Fin N)).val.map fun i => (((κ : ℤ) * ((b : ℤ) - i.val) : ℤ) : ℂ)

theorem basicWeight_map_neg (b κ N : ℕ) (hN : N = 2 * b + 1) : (bw b κ N).map (fun z => -z) = bw b κ N := by
  unfold bw
  conv_rhs => rw [← Multiset.map_univ_val_equiv (Fin.revPerm : Equiv.Perm (Fin N)), Multiset.map_map]
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
  have hi := i.2
  have e : ((N - (i.val + 1) : ℕ) : ℤ) = (N : ℤ) - (i.val + 1) := by push_cast [Nat.cast_sub (by omega : i.val + 1 ≤ N)]; ring
  rw [e]
  subst hN
  push_cast
  ring

theorem pz_map_neg_eq_qz₂ (X : Multiset (ℤ × ℂ)) : AutomorphicRepresentationsGL.pz (X.map fun x => (-x.1, x.2)) = AutomorphicRepresentationsGL.antiholomorphicExponents X := by
  simp only [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun x _ => ?_
  push_cast
  ring

theorem qz_map_neg_fst_eq_pz (X : Multiset (ℤ × ℂ)) : AutomorphicRepresentationsGL.antiholomorphicExponents (X.map fun x => (-x.1, x.2)) = AutomorphicRepresentationsGL.pz X := by
  simp only [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun x _ => ?_
  push_cast
  ring


variable {B : Base} {D : Datum B}

theorem lamOf_a (χ : Arith D) (hm : ∀ τ, χ.m τ = 0) (τ : D.F →+* Ql B.p) (i : Fin D.N) :
    (lamOf χ).a τ i = (B.κ : ℤ) * ((B.b : ℤ) - i.val) := by
  simp [RegularWeightTuple.a, lamOf, basic, hm]

theorem pz_parOf_eq_basicWeight (χ : Arith D) (hm : ∀ τ, χ.m τ = 0) (τ : D.F →+* Ql B.p) :
    AutomorphicRepresentationsGL.pz (parOf (lamOf χ) τ) = bw B.b B.κ D.N := by
  simp only [AutomorphicRepresentationsGL.pz, parOf, bw, Multiset.map_map, Function.comp_def, lamOf_a χ hm]
  refine Multiset.map_congr rfl fun i _ => ?_
  push_cast
  ring

theorem qz_parOf_eq_basicWeight (χ : Arith D) (hm : ∀ τ, χ.m τ = 0) (τ : D.F →+* Ql B.p) :
    AutomorphicRepresentationsGL.antiholomorphicExponents (parOf (lamOf χ) τ) = bw B.b B.κ D.N := by
  rw [← basicWeight_map_neg B.b B.κ D.N B.hp]
  simp only [AutomorphicRepresentationsGL.antiholomorphicExponents, parOf, bw, Multiset.map_map, Function.comp_def, lamOf_a χ hm]
  refine Multiset.map_congr rfl fun i _ => ?_
  push_cast
  ring

end ArtinGaloisProofs.BasicWeightAtInfinity
