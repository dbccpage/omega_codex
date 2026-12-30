import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FamilyCharactersRank
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver)
variable {k K : Fld} [NumberField k] [NumberField K]

theorem mackey_restriction_family (c : UnitaryHeckeCharacterOver k) (hk : k ≤ K) : ∃ F : Multiset (UnitaryHeckeCharacterOver K),
    (∀ c' ∈ F, ∃ s ∈ Gal k, c'.K = K ⊔ LocalLanglandsCorrespondence.mr.cf s c.K) ∧ ∀ P hP, LocalLanglandsCorrespondence.RR F P = restrictConjCharacter (PolarisedDeformation.pt K P hP).W 1 (c.R P) := by
  have e : LocalLanglandsCorrespondence.mr.Eqv (Gal c.K) (LocalLanglandsCorrespondence.hq c.χ) := fun h hh P g => LocalLanglandsCorrespondence.mr.hq_smul_conj c.χ hh P g
  obtain ⟨D, _, s, hs, M⟩ := LocalLanglandsCorrespondence.mr.mackey (H := Gal k) (H' := Gal K) (H₀ := Gal c.K) (Gal_anti hk) e
  let cd : D → UnitaryHeckeCharacterOver K := fun d => ⟨K ⊔ LocalLanglandsCorrespondence.mr.cf (s d) c.K, le_sup_left,
    LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le_sup_right (LocalLanglandsCorrespondence.mr.trH (LocalLanglandsCorrespondence.mr.cfe (s d) c.K) c.χ), LocalLanglandsCorrespondence.mr.unitary_heckeCharCompNorm₂ _ (LocalLanglandsCorrespondence.mr.unitary_transportHecke c.u)⟩
  refine ⟨(Finset.univ : Finset D).val.map cd, fun c' m => ?_, fun P hP => ?_⟩
  · obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨s d, hs d, rfl⟩
  have hC : ∀ d x, x ∈ Gal (K ⊔ LocalLanglandsCorrespondence.mr.cf (s d) c.K) ↔ x ∈ Gal K ∧ (s d)⁻¹ * x * s d ∈ Gal c.K := fun d x => by
    rw [Gal_sup, Subgroup.mem_inf, LocalLanglandsCorrespondence.mr.mem_gal_conjField_iff]
  have M' := M (fun d => Gal (K ⊔ LocalLanglandsCorrespondence.mr.cf (s d) c.K)) hC P
  have hR : LocalLanglandsCorrespondence.RR ((Finset.univ : Finset D).val.map cd) P = ∑ d, (cd d).R P := by
    simp only [LocalLanglandsCorrespondence.RR, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]
  funext g
  rw [hR, Finset.sum_apply]
  by_cases hg : g ∈ WW K P
  · rw [restrictConjCharacter_of_mem (show g ∈ (PolarisedDeformation.pt K P hP).W from hg)]; simp only [inv_one, one_mul, mul_one]
    rw [LocalLanglandsCorrespondence.mr.R_eq, M']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LocalLanglandsCorrespondence.mr.R_eq, LocalLanglandsCorrespondence.mr.ind, LocalLanglandsCorrespondence.mr.ind]; refine finsum_congr fun q => ?_
    rw [LocalLanglandsCorrespondence.mr.fr, LocalLanglandsCorrespondence.mr.term LocalLanglandsCorrespondence.galA c.χ (s d) (Quotient.out q).2 hP g, if_pos hg]; rfl
  · rw [restrictConjCharacter_of_not_mem (show g ∉ (PolarisedDeformation.pt K P hP).W from hg)]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [LocalLanglandsCorrespondence.mr.R_eq, LocalLanglandsCorrespondence.mr.ind]; refine (finsum_congr fun q => ?_).trans finsum_zero
    rw [LocalLanglandsCorrespondence.mr.fr, LocalLanglandsCorrespondence.mr.term LocalLanglandsCorrespondence.galA c.χ (s d) (Quotient.out q).2 hP g, if_neg hg]
end CMBaseChange
