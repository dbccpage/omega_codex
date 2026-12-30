import Gln.Functoriality.Statements.ArchimedeanExactness.WeakTensorProduct
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.WeakInductionArchExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar ArchimedeanWeilGroup.WeakTensorArchExactness
open TotallyRealFunctoriality (realParameterOfSum coI)
variable {k' : Fld} [NumberField k']
theorem restrictRealComplex_bind₂ (B : Isob k') (f : CF k' → RealParameter₃) : restrictRealParameterToComplex (B.bind f) = B.bind fun a => restrictRealParameterToComplex (f a) := by
  unfold restrictRealParameterToComplex; rw [Multiset.bind_assoc]
theorem atEm_eq (B : Isob k') (t : k' →+* ℂ) : AdmissibleField.In.atEm (AdmissibleField.In.isobaricFamily B) t = pE B t := by
  unfold AdmissibleField.In.atEm pE
  by_cases h1 : (InfinitePlace.mk t).IsReal
  · have e : ∀ π : CF k', π.f.parameterAtEmbedding t = restrictRealParameterToComplex (π.f.parR ⟨_, h1⟩) := fun π => dif_pos h1
    rw [dif_pos h1]
    simp only [e]
    exact restrictRealComplex_bind₂ B _
  · by_cases h2 : t = (InfinitePlace.mk t).embedding
    · have e : ∀ π : CF k', π.f.parameterAtEmbedding t = π.f.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h1⟩ := fun π => by
        unfold Cusp.parameterAtEmbedding; rw [dif_neg h1, if_pos h2]
      rw [dif_neg h1, if_pos h2]
      simp only [e]
      rfl
    · have e : ∀ π : CF k', π.f.parameterAtEmbedding t = (π.f.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h1⟩).map fun a => (-a.1, a.2) := fun π => by
        unfold Cusp.parameterAtEmbedding; rw [dif_neg h1, if_neg h2]
      rw [dif_neg h1, if_neg h2]
      simp only [e]
      exact Multiset.map_bind _ _ _
theorem small_at {B : Isob k'} (uB : AutomorphicTensorProduct.Unit B) (t : k' →+* ℂ) : ∀ a ∈ AdmissibleField.In.atEm (AdmissibleField.In.isobaricFamily B) t, |a.2.re| < 1 / 2 := by
  unfold AdmissibleField.In.atEm
  split_ifs with h1 h2
  · exact TotallyRealFunctoriality.RealPlaceInduction.small_res (TotallyRealFunctoriality.RealPlaceInduction.small_re RankinSelbergTheory.Main.ms uB _)
  · exact TotallyRealFunctoriality.RealPlaceInduction.small_co RankinSelbergTheory.Main.ms uB _
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact TotallyRealFunctoriality.RealPlaceInduction.small_co RankinSelbergTheory.Main.ms uB _ b hb
end ArchimedeanWeilGroup.WeakInductionArchExactness
namespace ArchimedeanWeilGroup
open WeakTensorArchExactness WeakInductionArchExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar
open TotallyRealFunctoriality (realParameterOfSum coI)
theorem infInd (h : ArchimedeanWeilGroup.WeakLiftArchimedeanExactness) (h5 : ArchimedeanWeilGroup.W5) : AdmissibleField.In.InfInd := by
  intro F K _ _ f B A uB uA W
  obtain ⟨G1, G2⟩ := h F _ _ (fam f B uB) (fam (le_refl F) A uA) (eulerFactor_eventually_eq_of_isWeakInduction BaseChangeAndInduction.Main.glob f uB uA W)
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have g := G1 v
    rw [sum_real_parameters_family, sum_pairRealParameter_family_refl] at g
    refine (g fun a ha => ?_).symm
    rcases Multiset.mem_add.1 ha with ha | ha
    · rcases Multiset.mem_add.1 ha with ha | ha
      · obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 ha
        exact TotallyRealFunctoriality.RealPlaceInduction.small_re RankinSelbergTheory.Main.ms uB w a hw
      · obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 ha
        exact TotallyRealFunctoriality.RealPlaceInduction.small_ind (TotallyRealFunctoriality.RealPlaceInduction.small_co RankinSelbergTheory.Main.ms uB w) a hw
    · exact TotallyRealFunctoriality.RealPlaceInduction.small_re RankinSelbergTheory.Main.ms uA v a ha
  · have g := G2 v
    rw [sum_complex_parameters_family, sum_pairComplexParameter_family_refl] at g
    simp only [atEm_eq]
    refine (g fun a ha => ?_).symm
    rcases Multiset.mem_add.1 ha with ha | ha
    · obtain ⟨t, -, ht⟩ := Multiset.mem_sum.1 ha
      rw [← atEm_eq] at ht
      exact small_at uB t a ht
    · exact TotallyRealFunctoriality.RealPlaceInduction.small_co RankinSelbergTheory.Main.ms uA v a ha
end ArchimedeanWeilGroup
end
