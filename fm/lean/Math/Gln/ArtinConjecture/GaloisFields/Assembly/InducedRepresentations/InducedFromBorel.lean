import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.InducedCase
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CMBaseFieldCondition
open DworkFamily.St ArtinGalois.FieldTowers

theorem base_of_base' (k : Fld) [NumberField k] [IsCMField k] (h : BaseField' k) : BaseField k := by
  intro P
  by_contra hc
  push Not at hc
  let A := 𝓞 (maximalRealSubfield k)
  let G := Gal(k/maximalRealSubfield k)
  haveI : Algebra.IsUnramifiedAt A P.asIdeal := h.1 P
  haveI : IsGaloisGroup G A (𝓞 k) := IsGaloisGroup.of_isFractionRing G A (𝓞 k) (maximalRealSubfield k) k
  haveI : (P.asIdeal.under A).IsMaximal := Ideal.IsMaximal.under A P.asIdeal
  haveI : PerfectField (P.asIdeal.under A).ResidueField := by infer_instance
  have hm : IsCMField.complexConj k ∈ P.asIdeal.inertia G := by
    intro x
    exact hc x (IsCMField.complexConj k • x) rfl
  have hcard : Nat.card (P.asIdeal.inertia G) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := G) (P.asIdeal.under A) P.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (P.asIdeal.under A) P.asIdeal G,
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
  have := (Subgroup.eq_bot_of_card_eq _ hcard)
  exact IsCMField.complexConj_ne_one k (Subgroup.mem_bot.1 (this ▸ hm))

end ArtinGaloisProofs.CMBaseFieldCondition

theorem ArtinGalois.InducedPrimeRankCase.cmBaseFieldCondition_holds : ArtinGalois.InducedPrimeRankCase.InducedEstimateOfTower := by
  unfold ArtinGalois.InducedPrimeRankCase.InducedEstimateOfTower
  intro hW hEx h10 hBr hT k k' L K _ _ _ hS hb hH B hB
  haveI : NumberField L := { to_finiteDimensional := hS.fin }
  obtain ⟨T, rfl⟩ := hT k k' L K hS B hB
  exact hBr k k' L K hS T (ArtinGaloisProofs.CMBaseFieldCondition.base_of_base' k hb) (h10 _ (hEx hW k k' L K hS hb hH T))
