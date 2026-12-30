import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.ConstantsInclusion

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace G

theorem exists_card_constants_eq_pow_dvd_finrank (ka K E : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field E]
    [Algebra K E] [FiniteDimensional K E]
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (ka' : Subfield E) [Finite ka']
    (hE : ∀ a : E, IsAlgebraic ka' a → a ∈ Set.range (algebraMap ka' E)) :
    ∃ r : ℕ, Nat.card ka' = Nat.card ka ^ r ∧ r ∣ Module.finrank K E := by
  classical
  let _ : Algebra ka E := ((algebraMap K E).comp (algebraMap ka K)).toAlgebra
  have : IsScalarTower ka K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Fintype ka := Fintype.ofFinite ka
  have hmem : ∀ x : ka, algebraMap ka E x ∈ ka' := algebraMap_const_mem_constantField ka K E ka' hE
  let F : IntermediateField ka E := { ka' with algebraMap_mem' := hmem }
  have : Finite F := (inferInstance : Finite ka')
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ka'ˣ)
  set α : E := ((g : ka') : E) with hα
  have hαF : α ∈ F := (g : ka').2
  have hset : ∀ z : E, z ∈ ka' ↔ z ∈ ka⟮α⟯ := by
    intro z
    constructor
    · intro hz
      by_cases h0 : z = 0
      · rw [h0]; exact zero_mem _
      · have hne : (⟨z, hz⟩ : ka') ≠ 0 := fun h => h0 (congrArg Subtype.val h)
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 _ hne))
        have h1 : ((g ^ n : ka'ˣ) : ka') = (g : ka') ^ n := Units.val_zpow_eq_zpow_val g n
        have h2 : (((g : ka') ^ n : ka') : E) = α ^ n := map_zpow₀ ka'.subtype _ n
        have hz' : z = α ^ n := by
          rw [← h2, ← h1, hn]; rfl
        rw [hz']
        exact zpow_mem (IntermediateField.mem_adjoin_simple_self ka α) n
    · intro hz
      have hle : ka⟮α⟯ ≤ F := IntermediateField.adjoin_simple_le_iff.mpr hαF
      exact hle hz
  have hint : IsIntegral ka α := (IsIntegral.of_finite ka (⟨α, hαF⟩ : F)).map F.val
  have hiK : IsIntegral K α := IsIntegral.of_finite K α
  have hdvd := minpoly.dvd_map_of_isScalarTower ka K α
  have hcoef : ∀ n, (minpoly K α).coeff n ∈ Set.range (algebraMap ka K) := fun n =>
    hK _ (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hint) (minpoly.monic hiK)
      hdvd n).isAlgebraic
  obtain ⟨g0, hmap, hdeg, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoef) (minpoly.monic hiK)
  have hroot : aeval α g0 = 0 := by
    rw [← aeval_map_algebraMap K, hmap, minpoly.aeval]
  have hle1 : (minpoly ka α).natDegree ≤ (minpoly K α).natDegree := by
    rw [← hdeg]; exact natDegree_le_natDegree (minpoly.min ka α hmon hroot)
  have hle2 : (minpoly K α).natDegree ≤ (minpoly ka α).natDegree := by
    have := natDegree_le_of_dvd hdvd ((minpoly.monic hint).map (algebraMap ka K)).ne_zero
    rwa [natDegree_map] at this
  refine ⟨(minpoly ka α).natDegree, ?_, ?_⟩
  · have : Finite ka⟮α⟯ := Finite.of_equiv _ (Equiv.subtypeEquivRight hset)
    have : Fintype ka⟮α⟯ := Fintype.ofFinite _
    rw [Nat.card_congr (Equiv.subtypeEquivRight hset), ← IntermediateField.adjoin.finrank hint,
      Nat.card_eq_fintype_card (α := ka⟮α⟯), Nat.card_eq_fintype_card (α := ka),
      Module.card_eq_pow_finrank (K := ka) (V := ka⟮α⟯)]
  · rw [le_antisymm hle1 hle2]
    exact minpoly.degree_dvd hiK

theorem constantFieldCardOfExtension_holds : PadicSections.G.FunctionFieldLFunctionRoots.ConstantFieldCardOfExtension := by
  intro p _ ka K _ _ _ _ _ hK E hfd ka' _ hE'
  exact exists_card_constants_eq_pow_dvd_finrank ka K E hK.2.2 ka' hE'.2.2

end G
end PadicSections
