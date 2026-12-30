import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem local_subgroup_family_lemma : LocalSubgroupFamilyLemma := by
  intro p _ G W _ _ _ χ J hA
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨fun U hU => ⟨h1.comp continuous_subtype_val, fun w => ?_, fun V ψ hψ hk => ?_⟩, fun J' hJ => ⟨h1, fun w => ?_, fun V ψ hψ hk => ?_⟩⟩
  · obtain ⟨g, hg, hi⟩ := h2 w
    haveI : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
    obtain ⟨m, hm, -, hu⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (U.index_ne_zero_of_finite) g
    refine ⟨⟨g ^ m, hu⟩, (J w).pow_mem hg m, ?_⟩
    change ¬ IsOfFinOrder (χ (g ^ m))
    rw [map_pow, isOfFinOrder_pow]
    rintro (h | h)
    · exact hi h
    · exact hm.ne' h
  · let V' : OpenSubgroup G := ⟨V.toSubgroup.map U.subtype, hU.isOpenMap_subtype_val _ V.isOpen⟩
    have a1 : ∀ v : V', v.1 ∈ U := by
      rintro ⟨_, u, hu, rfl⟩
      exact u.2
    have a2 : ∀ v : V', (⟨v.1, a1 v⟩ : U) ∈ V := by
      rintro ⟨_, u, hu, rfl⟩
      exact hu
    let ι : V' →* V := ⟨⟨fun v => ⟨⟨v.1, a1 v⟩, a2 v⟩, rfl⟩, fun _ _ => rfl⟩
    have hι : Continuous ι := (continuous_subtype_val.subtype_mk a1).subtype_mk a2
    have := h3 V' (ψ.comp ι) (hψ.comp hι) (fun w g hg => hk w (ι g) hg)
    ext v
    exact congrArg toAdd (DFunLike.congr_fun this ⟨v.1.1, v.1, v.2, rfl⟩)
  · obtain ⟨g, hg, hi⟩ := h2 w
    obtain ⟨m, hm, -, hu⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (hJ w) hg
    refine ⟨g ^ m, hu.1, ?_⟩
    rw [map_pow, isOfFinOrder_pow]
    rintro (h | h)
    · exact hi h
    · exact hm.ne' h
  · refine h3 V ψ hψ fun w g hg => ?_
    obtain ⟨m, hm, -, hu⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (hJ w) hg
    have := congrArg toAdd (hk w (g ^ m) hu.1)
    rw [map_pow, toAdd_pow, toAdd_one, smul_eq_zero] at this
    exact this.resolve_left hm.ne'
end ProPGrothendieck.MeasureValuedCocycles
