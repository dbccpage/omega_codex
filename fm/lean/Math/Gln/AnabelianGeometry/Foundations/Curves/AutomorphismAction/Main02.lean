import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Values
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open PadicSections.B GaloisActionLift DivisorPushAutomorphism ExpansionUnderAutomorphism

theorem ac_of (hGn : PlaceDivisorTowerClause) : PlaceDivisorThirdStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC
  have hCf := laurentExpansion_Cf_holds p K k Ω hp hU C hC
  refine ⟨galois_one_smul_divisor C hC, galois_mul_smul_divisor C hC, fun σ => ⟨fun X => ⟨deg_push _ X, ?_, mem_riemannRochSpace_iff_mem_push _ X⟩,
    fun V t j f ht => ⟨unif_push _ ht, ?_⟩, fun L V hPt hσ => ?_⟩⟩
  · unfold Cv.ℓ Cv.gs
    exact finrank_push (C.lift σ) σ.toRingEquiv (lift_alg C hC σ) X
  · obtain ⟨a, ha⟩ := ((hCf V t ht).1 f).exists
    have ht' : B.IsUnif (C.gp σ V) ((C.lift σ).σ t) := unif_push _ ht
    rw [laurentCoeff_eq_of_isExp₂ C ((hCf V t ht).1 f) ha j,
      laurentCoeff_eq_of_isExp₂ C ((hCf _ _ ht').1 ((C.lift σ).σ f)) (isExp_push C hC σ ha) j]
  · refine (hGn p K k Ω hp hU C hC).2.1 (C.gp σ V) V (fun f hf0 hfV => ?_)
    have hfV' : f ∈ (C.gp σ V).1 := by
      change (C.lift σ).σ.symm f ∈ V.1
      rw [lift_symm_F0 C hC σ hf0]; exact hfV
    refine ⟨hfV', ?_⟩
    have hFL : f ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Set.mem_union_left _ hf0)
    obtain ⟨a, haL, ha⟩ := hPt.2 f hFL hfV
    rw [placeValue_eq_of_valuation_sub_lt_one₅ C V ha]
    apply placeValue_eq_of_valuation_sub_lt_one₅ C
    have hsa : σ.symm a = a := σ.symm_apply_eq.2 (hσ a haL).symm
    have h := (HPlace.push_lt_iff (C.lift σ) V (f - algebraMap Ω C.F a) 1).2 (by
      rw [map_sub, lift_symm_F0 C hC σ hf0, lift_symm_alg C hC, hsa, map_one, map_one]; exact ha)
    change (HPlace.push (C.lift σ) V).1.valuation _ < 1
    simpa using h

end PadicSections.G.ThetaVarieties
