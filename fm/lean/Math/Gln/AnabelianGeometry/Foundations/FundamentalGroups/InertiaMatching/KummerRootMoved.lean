import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.KummerReduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.FiniteGaloisLayersKummer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.StabilizerMovesRoot
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.ProperTrace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

theorem ramifiedRootMoved_holds : RamifiedRootMoved := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs W H hH f y m hy hm hlm
  obtain ⟨hk, hch, hL, hA, halg, -⟩ := hs
  have hl0 : ((l : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro hdv
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 hdv).symm
  letI := layerConstantAlgebra H
  have hF : IsFunField k (towerLayerField H) := isFunField_openLayer hk hL H hH
  have : Algebra.IsAlgebraic L (maximalProLExtension k L A l) := inferInstance
  have hVtop : W.1.comap (fixedLayer H).val.toRingHom ≠ ⊤ :=
    CRdSixC2SecResVal_comap_ne_top (fixedLayer H) W.1 W.2.1
  let V : HPlace k (towerLayerField H) := ⟨W.1.comap (fixedLayer H).val.toRingHom, fun c => W.2.2 c, hVtop⟩
  have hWE : ∀ a : fixedLayer H, algebraMap (fixedLayer H) (maximalProLExtension k L A l) a ∈ W.1 ↔
      a ∈ W.1.comap (fixedLayer H).val.toRingHom := fun _ => Iff.rfl
  obtain ⟨t, ht1, htm, hvf⟩ := hm
  have hvt0 : (W.1.comap (fixedLayer H).val.toRingHom).valuation t ≠ 0 := aRes5H1_unif_ne hVtop htm
  have ht0 : t ≠ 0 := by intro h0; apply hvt0; rw [h0, map_zero]
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvf
    exact (zpow_ne_zero m hvt0) hvf.symm
  have hord : ∀ c : fixedLayer H, c ≠ 0 → ∃ n : ℤ,
      (W.1.comap (fixedLayer H).val.toRingHom).valuation c =
        (W.1.comap (fixedLayer H).val.toRingHom).valuation t ^ n := by
    intro c hc
    obtain ⟨t', ht'⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).1 V
    obtain ⟨D, hD⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).2 c hc
    exact ⟨D V, aRes5H1_ord_of ht1 htm ⟨t', ht'.1, ht'.2, hD V t' ht'⟩⟩
  have hnot : ¬ ∃ c : fixedLayer H, c ^ l = f := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; apply hf0; rw [← hc, zero_pow hl.ne_zero]
    obtain ⟨n, hn⟩ := hord c hc0
    have h1 : (W.1.comap (fixedLayer H).val.toRingHom).valuation t ^ m =
        (W.1.comap (fixedLayer H).val.toRingHom).valuation t ^ (n * l) := by
      rw [← hvf, ← hc, map_pow, hn, ← zpow_natCast, ← zpow_mul]
    have := zpow_injective_of_lt_one hvt0 ht1 h1
    exact hlm ⟨n, by rw [this, mul_comm]⟩
  have hyE : y ∉ fixedLayer H := by
    intro hyE
    exact hnot ⟨⟨y, hyE⟩, Subtype.ext (by simpa using hy)⟩
  obtain ⟨ta, htaH, htay⟩ : ∃ ta ∈ H, ta y ≠ y := by
    by_contra hc
    push Not at hc
    exact hyE ((IntermediateField.mem_fixedField_iff _ _).2 hc)
  have hfix : ∀ c : fixedLayer H, ta (c : maximalProLExtension k L A l) = c := fun c =>
    (IntermediateField.mem_fixedField_iff _ _).1 c.2 ta htaH
  have hfM : (f : maximalProLExtension k L A l) ≠ 0 := fun h => hf0 (by simpa using h)
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hfM; rw [← hy, zero_pow hl.ne_zero]
  set ζ : maximalProLExtension k L A l := ta y / y with hζdef
  have htay' : ta y = ζ * y := by rw [hζdef, div_mul_cancel₀ _ hy0]
  have hζl : ζ ^ l = 1 := by
    rw [hζdef, div_pow, ← map_pow, hy, hfix f, div_self hfM]
  have hζv : W.1.valuation ζ = 1 :=
    glGeoA6_pow_eq_one hl.ne_zero (by rw [← map_pow, hζl, map_one])
  set γ := W.1.valuation (t : maximalProLExtension k L A l) with hγ
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).2 (by simpa using ht0)
  have hγ1 : γ < 1 := (valuation_lt_one_iff_algebraMap (M := maximalProLExtension k L A l) hWE t).1 ht1
  have hc : ∀ c : fixedLayer H, c ≠ 0 → ∃ n : ℤ, W.1.valuation (c : maximalProLExtension k L A l) = γ ^ n := by
    intro c hc
    obtain ⟨n, hn⟩ := hord c hc
    exact ⟨n, valuation_algebraMap_eq_zpow (M := maximalProLExtension k L A l) hWE ht0 hn⟩
  have hmv : W.1.valuation y ^ l = γ ^ m := by
    rw [← map_pow, hy]; exact valuation_algebraMap_eq_zpow (M := maximalProLExtension k L A l) hWE ht0 hvf
  set K₁ : IntermediateField L (maximalProLExtension k L A l) :=
    IntermediateField.adjoin L (((fixedLayer H : IntermediateField L (maximalProLExtension k L A l)) : Set (maximalProLExtension k L A l)) ∪ {y})
    with hK₁
  have hkeep : ∀ a ∈ K₁, (ta a ∈ W.1 ↔ a ∈ W.1) := fun a ha =>
    aRes5H5_keep (fixedLayer H) W.1 hl hy hγ0 hγ1 hc hmv hlm ta hfix htay' hζv a ha
  have hG : IsGalois L (maximalProLExtension k L A l) := tower_isGalois k L A l Set.univ
  have : IsGalois K₁ (maximalProLExtension k L A l) := IsGalois.tower_top_of_isGalois L K₁ (maximalProLExtension k L A l)
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main K₁ (maximalProLExtension k L A l) inferInstance W.1 (W.1.comap ta.toRingHom)
    (fun a => (hkeep a a.2).symm)
  let s : fullTowerGaloisGroup k L A l := σ.restrictScalars L
  have hsK : ∀ x ∈ K₁, s x = x := fun x hx => σ.commutes ⟨x, hx⟩
  have hsH : s ∈ H := by
    rw [mem_iff_fix_fixedField_of_isOpen_tower H hH s]
    intro x hx
    exact hsK x (IntermediateField.subset_adjoin L _ (Or.inl hx))
  have hsy : s y = y := hsK y (IntermediateField.subset_adjoin L _ (Or.inr rfl))
  refine ⟨ta * s, mul_mem htaH hsH, fun a => ?_, ?_⟩
  · exact hσ a
  · rw [AlgEquiv.mul_apply, hsy]; exact htay

end G
end PadicSections

end
