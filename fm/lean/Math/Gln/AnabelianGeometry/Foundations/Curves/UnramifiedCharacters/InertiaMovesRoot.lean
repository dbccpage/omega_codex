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
namespace InertiaMovesRoot

open B

theorem mv {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ} {S : Set (HPlace k L)}
    (hl : l.Prime) (hk : IsAlgClosed k) (hL : IsFunField k L)
    (halg : Algebra.IsAlgebraic L A)
    (W : towerPlace k L A l S) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (f : (IntermediateField.fixedField H)) (y : twT k L A l S) (m : ℤ) (hy : y ^ l = (f : twT k L A l S))
    (hm : HasOrderAtValuationSubring (W.1.comap ((IntermediateField.fixedField H)).val.toRingHom) f m) (hlm : ¬ (l : ℤ) ∣ m) :
    ∃ g ∈ H, g ∈ twStab W ∧ g y ≠ y := by
  haveI := halg
  letI := layerConstantAlgebra H
  have hF : IsFunField k (towerLayerField H) := isFunField_openLayer hk hL H hH
  have : Algebra.IsAlgebraic L (twT k L A l S) := inferInstance
  have hVtop : W.1.comap ((IntermediateField.fixedField H)).val.toRingHom ≠ ⊤ :=
    CRdSixC2SecResVal_comap_ne_top ((IntermediateField.fixedField H)) W.1 W.2.1
  let V : HPlace k (towerLayerField H) := ⟨W.1.comap ((IntermediateField.fixedField H)).val.toRingHom, fun c => W.2.2 c, hVtop⟩
  have hWE : ∀ a : (IntermediateField.fixedField H), algebraMap ((IntermediateField.fixedField H)) (twT k L A l S) a ∈ W.1 ↔
      a ∈ W.1.comap ((IntermediateField.fixedField H)).val.toRingHom := fun _ => Iff.rfl
  obtain ⟨t, ht1, htm, hvf⟩ := hm
  have hvt0 : (W.1.comap ((IntermediateField.fixedField H)).val.toRingHom).valuation t ≠ 0 := aRes5H1_unif_ne hVtop htm
  have ht0 : t ≠ 0 := by intro h0; apply hvt0; rw [h0, map_zero]
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvf
    exact (zpow_ne_zero m hvt0) hvf.symm
  have hord : ∀ c : (IntermediateField.fixedField H), c ≠ 0 → ∃ n : ℤ,
      (W.1.comap ((IntermediateField.fixedField H)).val.toRingHom).valuation c =
        (W.1.comap ((IntermediateField.fixedField H)).val.toRingHom).valuation t ^ n := by
    intro c hc
    obtain ⟨t', ht'⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).1 V
    obtain ⟨D, hD⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).2 c hc
    exact ⟨D V, aRes5H1_ord_of ht1 htm ⟨t', ht'.1, ht'.2, hD V t' ht'⟩⟩
  have hnot : ¬ ∃ c : (IntermediateField.fixedField H), c ^ l = f := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; apply hf0; rw [← hc, zero_pow hl.ne_zero]
    obtain ⟨n, hn⟩ := hord c hc0
    have h1 : (W.1.comap ((IntermediateField.fixedField H)).val.toRingHom).valuation t ^ m =
        (W.1.comap ((IntermediateField.fixedField H)).val.toRingHom).valuation t ^ (n * l) := by
      rw [← hvf, ← hc, map_pow, hn, ← zpow_natCast, ← zpow_mul]
    have := zpow_injective_of_lt_one hvt0 ht1 h1
    exact hlm ⟨n, by rw [this, mul_comm]⟩
  have hyE : y ∉ (IntermediateField.fixedField H) := by
    intro hyE
    exact hnot ⟨⟨y, hyE⟩, Subtype.ext (by simpa using hy)⟩
  obtain ⟨ta, htaH, htay⟩ : ∃ ta ∈ H, ta y ≠ y := by
    by_contra hc
    push Not at hc
    exact hyE ((IntermediateField.mem_fixedField_iff _ _).2 hc)
  have hfix : ∀ c : (IntermediateField.fixedField H), ta (c : twT k L A l S) = c := fun c =>
    (IntermediateField.mem_fixedField_iff _ _).1 c.2 ta htaH
  have hfM : (f : twT k L A l S) ≠ 0 := fun h => hf0 (by simpa using h)
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hfM; rw [← hy, zero_pow hl.ne_zero]
  set ζ : twT k L A l S := ta y / y with hζdef
  have htay' : ta y = ζ * y := by rw [hζdef, div_mul_cancel₀ _ hy0]
  have hζl : ζ ^ l = 1 := by
    rw [hζdef, div_pow, ← map_pow, hy, hfix f, div_self hfM]
  have hζv : W.1.valuation ζ = 1 :=
    glGeoA6_pow_eq_one hl.ne_zero (by rw [← map_pow, hζl, map_one])
  set γ := W.1.valuation (t : twT k L A l S) with hγ
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).2 (by simpa using ht0)
  have hγ1 : γ < 1 := (valuation_lt_one_iff_algebraMap (M := twT k L A l S) hWE t).1 ht1
  have hc : ∀ c : (IntermediateField.fixedField H), c ≠ 0 → ∃ n : ℤ, W.1.valuation (c : twT k L A l S) = γ ^ n := by
    intro c hc
    obtain ⟨n, hn⟩ := hord c hc
    exact ⟨n, valuation_algebraMap_eq_zpow (M := twT k L A l S) hWE ht0 hn⟩
  have hmv : W.1.valuation y ^ l = γ ^ m := by
    rw [← map_pow, hy]; exact valuation_algebraMap_eq_zpow (M := twT k L A l S) hWE ht0 hvf
  set K₁ : IntermediateField L (twT k L A l S) :=
    IntermediateField.adjoin L ((((IntermediateField.fixedField H) : IntermediateField L (twT k L A l S)) : Set (twT k L A l S)) ∪ {y})
    with hK₁
  have hkeep : ∀ a ∈ K₁, (ta a ∈ W.1 ↔ a ∈ W.1) := fun a ha =>
    aRes5H5_keep ((IntermediateField.fixedField H)) W.1 hl hy hγ0 hγ1 hc hmv hlm ta hfix htay' hζv a ha
  have hG : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  have : IsGalois K₁ (twT k L A l S) := IsGalois.tower_top_of_isGalois L K₁ (twT k L A l S)
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main K₁ (twT k L A l S) inferInstance W.1 (W.1.comap ta.toRingHom)
    (fun a => (hkeep a a.2).symm)
  let s : towerGaloisGroup₂ k L A l S := σ.restrictScalars L
  have hsK : ∀ x ∈ K₁, s x = x := fun x hx => σ.commutes ⟨x, hx⟩
  have hsH : s ∈ H := by
    rw [mem_iff_fix_fixedField_of_isOpen_tower H hH s]
    intro x hx
    exact hsK x (IntermediateField.subset_adjoin L _ (Or.inl hx))
  have hsy : s y = y := hsK y (IntermediateField.subset_adjoin L _ (Or.inr rfl))
  refine ⟨ta * s, mul_mem htaH hsH, fun a => ?_, ?_⟩
  · exact hσ a
  · rw [AlgEquiv.mul_apply, hsy]; exact htay

end InertiaMovesRoot
end G
end PadicSections

end
