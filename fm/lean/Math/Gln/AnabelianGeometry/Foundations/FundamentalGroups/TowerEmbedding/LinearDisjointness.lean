import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.ConstantCurveClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.TensorProductDomain

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem linearDisjoint_of_isSeparable_of_algClosedIn {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : IntermediateField K Ω)
    (hA : ∀ a : A, IsIntegral K a → a ∈ Set.range (algebraMap K A)) (B : IntermediateField K Ω)
    [Algebra.IsSeparable K B] : B.LinearDisjoint A := by
  rw [IntermediateField.linearDisjoint_iff]
  apply Submodule.LinearDisjoint.of_linearDisjoint_fg_left
  intro M' hM' hfg
  obtain ⟨S, rfl⟩ := hfg
  have hSB : (S : Set Ω) ⊆ B := fun x hx => hM' (Submodule.subset_span hx)
  have hSi : ∀ x ∈ (S : Set Ω), IsIntegral K x := fun x hx =>
    (Algebra.IsSeparable.isSeparable K (⟨x, hSB hx⟩ : B)).isIntegral.map B.val
  let E := IntermediateField.adjoin K (S : Set Ω)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin hSi
  have hEB : E ≤ B := IntermediateField.adjoin_le_iff.2 hSB
  have : Algebra.IsSeparable K E :=
    Algebra.IsSeparable.of_algHom _ _ (IntermediateField.inclusion hEB)
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K E
  have hβi : IsIntegral K (E.val β) := (IsIntegral.of_finite K β).map E.val
  have hle : Submodule.span K (S : Set Ω) ≤
      (IntermediateField.adjoin K {E.val β}).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    intro s hs
    have hsE : s ∈ E := IntermediateField.subset_adjoin K _ hs
    have h1 : (⟨s, hsE⟩ : E) ∈ IntermediateField.adjoin K {β} := by rw [hβ]; trivial
    have h2 : E.val ⟨s, hsE⟩ ∈ (IntermediateField.adjoin K {β}).map E.val :=
      ⟨_, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    exact h2
  have hd := linearDisjoint_adjoin_simple_of_isIntegral A hA hβi
  rw [IntermediateField.linearDisjoint_iff] at hd
  exact Submodule.LinearDisjoint.of_le_left_of_flat hd hle

theorem linearIndependent_embedding_of_isSeparable (hSet : RankOneOverPlace) (hC : ConstantCurveGaussReduction) {k L A F AA : Type} [Field k]
    [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Field F]
    [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] (hB : IsBaseChangeFunctionField k L A F)
    (E : IntermediateField L A) [Algebra.IsSeparable L E] (ι : E →+* AA)
    (hι : ∀ a : L, ι (algebraMap L E a) = algebraMap F AA (algebraMap L F a))
    (J : Type) (b : J → E) (hb : LinearIndependent L b) :
    LinearIndependent F (fun j => ι (b j)) := by
  let _ : Algebra L AA := ((algebraMap F AA).comp (algebraMap L F)).toAlgebra
  have : IsScalarTower L F AA := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f := IsScalarTower.toAlgHom L F AA
  let Fr : IntermediateField L AA := f.fieldRange
  have hA : ∀ a : Fr, IsIntegral L a → a ∈ Set.range (algebraMap L Fr) := by
    rintro ⟨a, y, rfl⟩ ha
    have hy : IsIntegral L y := by
      have h1 : IsIntegral L (f y) := by
        have := ha.map Fr.val
        simpa using this
      exact (isIntegral_algHom_iff f f.toRingHom.injective).1 h1
    obtain ⟨c, hc⟩ := mem_range_of_isIntegral_baseChange hSet hC hB y hy
    refine ⟨c, Subtype.ext ?_⟩
    change algebraMap L AA c = f y
    rw [← hc, AlgHom.commutes]
  let ιa : E →ₐ[L] AA := { ι with commutes' := hι }
  let Kι : IntermediateField L AA := ιa.fieldRange
  let eK : E ≃ₐ[L] Kι := AlgEquiv.ofInjectiveField ιa
  have : Algebra.IsSeparable L Kι := Algebra.IsSeparable.of_algHom _ _ eK.symm.toAlgHom
  have H : Kι.LinearDisjoint Fr := linearDisjoint_of_isSeparable_of_algClosedIn Fr hA Kι
  have h1 : LinearIndependent L (eK ∘ b) := hb.map' eK.toLinearEquiv.toLinearMap
    (LinearEquiv.ker _)
  have h2 := H.linearIndependent_left h1
  let eF : F ≃ₐ[L] Fr := AlgEquiv.ofInjectiveField f
  have h3 := h2.map_of_injective_injectiveₛ (R' := F) (M' := AA) eF (AddMonoidHom.id AA)
    eF.injective (fun _ _ h => h) (fun r m => by
      simp only [AddMonoidHom.id_apply]
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl)
  exact h3

end G
end PadicSections
