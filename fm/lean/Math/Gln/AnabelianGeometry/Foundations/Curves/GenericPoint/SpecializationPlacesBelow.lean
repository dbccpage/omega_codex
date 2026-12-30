import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.SpecializationRegularity
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.PlaceFromPoint
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Constants
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Valuations
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Splitting

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F K₁ : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]
  {q : ℕ} {b : Fin q → F}

theorem mem_placeBelow_and_valueAtPlace_eq (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (P : HPlace k K₁) (hreg : ∀ a : GeneratedSubalgebra k b, z a ∈ P.1) :
    ∀ a : GeneratedSubalgebra k b, (a : F) ∈ (VBelowMap.placeBelowAlongEmbedding hF hK z P).1 ∧
      ValueAtPlace₂ hF (VBelowMap.placeBelowAlongEmbedding hF hK z P) a = ValueAtPlace₂ hK P (z a) := by
  intro a
  have hmem : (a : F) ∈ (VBelowMap.placeBelowAlongEmbedding hF hK z P).1 := hreg a
  refine ⟨hmem, valueAtPlace₂_eq hF _ ?_⟩
  have h := (valuation_comap_lt_one_iff₁₅ z.toRingHom P.1 (VBelowMap.placeBelowAlongEmbedding hF hK z P).1 rfl
    ((a : F) - algebraMap k F (ValueAtPlace₂ hK P (z a)))).2
  apply h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, AlgHom.commutes]
  exact valueAtPlace₂_spec hK P (hreg a)

theorem valueAtPlace_below_copy (hF : IsFunField k F) (hK : IsFunField k K₁) [IsFractionRing (GeneratedSubalgebra k b) F]
    (hnc : ∃ a ∈ GeneratedSubalgebra k b, a ∉ Set.range (algebraMap k F)) (ψ : GeneratedSubalgebra k b →ₐ[k] K₁) :
    ∃ (z : (F →ₐ[k] K₁) ⊕ HPlace k F) (Qf : HPlace k K₁ → HPlace k F), ∀ P : HPlace k K₁,
      GeneralizedPointSubring z P = (Qf P).1 ∧ GeneralizedPointDivisor z P = Finsupp.single (Qf P) 1 ∧
      ((∀ a : GeneratedSubalgebra k b, ψ a ∈ P.1) → ∀ a : GeneratedSubalgebra k b,
        (a : F) ∈ (Qf P).1 ∧ ValueAtPlace₂ hF (Qf P) a = ValueAtPlace₂ hK P (ψ a)) := by
  classical
  by_cases hinj : Function.Injective ψ
  · let z : F →ₐ[k] K₁ := IsFractionRing.liftAlgHom (K := F) hinj
    have hz : ∀ a : GeneratedSubalgebra k b, z a = ψ a := fun a => IsFractionRing.lift_algebraMap hinj a
    refine ⟨Sum.inl z, VBelowMap.placeBelowAlongEmbedding hF hK z, fun P => ⟨rfl, VBelowMap.VPt_eq_single_zP hF hK z P, fun hr => ?_⟩⟩
    intro a
    have := mem_placeBelow_and_valueAtPlace_eq hF hK z P (fun a => by rw [hz]; exact hr a) a
    rwa [hz] at this
  · obtain ⟨χ, hχ⟩ := nonInjectiveMapValuedInConstants_holds k F K₁ hF hK q b ψ hinj
    obtain ⟨Q, hQA, hQv⟩ := pointIsValueAtPlace_holds k F hF (GeneratedSubalgebra k b) χ hnc
    refine ⟨Sum.inr Q, fun _ => Q, fun P => ⟨rfl, rfl, fun _ a => ⟨hQA a a.2, ?_⟩⟩⟩
    rw [valueAtPlace₂_eq hF Q (hQv a), hχ a]
    symm
    apply valueAtPlace₂_eq hK P
    simp

end G
end PadicSections

end
