import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

namespace PullbackAdditiveUnique

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem sa_val_ne_zero (z : F →ₐ[k] K₁) (P : HPlace k K₁) {V : HPlace k F} {t : F}
    (ht : IsUnif V t) : P.1.valuation (z t) ≠ 0 := by
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  have hzt0 : z t ≠ 0 := fun h => ht0 (z.toRingHom.injective (by change z t = z 0; rw [h, map_zero]))
  exact (Valuation.ne_zero_iff _).2 hzt0

theorem sa_add (z : F →ₐ[k] K₁) (D E : HDiv k F) (D' E' : HDiv k K₁) (hD : IsDivisorPullback z D D')
    (hE : IsDivisorPullback z E E') : IsDivisorPullback z (D + E) (D' + E') := by
  intro P T hT
  refine ⟨fun V t hV ht => ?_, fun h => ?_⟩
  · rw [Finsupp.add_apply, Finsupp.add_apply, zpow_add₀ (sa_val_ne_zero z P ht),
      zpow_add₀ (Voc_unif_ne_zero P hT), (hD P T hT).1 V t hV ht, (hE P T hT).1 V t hV ht]
  · rw [Finsupp.add_apply, (hD P T hT).2 h, (hE P T hT).2 h, add_zero]

theorem sa_uniq [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (D : HDiv k F) (D₁ D₂ : HDiv k K₁) (h₁ : IsDivisorPullback z D D₁) (h₂ : IsDivisorPullback z D D₂) : D₁ = D₂ := by
  ext P
  obtain ⟨T, hT⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hK P
  set V := VBelowMap.placeBelowAlongEmbedding hF hK z P
  have hV : VBelow z P V := rfl
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  have e₁ := (h₁ P T hT).1 V t hV ht
  have e₂ := (h₂ P T hT).1 V t hV ht
  exact valuation_unif_zpow_inj₂ hT (e₁.symm.trans e₂)

end PullbackAdditiveUnique

theorem sa_vPullAdd : DivisorPullbackAdditive₂ := by
  intro k F _ _ _ p l n hS K₁ _ _ hK z D E D' E' hD hE
  exact PullbackAdditiveUnique.sa_add z D E D' E' hD hE

theorem sa_vPullUniq : DivisorPullbackUnique₂ := by
  intro k F _ _ _ p l n hS K₁ _ _ hK z D D₁ D₂ h₁ h₂
  obtain ⟨hk, -, -, -, -, hF, -⟩ := hS
  exact PullbackAdditiveUnique.sa_uniq hF hK z D D₁ D₂ h₁ h₂

end G
end PadicSections

end
