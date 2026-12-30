import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique02
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

namespace PullbackExistsPrincipal

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem sa_above (z : F →ₐ[k] K₁) {P : HPlace k K₁} {V : HPlace k F} (hV : VBelow z P V) :
    @PlaceLiesOver₂ k F _ _ _ K₁ _ z.toRingHom.toAlgebra _ P V := by
  intro f
  change f ∈ V.1 ↔ z f ∈ P.1
  rw [hV]
  exact ValuationSubring.mem_comap

theorem sa_unif_eq {W : Type} [Field W] [Algebra k W] {V : HPlace k W} {t t' : W} (ht : IsUnif V t)
    (ht' : IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem sa_unit (z : F →ₐ[k] K₁) {P : HPlace k K₁} {V : HPlace k F} (hV : VBelow z P V) {u : F}
    (hu : V.1.valuation u = 1) : P.1.valuation (z u) = 1 :=
  @valuation_algebraMap_eq_one_of_liesOver k F K₁ _ _ _ _ z.toRingHom.toAlgebra _ P V (sa_above z hV) u hu

theorem valuation_map_uniformizer_eq₂ (z : F →ₐ[k] K₁) {P : HPlace k K₁} {V : HPlace k F} (hV : VBelow z P V) {t t' : F}
    (ht : IsUnif V t) (ht' : IsUnif V t') : P.1.valuation (z t) = P.1.valuation (z t') := by
  have h0 := Voc_unif_ne_zero V ht
  have hu : V.1.valuation (t' / t) = 1 := by
    rw [map_div₀, ← sa_unif_eq ht ht', div_self h0]
  have h := sa_unit z hV hu
  rw [map_div₀, map_div₀, div_eq_one_iff_eq (PullbackAdditiveUnique.sa_val_ne_zero z P ht)] at h
  exact h.symm

theorem sa_fz (z : F →ₐ[k] K₁) {P : HPlace k K₁} {V : HPlace k F} (hV : VBelow z P V) {t f : F}
    {D : HDiv k F} (ht : IsUnif V t) (hD : IsDivOf k F f D) :
    P.1.valuation (z f) = P.1.valuation (z t) ^ D V := by
  have h0 := Voc_unif_ne_zero V ht
  have hu : V.1.valuation (f / t ^ D V) = 1 := by
    rw [map_div₀, map_zpow₀, hD V t ht, div_self (zpow_ne_zero _ h0)]
  have h := sa_unit z hV hu
  rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀,
    div_eq_one_iff_eq (zpow_ne_zero _ (PullbackAdditiveUnique.sa_val_ne_zero z P ht))] at h
  exact h

theorem isDivOf_pullback_algHom [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (f : F) (D : HDiv k F) (D' : HDiv k K₁) (hD : IsDivOf k F f D) (hP : IsDivisorPullback z D D') :
    IsDivOf k K₁ (z f) D' := by
  intro P T hT
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF (VBelowMap.placeBelowAlongEmbedding hF hK z P)
  have hV : VBelow z P (VBelowMap.placeBelowAlongEmbedding hF hK z P) := rfl
  rw [sa_fz z hV ht hD, (hP P T hT).1 _ t hV ht]

theorem sa_e_ex [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (P : HPlace k K₁) :
    ∃ m : ℤ, P.1.valuation (z (tB hF hK z P)) = P.1.valuation (tT hK P) ^ m := by
  have ht := (PadicSections.K.exists_isUnif_of_isFunField₄ hF (VBelowMap.placeBelowAlongEmbedding hF hK z P)).choose_spec
  have h0 : z (tB hF hK z P) ≠ 0 := (Valuation.ne_zero_iff _).1 (PullbackAdditiveUnique.sa_val_ne_zero z P ht)
  obtain ⟨Dt, hDt⟩ := PadicSections.K.exists_isDivOf_of_ne_zero₃ hK h0
  exact ⟨Dt P, hDt P _ (PadicSections.K.exists_isUnif_of_isFunField₄ hK P).choose_spec⟩

theorem sa_pull_spec [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁)
    (z : F →ₐ[k] K₁) (D : HDiv k F) : IsDivisorPullback z D (pull hF hK z D) := by
  intro P T hT
  have hV0 : VBelow z P (VBelowMap.placeBelowAlongEmbedding hF hK z P) := rfl
  refine ⟨fun V t hV ht => ?_, fun h => absurd hV0 (h _)⟩
  have hVe : V = VBelowMap.placeBelowAlongEmbedding hF hK z P := Subtype.ext hV
  subst hVe
  have ht0 : IsUnif (VBelowMap.placeBelowAlongEmbedding hF hK z P) (tB hF hK z P) :=
    (PadicSections.K.exists_isUnif_of_isFunField₄ hF (VBelowMap.placeBelowAlongEmbedding hF hK z P)).choose_spec
  have hT0 : IsUnif P (tT hK P) := (PadicSections.K.exists_isUnif_of_isFunField₄ hK P).choose_spec
  have he : P.1.valuation (z (tB hF hK z P)) = P.1.valuation (tT hK P) ^ eP hF hK z P :=
    (sa_e_ex hF hK z P).choose_spec
  simp only [pull, Finsupp.onFinset_apply]
  rw [valuation_map_uniformizer_eq₂ z hV ht ht0, he, ← zpow_mul, sa_unif_eq hT hT0]

end PullbackExistsPrincipal

theorem sa_vPullEx : DivisorPullbackExists := by
  intro k F _ _ _ p l n hS K₁ _ _ hK z D
  obtain ⟨hk, -, -, -, -, hF, -⟩ := hS
  exact ⟨PullbackExistsPrincipal.pull hF hK z D, PullbackExistsPrincipal.sa_pull_spec hF hK z D⟩

theorem divisorPullbackPrincipal_holds₂ : DivisorPullbackPrincipal := by
  intro k F _ _ _ p l n hS K₁ _ _ hK z f D D' hf hD hP
  obtain ⟨hk, -, -, -, -, hF, -⟩ := hS
  exact PullbackExistsPrincipal.isDivOf_pullback_algHom hF hK z f D D' hD hP

end G
end PadicSections

end
