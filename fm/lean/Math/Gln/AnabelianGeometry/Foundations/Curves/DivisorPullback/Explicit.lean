import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

namespace VDegPull

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem pullback_eP_pos [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (P : HPlace k K₁) : 0 < PullbackExistsPrincipal.eP hF hK z P := by
  have ht : IsUnif (VBelowMap.placeBelowAlongEmbedding hF hK z P) (PullbackExistsPrincipal.tB hF hK z P) :=
    (PadicSections.K.exists_isUnif_of_isFunField₄ hF (VBelowMap.placeBelowAlongEmbedding hF hK z P)).choose_spec
  have hT : IsUnif P (PullbackExistsPrincipal.tT hK P) := (PadicSections.K.exists_isUnif_of_isFunField₄ hK P).choose_spec
  have he := (PullbackExistsPrincipal.e_ex hF hK z P).choose_spec
  have h0 := Voc_unif_ne_zero _ ht
  have hinv : (PullbackExistsPrincipal.tB hF hK z P)⁻¹ ∉ (VBelowMap.placeBelowAlongEmbedding hF hK z P).1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    exact (one_lt_inv₀ (zero_lt_iff.2 h0)).2 ht.1
  change (PullbackExistsPrincipal.tB hF hK z P)⁻¹ ∉ P.1.comap z.toRingHom at hinv
  rw [ValuationSubring.mem_comap, map_inv₀, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀] at hinv
  have hlt : P.1.valuation (z (PullbackExistsPrincipal.tB hF hK z P)) < 1 := by
    by_contra hc
    exact hinv (inv_le_one_of_one_le₀ (not_lt.1 hc))
  rw [he, ← zpow_zero (P.1.valuation (PullbackExistsPrincipal.tT hK P))] at hlt
  exact (zpow_lt_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero P hT)) hT.1).1 hlt

private theorem mx (e x : ℤ) (he : 0 < e) : max (-(e * x)) 0 = e * max (-x) 0 := by
  rcases le_or_gt 0 x with h | h
  · rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
  · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]
    ring

theorem pole_pull [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (D : HDiv k F) :
    DivisorPolePart₂ (PullbackExistsPrincipal.pull hF hK z D) = PullbackExistsPrincipal.pull hF hK z (DivisorPolePart₂ D) := by
  ext P
  simp only [DivisorPolePart₂, PullbackExistsPrincipal.pull, Finsupp.onFinset_apply, Finsupp.mapRange_apply]
  exact mx _ _ (pullback_eP_pos hF hK z P)

theorem pull_add [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (D E : HDiv k F) :
    PullbackExistsPrincipal.pull hF hK z (D + E) = PullbackExistsPrincipal.pull hF hK z D + PullbackExistsPrincipal.pull hF hK z E := by
  ext P
  simp [PullbackExistsPrincipal.pull, Finsupp.onFinset_apply, mul_add]

theorem pull_zero [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁) :
    PullbackExistsPrincipal.pull hF hK z 0 = 0 := by
  ext P
  simp [PullbackExistsPrincipal.pull, Finsupp.onFinset_apply]

theorem pull_single [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁)
    (z : F →ₐ[k] K₁) (V : HPlace k F) (b : ℤ) :
    PullbackExistsPrincipal.pull hF hK z (Finsupp.single V b) = b • PullbackExistsPrincipal.pull hF hK z (Finsupp.single V 1) := by
  classical
  ext P
  simp only [PullbackExistsPrincipal.pull, Finsupp.onFinset_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  split_ifs <;> ring

theorem deg_single {L : Type} [Field L] [Algebra k L] (V : HPlace k L) (b : ℤ) :
    HDiv.deg (Finsupp.single V b : HDiv k L) = b * (V.deg : ℤ) := by
  unfold HDiv.deg
  exact Finsupp.sum_single_index (zero_mul _)

theorem deg_add {L : Type} [Field L] [Algebra k L] (D E : HDiv k L) :
    HDiv.deg (D + E) = HDiv.deg D + HDiv.deg E :=
  (degHom k L).map_add D E

theorem deg_zsmul {L : Type} [Field L] [Algebra k L] (b : ℤ) (D : HDiv k L) :
    HDiv.deg (b • D) = b * HDiv.deg D := by
  have := (degHom k L).map_zsmul b D
  rw [smul_eq_mul] at this
  exact this

theorem deg_pull [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (n : ℤ) (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (hc : ∀ V : HPlace k F, HDiv.deg (PullbackExistsPrincipal.pull hF hK z (Finsupp.single V 1)) = n)
    (D : HDiv k F) : HDiv.deg (PullbackExistsPrincipal.pull hF hK z D) = n * HDiv.deg D := by
  induction D using Finsupp.induction with
  | zero =>
    rw [pull_zero]
    simp [HDiv.deg]
  | single_add V b D _ _ ih =>
    rw [pull_add, deg_add, deg_add, ih, pull_single, deg_zsmul, hc, deg_single, hdeg V]
    push_cast
    ring

end VDegPull

end G
end PadicSections

end
