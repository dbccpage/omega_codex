import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Defs
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.ThetaClass
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

theorem ne_zero_of_isDivOf₂ [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) {f : F}
    {D : HDiv k F} (h : IsDivOf k F f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  have := h V t ht
  rw [map_zero] at this
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) this.symm

theorem movingPoint_divisor_mem_prin [IsAlgClosed k] (hF : IsFunField k F) {N m n : ℕ} {y₀ : HPlace k F}
    {Y : F →ₐ[k] K₁} {z : Fin N → F →ₐ[k] K₁} {W₁ : HDiv k F} {ph : Fin m → F} {cr : Fin m → K₁}
    {bad : Finset (HPlace k K₁)} (hV : IsOneMovingPointFamily n y₀ Y z W₁ ph cr bad) (P : HPlace k K₁)
    (hP : P ∉ bad) :
    VPt Y P - Finsupp.single y₀ 1 + (n : ℤ) • MovingDivisor z W₁ P ∈ Prin k F := by
  obtain ⟨-, -, -, -, a, -, hd⟩ := hV.2.2.2 P hP
  refine ⟨_, ne_zero_of_isDivOf₂ hF y₀ hd, ?_⟩
  convert hd using 1
  unfold MovingDivisor
  rw [smul_sub]
  abel

theorem movingDivisor_mem_div0 [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁)
    (h1 : ∀ V : HPlace k F, V.deg = 1) {N : ℕ} (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F)
    (hW : W₁.deg = N) (P : HPlace k K₁) : MovingDivisor z W₁ P ∈ DegreeZeroDivisors k F := by
  have hs : degHom k F (∑ j, VPt (z j) P) = N := by
    have := deg_sum_single_one₂ h1 (fun j => VBelowMap.placeBelowAlongEmbedding hF hK (z j) P)
    rw [← this]
    show HDiv.deg _ = HDiv.deg _
    congr 1
    exact Finset.sum_congr rfl fun j _ => VBelowMap.VPt_eq_single_zP hF hK (z j) P
  show degHom k F (MovingDivisor z W₁ P) = 0
  unfold MovingDivisor
  rw [map_sub, hs]
  show (N : ℤ) - W₁.deg = 0
  rw [hW]; ring

end G
end PadicSections

end
