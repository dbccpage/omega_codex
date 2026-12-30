import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem mem_place_iff_divisor_nonneg₂ {f : F} {E : HDiv K F} (hE : IsDivOf K F f E) (V : HPlace K F) {t : F}
    (ht : IsUnif V t) : f ∈ V.1 ↔ 0 ≤ E V := by
  rw [← V.1.valuation_le_one_iff, hE V t ht]
  have := PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V ht (E V) 0
  rwa [zpow_zero] at this

theorem mem_place_of_isAlgebraic₃ (hF : IsFunField K F) {f : F} (hf : IsAlgebraic K f) (V : HPlace K F) :
    f ∈ V.1 := by
  obtain ⟨c, rfl⟩ := hF.2.2 f hf
  exact V.2.1 c

theorem effective_divisor_apply_le_deg (hdeg : ∀ V : HPlace K F, V.deg = 1) {D : HDiv K F} (hD : ∀ V, 0 ≤ D V)
    (V : HPlace K F) : D V ≤ D.deg := by
  classical
  have hle : ∀ W, (Finsupp.single V (D V) : HDiv K F) W ≤ D W := by
    intro W
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · exact hD W
  have h2 := divisor_deg_mono hle
  rw [divisor_deg_single₇, hdeg V] at h2
  simpa using h2

theorem poleDiv_apply₂ (E : HDiv K F) (V : HPlace K F) : poleDiv E V = max 0 (-(E V)) := by
  simp [poleDiv]

theorem card_support_poleDiv_le_deg (hunif : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
    (hdeg : ∀ V : HPlace K F, V.deg = 1) {f : F} {E : HDiv K F} (hE : IsDivOf K F f E) :
    {Q : HPlace K F | f ∉ Q.1} ⊆ ↑(poleDiv E).support ∧
    ((poleDiv E).support.card : ℤ) ≤ (poleDiv E).deg := by
  classical
  constructor
  · intro Q hQ
    obtain ⟨t, ht⟩ := hunif Q
    have h := (mem_place_iff_divisor_nonneg₂ hE Q ht).not.1 hQ
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, poleDiv_apply₂]
    omega
  · unfold HDiv.deg
    rw [Finsupp.sum]
    have : ((poleDiv E).support.card : ℤ) = ∑ _V ∈ (poleDiv E).support, (1 : ℤ) := by simp
    rw [this]
    apply Finset.sum_le_sum
    intro V hV
    rw [hdeg V]
    have h1 := Finsupp.mem_support_iff.1 hV
    have h2 : 0 ≤ poleDiv E V := by rw [poleDiv_apply₂]; exact le_max_left _ _
    push_cast
    omega

end UltralimitFunctionField
end G
end PadicSections
