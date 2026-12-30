import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.OrderReduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem genus_nonneg_of_isGenus [IsAlgClosed k] (hF : IsFunField k L) {g : ℤ} (hg : IsGenus k L g) :
    0 ≤ g := by
  have h := (hg.1 0).2
  rw [(PadicSections.V.CBaseT_base k L hF).2.2.2.1, PadicSections.V.CPMove_deg_zero] at h
  omega

theorem exists_hasPoleOrderAt_of_two_mul_genus_le [IsAlgClosed k] (hF : IsFunField k L) (c : HPlace k L) {g : ℤ}
    (hg : IsGenus k L g) {n : ℤ} (hn : 2 * g ≤ n) : ∃ z ∈ regularOffPlace c, z ≠ 0 ∧ HasPoleOrderAt c z n := by
  have hg0 := genus_nonneg_of_isGenus hF hg
  have hg' : IsGenus k L ((g.toNat : ℕ) : ℤ) := by rwa [Int.toNat_of_nonneg hg0]
  obtain ⟨K, hK⟩ := PadicSections.K.riemannRoch_by_repartitions k L hF g.toNat hg'
  simp only [Int.toNat_of_nonneg hg0] at hK
  have h0 := hK 0
  have hKK := hK K
  rw [sub_zero, PadicSections.V.CPMove_deg_zero] at h0
  have hKK0 : K - K = 0 := sub_self K
  rw [hKK0] at hKK
  have hdK : K.deg = 2 * g - 2 := by omega
  have hdj : ∀ j : ℤ, (placeMultipleDivisor c j).deg = j := fun j => by unfold placeMultipleDivisor; exact divisor_deg_single₂ hF c j
  have hv : ∀ j : ℤ, 2 * g - 2 < j → Module.finrank k (LSp (K - placeMultipleDivisor c j)) = 0 := fun j hj => by
    rw [riemannRochSpace_eq_bot_of_deg_neg hF (by rw [PadicSections.V.CPMove_deg_sub, hdK, hdj]; omega)]
    exact finrank_bot k L
  have e1 := hK (placeMultipleDivisor c n)
  have e2 := hK (placeMultipleDivisor c (n - 1))
  rw [hv n (by omega), hdj] at e1
  rw [hv (n - 1) (by omega), hdj] at e2
  have hnle : ¬ LSp (placeMultipleDivisor c n) ≤ LSp (placeMultipleDivisor c (n - 1)) := by
    intro hle
    have := (hg.1 (placeMultipleDivisor c (n - 1))).1
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨z, hzL, hzn⟩ := SetLike.not_le_iff_exists.1 hnle
  obtain ⟨hzA, hzN⟩ := regular_and_poleOrder_le_of_mem_riemannRochSpace hF hzL
  have hz0 : z ≠ 0 := fun h => hzn (h ▸ Submodule.zero_mem _)
  obtain ⟨N, hN⟩ := exists_hasPoleOrderAt hF c hz0
  have hNle := hzN N hN
  refine ⟨z, hzA, hz0, ?_⟩
  rcases eq_or_lt_of_le hNle with h | h
  · rwa [h] at hN
  · exact absurd (mem_riemannRochSpace_of_poleOrder_le hzA hN (by omega : N ≤ n - 1)) hzn

end G
end PadicSections
