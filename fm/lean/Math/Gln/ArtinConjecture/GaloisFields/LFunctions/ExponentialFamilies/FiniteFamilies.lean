import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.FrequencySelection
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialIntegralShiftProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {h : ℕ}

def S (ζ : ℝ → ℂ) (η : Fin h → ℝ → ℂ) (w : LineParameters h) : ℂ := ζ w.1 * (∏ k, η k (w.2.1 k)) * (η₀ w.2.2 : ℂ)

section abs
variable (ζ : ℝ → ℂ) (η : Fin h → ℝ → ℂ) (H lX : ℝ)
  (hη : ∀ k x, H < x → η k x = 0) (hζ : ∀ x, lX / 20 + 1 ≤ x → ζ x = 0)
include hη

theorem S_m {w : LineParameters h} (k : Fin h) (hk : H < w.2.1 k) : S ζ η w = 0 := by
  rw [S, Finset.prod_eq_zero (Finset.mem_univ k) (hη k _ hk)]; simp

omit hη in
theorem S_a {w : LineParameters h} (ha : 1 ≤ w.2.2) : S ζ η w = 0 := by
  rw [S, ArtinGaloisProofs.A6Cut.eta_zero ha]; simp

omit hη in
include hζ in
theorem S_ν {w : LineParameters h} (hv : lX / 20 + 1 ≤ w.1) : S ζ η w = 0 := by
  rw [S, hζ _ hv]; simp

theorem S_bad (E4 : ℝ) (j : ℤ) (ℓ θ : ℝ) (wg wx : LineParameters h) (hx : InShiftedFrequencyCone E4 j ℓ wx)
    (hb : (∃ k, θ < wg.2.1 k) ∨ θ < wg.2.2) (h1 : 1 ≤ θ - E4) (h2 : H ≤ θ - j - h) : S ζ η (wg + wx) = 0 := by
  obtain ⟨a, b, ha, ⟨-, hb2, hb3⟩, rfl⟩ := hx
  rcases hb with ⟨k, hk⟩ | hk
  · refine S_m ζ η H hη k ?_
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
    linarith [ha.2.1 k, hb3 k]
  · refine S_a ζ η ?_
    simp only [Prod.snd_add]
    linarith [ha.1]

include hζ in
theorem S_long (E4 : ℝ) (j : ℤ) (ℓ Lν : ℝ) (wx : LineParameters h) (hx : InShiftedFrequencyCone E4 j ℓ wx)
    (hL : lX / 20 + 1 ≤ Lν - h * (H + j + h)) : S ζ η ((Lν, 0, 0) + wx) = 0 := by
  by_cases hk : ∃ k, H < wx.2.1 k
  · obtain ⟨k, hk⟩ := hk
    exact S_m ζ η H hη k (by simpa using hk)
  push Not at hk
  obtain ⟨a, b, ha, ⟨hb1, -, hb3⟩, rfl⟩ := hx
  refine S_ν ζ η lX hζ ?_
  have hs : ∑ k, a.2.1 k ≤ ∑ _k : Fin h, (H + j + h) := Finset.sum_le_sum fun k _ => by
    have := hk k; simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply] at this; linarith [hb3 k]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp only [Prod.fst_add]
  linarith [ha.2.2.1]

include hζ in
theorem S_len (E4 : ℝ) (j : ℤ) (ℓ : ℝ) (w : LineParameters h) (hx : InShiftedFrequencyCone E4 j ℓ w)
    (hL : lX / 20 + 1 + h * (2 * (H + j + h)) < ℓ) : S ζ η w = 0 := by
  by_cases hk : ∃ k, H < w.2.1 k
  · obtain ⟨k, hk⟩ := hk
    exact S_m ζ η H hη k hk
  push Not at hk
  refine S_ν ζ η lX hζ ?_
  obtain ⟨a, b, ha, ⟨hb1, -, hb3⟩, rfl⟩ := hx
  have hs : ∑ k, a.2.1 k ≤ ∑ _k : Fin h, (H + j + h) := Finset.sum_le_sum fun k _ => by
    have := hk k; simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply] at this; linarith [hb3 k]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp only [Prod.fst_add]
  linarith [ha.2.2.2]
end abs

theorem fin_rep {G : Type} [Fintype G] (pc : G → ℂ) (pf : G → LineParameters h) (c : LineParameters h) :
    Summable (fun g => ‖pc g‖ * Real.exp (ex (pf g) c)) ∧
      ∀ t, ∑ g, pc g * E (pf g) (ln c t) = ∑' g, pc g * E (pf g) (ln c t) :=
  ⟨Summable.of_finite, fun _ => (tsum_fintype _).symm⟩

end ArtinGaloisProofs.MonomialIntegralShiftProof
