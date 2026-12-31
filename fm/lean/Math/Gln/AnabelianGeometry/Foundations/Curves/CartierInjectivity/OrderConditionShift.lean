import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem rhZ_add_mul_mul (l : ℕ) (hl : 0 < l) (j0 m a : ℤ) :
    rhZ l ((j0 + l * m) * a) = rhZ l (j0 * a) + m * a := by
  unfold rhZ
  have h2l : (2 * (l : ℤ)) ≠ 0 := by positivity
  rw [show 2 * ((j0 + l * m) * a) + (l : ℤ) = 2 * (j0 * a) + l + (m * a) * (2 * l) by ring,
    Int.add_mul_ediv_right _ _ h2l]

theorem bOrdShift_main : OrdinarityReduction := by
  intro l k F E _ _ _ _ _ _ _ _ _ hl hl2 hF hE c BB Df hD
  obtain ⟨-, hU, hDv, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hLw : ∀ (D : HDiv k F) (w : F), w ≠ 0 →
      (w ∈ LSp D ↔ ∀ V : HPlace k F, -D V ≤ PadicSections.V.PlaceOrder₂ V w) := fun D w hw => by
    rw [PadicSections.V.mem_riemannRochSpace_iff_inL₂, PadicSections.V.inL_iff_neg_le_placeOrder hU hDv D hw]
  refine ⟨?_, hLw⟩
  have f0 : c.f ≠ 0 := by
    obtain ⟨-, -, -, -, hI, -⟩ := PadicSections.V.CBaseT_base k F hF
    obtain ⟨V⟩ : Nonempty (HPlace k F) := inferInstance
    obtain ⟨t, ht⟩ := hU V
    intro hf
    have e := hD V t ht
    rw [hf, map_zero] at e
    exact (zpow_ne_zero _ (PadicSections.V.isUnif_valuation_pos₃ ht).ne') e.symm
  have hmove : ∀ (D : HDiv k F) (m : ℤ), LSp D = ⊥ → LSp (D + m • Df) = ⊥ := by
    intro D m h
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra x0
    have hfm : c.f ^ m ≠ 0 := zpow_ne_zero _ f0
    have hmem : x * c.f ^ m ∈ LSp D := by
      rw [hLw D _ (mul_ne_zero x0 hfm)]
      intro V
      have h1 := (hLw _ x x0).1 hx V
      rw [PadicSections.V.placeOrder_mul₂ hU hDv x0 hfm, PadicSections.V.placeOrder_zpow hU hDv f0, PadicSections.V.placeOrder_eq_of_isDivOf hU hD]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      linarith
    rw [h] at hmem
    exact mul_ne_zero x0 hfm ((Submodule.mem_bot k).1 hmem)
  have hl0 : 0 < l := hl.pos
  constructor
  · intro h j hj0 hjl
    apply h
    intro hdvd
    have := Nat.le_of_dvd hj0 (Int.natCast_dvd_natCast.1 hdvd)
    omega
  · intro h j hj
    set j0 := j % (l : ℤ) with hj0
    set m := j / (l : ℤ)
    have hlz : (0 : ℤ) < l := by exact_mod_cast hl0
    have e0 : 0 ≤ j0 := Int.emod_nonneg _ hlz.ne'
    have e1 : j0 < l := Int.emod_lt_of_pos _ hlz
    have ej : j = j0 + l * m := (Int.emod_add_mul_ediv j l).symm
    have j0ne : j0 ≠ 0 := by
      intro h0
      apply hj
      exact ⟨m, by rw [ej, h0, zero_add]⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j0 = n := ⟨j0.toNat, (Int.toNat_of_nonneg e0).symm⟩
    have hD' : BB + divisorMapRh l (j • Df) = (BB + divisorMapRh l ((n : ℤ) • Df)) + m • Df := by
      ext V
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, divisorMapRh, Finsupp.mapRange_apply]
      rw [ej, ← hn, rhZ_add_mul_mul l hl0]
      ring
    rw [hD']
    refine hmove _ _ (h n ?_ ?_)
    · omega
    · omega

end G
end PadicSections
