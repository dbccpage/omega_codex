import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.SmallCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem existsCoeffLift_holds : ExistsCoeffLift := by
  intro r O S K S' K' _ _ _ _ _ D C C' s ρ hy x hx
  obtain ⟨hρ0, hρ1, hN, hι⟩ := hy
  haveI : IsUltrametricDist S' := C'.ul.1
  let f : LaurentCoefficientFamily r S' := fun j i => if ‖s (C.co x j i)‖ ≤ ρ then 0 else s (C.co x j i)
  have hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M := ⟨1, fun j i => by
    simp only [f]; split_ifs
    · simp
    · exact approximateHom_norm_le_one₂ hN hρ1.le ((boundedLaurent_norm_coeff_le C.toLr x j i).trans hx)⟩
  have ht : ∀ j, Tendsto (f j) atBot (nhds 0) := by
    intro j
    obtain ⟨a, ha⟩ := exists_norm_coeff_le_of_index_le C.toLr x j hρ0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot a] with i hi
    have : ‖s (C.co x j i)‖ ≤ ρ := approximateHom_norm_le hN (ha i hi) hρ1.le le_rfl
    simp [f, this]
  refine ⟨C'.toLr.of f, fun j i => ?_, fun hp => ?_⟩
  · rw [boundedLaurent_coeff_of₂ C'.toLr f hb ht]
    simp only [f]; split_ifs with h1
    · simpa using h1
    · simp [hρ0.le]
  · rw [boundedLaurent_coeff_of₂ C'.toLr f hb ht]
    funext p
    have h0 : po (C.co x) p = 0 := congrFun hp p
    simp only [po, Pi.zero_apply] at h0 ⊢
    show (if ‖s (C.co x p.1 (-(↑p.2 + 1)))‖ ≤ ρ then 0 else _) = 0
    rw [h0, if_pos (approximateHom_norm_zero_le hN hρ0.le)]

section
variable {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K'] {D : PolarGapData r O}
  {C : PolarGapLaurentChart D S K} {C' : PolarGapLaurentChart D S' K'} {s : S → S'} {ρ : ℝ}

theorem norm_le_one_of_isCoeffLift (hy : IsCompatibleApproximateHom C C' s ρ) {x : K} {x' : K'} (hx : ‖x‖ ≤ 1) (h : IsCoeffLift C C' s ρ x x') :
    ‖x'‖ ≤ 1 := by
  haveI : IsUltrametricDist S' := C'.ul.1
  refine boundedLaurent_norm_le_of_coeff C'.toLr zero_le_one fun j i => ?_
  refine (norm_le_max_norm_sub _ (s (C.co x j i))).trans (max_le ((h j i).trans hy.2.1.le) ?_)
  exact approximateHom_norm_le_one₂ hy.2.2.1 hy.2.1.le ((boundedLaurent_norm_coeff_le C.toLr x j i).trans hx)

theorem norm_sub_one_le_max_of_isCoeffLift (hy : IsCompatibleApproximateHom C C' s ρ) {u : K} {u' : K'} (hu : U1 u) (h : IsCoeffLift C C' s ρ u u') :
    ‖u' - 1‖ ≤ max ‖u - 1‖ ρ := by
  haveI : IsUltrametricDist S' := C'.ul.1
  haveI : IsUltrametricDist S := C.ul.1
  obtain ⟨hρ0, hρ1, hN, -⟩ := hy
  have h1S : ‖(1 : S)‖ ≤ 1 := C.ul.2.2
  set t := max ‖u - 1‖ ρ
  have ht1 : t ≤ 1 := max_le (le_of_lt hu) hρ1.le
  have hρt : ρ ≤ t := le_max_right _ _
  refine boundedLaurent_norm_le_of_coeff C'.toLr (le_trans hρ0.le hρt) fun j i => ?_
  have he : ‖C.co u j i - (if i = 0 then 1 else 0)‖ ≤ ‖u - 1‖ := by
    have := boundedLaurent_norm_coeff_le C.toLr (u - 1) j i
    rwa [map_sub, Pi.sub_apply, Pi.sub_apply, boundedLaurent_coeff_one₂] at this
  set e := C.co u j i - (if i = 0 then 1 else 0)
  have hel : ‖e‖ ≤ t := he.trans (le_max_left _ _)
  have hse : ‖s e‖ ≤ t := approximateHom_norm_le hN hel ht1 hρt
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, boundedLaurent_coeff_one₂]
  have hu' := h j i
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    have hc : C.co u j 0 = 1 + e := by simp [e]
    rw [hc] at hu'
    have e1 := (hN.2 1 e h1S (hel.trans ht1)).2.1
    have e2 := hN.1
    have : C'.co u' j 0 - 1 = (C'.co u' j 0 - s (1 + e)) + (s (1 + e) - s 1 - s e) + (s 1 - 1) + s e := by ring
    rw [this]
    exact ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ (hu'.trans hρt) (e1.trans hρt)) (e2.trans hρt)) hse
  · rw [if_neg hi, sub_zero]
    have hc : C.co u j i = e := by simp [e, hi]
    rw [hc] at hu'
    have : C'.co u' j i = (C'.co u' j i - s e) + s e := by ring
    rw [this]
    exact ultrametric_norm_add_le₅ (hu'.trans hρt) hse
end
end PadicSections.G.LocalCurveModels
