import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.UnitTransfer
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

theorem exists_lt_one_mem_nearOriginSubgroup {S₀ : Type} [NormedField S₀] [IsUltrametricDist S₀] {la : S₀} (hla1 : ‖la‖ = 1) {p : Pt la}
    (hp : p ∈ NearOriginSubgroup la 1) : ∃ δ < (1 : ℝ), 0 ≤ δ ∧ p ∈ NearOriginSubgroup la δ := by
  induction hp using AddSubgroup.closure_induction with
  | mem q hq =>
    cases q with
    | zero => exact ⟨0, zero_lt_one, le_rfl, zero_mem _⟩
    | some x y hn =>
      have hC : HasAffineCoordinates₂ (Point.some x y hn) x y := ⟨hn, rfl⟩
      obtain ⟨hx1, -⟩ := hq x y hC
      have e := legendre_equation_of_coords₂ hC
      have hxm1 : ‖x - 1‖ = ‖x‖ := by
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact hx1.ne'),
          norm_neg, norm_one]; exact max_eq_left hx1.le
      have hxml : ‖x - la‖ = ‖x‖ := by
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hla1]; exact hx1.ne'),
          norm_neg, hla1]; exact max_eq_left hx1.le
      have hy2 : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by rw [← norm_pow, e, norm_mul, norm_mul, hxm1, hxml]; ring
      have hx0 : 0 < ‖x‖ := by linarith
      have hy0 : 0 < ‖y‖ := by
        by_contra h
        have h' : ‖y‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
        rw [h'] at hy2
        have : ‖x‖ ^ 3 = 0 := by rw [← hy2]; ring
        linarith [pow_pos hx0 3]
      have hδ : ‖x‖ / ‖y‖ < 1 := by
        rw [div_lt_one hy0]
        have h3 : ‖x‖ ^ 2 < ‖y‖ ^ 2 := by rw [hy2]; nlinarith [mul_pos hx0 hx0]
        nlinarith [norm_nonneg x, norm_nonneg y]
      refine ⟨‖x‖ / ‖y‖, hδ, by positivity, AddSubgroup.subset_closure fun x' y' hC' => ?_⟩
      obtain ⟨rfl, rfl⟩ := coords_unique₃ hC hC'
      exact ⟨hx1, by rw [div_mul_cancel₀ _ hy0.ne']⟩
  | zero => exact ⟨0, zero_lt_one, le_rfl, zero_mem _⟩
  | add p q _ _ hp hq =>
    obtain ⟨δ₁, h1, h1', hp'⟩ := hp
    obtain ⟨δ₂, h2, h2', hq'⟩ := hq
    exact ⟨max δ₁ δ₂, max_lt h1 h2, le_max_of_le_left h1', add_mem (nearOriginSubgroup_mono₂ _ (le_max_left _ _) hp')
      (nearOriginSubgroup_mono₂ _ (le_max_right _ _) hq')⟩
  | neg p _ hp =>
    obtain ⟨δ, h1, h1', hp'⟩ := hp
    exact ⟨δ, h1, h1', neg_mem hp'⟩

theorem tc_eq_neg_div_of_coords {F : Type} [Field F] {lam : F} {p : Pt lam} {x y : F} (h : HasAffineCoordinates₂ p x y) : tc p = -x / y := by
  unfold tc
  have hex : ∃ q : F × F, HasAffineCoordinates₂ p q.1 q.2 := ⟨(x, y), h⟩
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := coords_unique₃ hex.choose_spec h
  rw [h1, h2]

end PadicSections.G.LocalCurveModels
