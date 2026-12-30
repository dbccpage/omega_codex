import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ReductionOfDivisors
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.Pushforward
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ActionOnDiscPoints

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section RVd1
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem two_nsmul_ne_zero_of_y_ne_zero {M : Type} [Field M] {b : M} (hb : IsLegendreParameter b) (w : Pt b) (hw : w ≠ 0) (hy : ∀ x y, HasAffineCoordinates₂ w x y → y ≠ 0) :
    2 • w ≠ 0 := by
  intro h2
  rcases PadicSections.G.LtL_TR_A.co_cases w with h0 | ⟨x, y, hxy⟩
  · exact hw h0
  have hneg : w = -w := by rw [two_nsmul] at h2; exact (neg_eq_of_add_eq_zero_right h2).symm
  have h1 := co_neg_point hxy
  rw [← hneg] at h1
  obtain ⟨-, e⟩ := PadicSections.G.LtL_TR_A.co_eq hxy h1
  apply hy x y hxy
  have h2' : (2 : M) * y = 0 := by linear_combination e
  rcases mul_eq_zero.1 h2' with h | h
  · exact absurd h hb.1
  · exact h

theorem two_nsmul_ne_zero_of_isNonconstantPoint (a : κ) (ha : IsLegendreParameter a) (w0 : PtL a F) (hw : IsNonconstantPoint a w0) : 2 • w0 ≠ 0 := by
  have hb : IsLegendreParameter (algebraMap κ F a) := PadicSections.G.LtL_T0_A.admissible_parameter_algebraMap ha
  refine two_nsmul_ne_zero_of_y_ne_zero hb w0 (fun h => hw ⟨0, by rw [h, PadicSections.G.LtL_T0_A.constantPoint_zero₂]⟩) (fun x y hxy hy0 => hw ?_)
  have he := PadicSections.G.LtL_T0_A.eqn_of_co hxy
  rw [hy0] at he
  have hx : x * (x - 1) * (x - algebraMap κ F a) = 0 := by rw [← he]; ring
  have hc : ∃ c : κ, x = algebraMap κ F c := by
    rcases mul_eq_zero.1 hx with hx | hx
    · rcases mul_eq_zero.1 hx with hx | hx
      · exact ⟨0, by rw [hx, map_zero]⟩
      · exact ⟨1, by rw [map_one]; linear_combination hx⟩
    · exact ⟨a, by linear_combination hx⟩
  obtain ⟨c, rfl⟩ := hc
  have hns : (LegendreAffineCurve a).Nonsingular c 0 := by
    rw [← ConstantExtensionPoints.legendre_nonsingular_map_iff₂ (algebraMap κ F) a c 0]
    obtain ⟨h, -⟩ := hxy
    simpa [hy0] using h
  refine ⟨.some c 0 hns, ?_⟩
  have h1 := PadicSections.G.LtL_T0_A.coords_constantPoint (L := F) (⟨hns, rfl⟩ : HasAffineCoordinates₂ (.some c 0 hns : Pt a) c 0)
  rw [map_zero, ← hy0] at h1
  exact PadicSections.G.LtL_TR_A.co_uniq h1 hxy

theorem valuation_lt_one_iff_inv_not_mem₈ {E : Type} [Field E] (A : ValuationSubring E) {x : E} (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  have h := A.valuation.one_lt_val_iff (inv_ne_zero hx)
  rw [inv_inv] at h
  rw [← h, ← not_le, A.valuation_le_one_iff]

theorem comap_valuation_lt_one_iff₁₃ (V : ValuationSubring K) (ι : F →+* K) (z : F) :
    (V.comap ι).valuation z < 1 ↔ V.valuation (ι z) < 1 := by
  by_cases hz : z = 0
  · simp [hz]
  have hz' : ι z ≠ 0 := (map_ne_zero ι).2 hz
  rw [valuation_lt_one_iff_inv_not_mem₈ _ hz, valuation_lt_one_iff_inv_not_mem₈ _ hz', ValuationSubring.mem_comap, map_inv₀]

theorem co_vp_im_at_embedding (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    (a : κ) (w0 : PtL a F) {xw yw : F} (hco : HasAffineCoordinates₂ w0 xw yw) (ι : F →ₐ[κ] K) (Q : HPlace K L)
    (hQ : ∀ z, Val Q (algebraMap F L z) (ι z)) :
    HasAffineCoordinates₂ (vp (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') w0 :
      PtL (algebraMap κ K a) L) Q) (ι xw) (ι yw) := by
  obtain ⟨h, e⟩ := hco
  obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hc a) h
  have hco' : HasAffineCoordinates₂ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') w0 :
      PtL (algebraMap κ K a) L) (algebraMap F L xw) (algebraMap F L yw) := ⟨h', by rw [e, e']⟩
  have hns : (LegendreAffineCurve (algebraMap κ K a)).Nonsingular (ι xw) (ι yw) := by
    have := (ConstantExtensionPoints.legendre_nonsingular_map_iff₂ (ι : F →+* K) (algebraMap κ F a) xw yw).2 h
    simpa using this
  rw [PadicSections.G.LtL_T0_A.vp_eq_of_val_coords Q hco' (hQ xw) (hQ yw) (⟨hns, rfl⟩ : HasAffineCoordinates₂ (.some (ι xw) (ι yw) hns : Pt _) _ _)]
  exact ⟨hns, rfl⟩

theorem iterate_push_df (s : ConstantPreservingAut₃ K L) : ∀ k (Q1 Q2 : HPlace K L), (⇑(Pic.push s))^[k] (df Q1 Q2) =
    df ((HPlace.push s)^[k] Q1) ((HPlace.push s)^[k] Q2) := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro Q1 Q2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      pic_push_df]

theorem aeval_push_eq_sum_iterate (s : ConstantPreservingAut₃ K L) (c : Polynomial ℤ) (x : Pic K L) :
    Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic K L)) c x =
      ∑ k ∈ Finset.range (c.natDegree + 1), c.coeff k • (⇑(Pic.push s))^[k] x := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [LinearMap.smul_apply, Module.End.pow_apply]
  rfl

theorem comap_iterate_push_of_comap_eq (s : ConstantPreservingAut₃ K L) (s0 : ConstantPreservingAut₃ κ F) (hs0 : ∀ z, s.σ (algebraMap F L z) = algebraMap F L (s0.σ z))
    (Q : HPlace K L) (W : HPlace κ F) (hQ : Q.1.comap (algebraMap F L) = W.1) :
    ∀ k, ((HPlace.push s)^[k] Q).1.comap (algebraMap F L) = ((HPlace.push s0)^[k] W).1 := by
  intro k
  induction k with
  | zero => exact hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    ext z
    show s.σ.symm (algebraMap F L z) ∈ ((HPlace.push s)^[k] Q).1 ↔ s0.σ.symm z ∈ ((HPlace.push s0)^[k] W).1
    have e : s.σ.symm (algebraMap F L z) = algebraMap F L (s0.σ.symm z) := by
      rw [RingEquiv.symm_apply_eq, hs0, RingEquiv.apply_symm_apply]
    rw [e, ← ih]
    rfl

end RVd1
end PadicSections.G.LocalCurveModels
