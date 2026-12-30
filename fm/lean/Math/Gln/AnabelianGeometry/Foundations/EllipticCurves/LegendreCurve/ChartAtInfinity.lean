import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.GenericPointTranslate
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreFunctionField
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
open PadicSections.B

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def LegendreChartAtInfinity (a : K) : ArtinSchreierPicard.P2 K := C (X ^ 3) - C (C (1 + a) * X ^ 2) * X + C (C a * X) * X ^ 2 - X

theorem ev_Gi (a : K) (z w : L) : ArtinSchreierPicard.ev (algebraMap K L) z w (LegendreChartAtInfinity a) =
    z ^ 3 - (1 + algebraMap K L a) * z ^ 2 * w + algebraMap K L a * z * w ^ 2 - w := by
  simp only [ArtinSchreierPicard.ev, LegendreChartAtInfinity, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom,
    eval₂_pow, map_add, map_one, eval₂_one]

theorem der_Gi (a : K) : ArtinSchreierPicard.ev (RingHom.id K) 0 0 (LegendreChartAtInfinity a).derivative ≠ 0 := by
  simp only [LegendreChartAtInfinity, derivative_sub, derivative_add, derivative_C, derivative_mul, derivative_X, derivative_X_pow]
  simp only [ArtinSchreierPicard.ev, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_one, eval₂_pow, coe_eval₂RingHom,
    mul_zero, zero_mul, zero_add, add_zero, zero_sub]
  norm_num
  have h0 : ((C X ^ 2 : ArtinSchreierPicard.P2 K).coeff 0).coeff 0 = 0 := by rw [← C_pow, coeff_C_zero, coeff_X_pow]; simp
  rw [h0]; norm_num

theorem val_lt {a : K} (Q : HPlace K L) {w : L} {n : ℕ} (_hn : n ≠ 0) {c d : L} (hc : Q.1.valuation c < 1)
    (hd : Q.1.valuation d < 1) (e : w ^ n * (1 - c) * (1 - algebraMap K L a * c) = d) : ArtinSchreierPicard.Val Q w 0 := by
  show Q.1.valuation (w - algebraMap K L 0) < 1
  rw [map_zero, sub_zero]
  have h1 : Q.1.valuation (1 - c) = 1 := Valuation.map_one_sub_of_lt _ hc
  have ha : Q.1.valuation (algebraMap K L a) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 a)
  have hac : Q.1.valuation (algebraMap K L a * c) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hc
  have h2 : Q.1.valuation (1 - algebraMap K L a * c) = 1 := Valuation.map_one_sub_of_lt _ hac
  have e2 := congrArg Q.1.valuation e
  rw [map_mul, map_mul, h1, h2, mul_one, mul_one, map_pow] at e2
  by_contra hw
  push Not at hw
  have : 1 ≤ Q.1.valuation w ^ n := one_le_pow₀ hw
  rw [e2] at this
  exact absurd hd (not_lt.mpr this)

theorem inf_val {a : K} (Q : HPlace K L) {x y : L} (q : y ^ 2 = x * (x - 1) * (x - algebraMap K L a))
    (hy : y ≠ 0) (hx : x ∉ Q.1) : ArtinSchreierPicard.Val Q (x / y) 0 ∧ ArtinSchreierPicard.Val Q (1 / y) 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  have ht : Q.1.valuation x⁻¹ < 1 := by
    rw [PadicSections.G.LegendreSpecialization.lt_one_iff, inv_inv]; exact Or.inr hx
  have hx1 : x - 1 ≠ 0 := by
    intro h; apply hx; rw [sub_eq_zero.mp h]; exact one_mem _
  have hxa : x - algebraMap K L a ≠ 0 := by
    intro h; apply hx; rw [sub_eq_zero.mp h]; exact Q.2.1 a
  constructor
  · refine val_lt (a := a) Q (n := 2) two_ne_zero ht ht ?_
    field_simp
    linear_combination -q
  · have ht3 : Q.1.valuation (x⁻¹ ^ 3) < 1 := by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
    refine val_lt (a := a) Q (n := 2) two_ne_zero ht ht3 ?_
    field_simp
    linear_combination -q

theorem y_ne {a : K} (Q : HPlace K L) {x y : L} (q : y ^ 2 = x * (x - 1) * (x - algebraMap K L a))
    (hx : x ∉ Q.1) : y ≠ 0 := by
  rintro rfl
  have : x * (x - 1) * (x - algebraMap K L a) = 0 := by rw [← q]; ring
  rcases mul_eq_zero.mp this with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact hx (by rw [h']; exact zero_mem _)
    · exact hx (by rw [sub_eq_zero.mp h']; exact one_mem _)
  · exact hx (by rw [sub_eq_zero.mp h]; exact Q.2.1 a)

theorem inf_chart (hSP : ArtinSchreierPicard.SmoothPlanePointProposition) {a : K} {u : PtL a L} (hG : PadicSections.G.LocalCurveModels.H.IsGenericLegendrePoint a u) {x y : L} (hc : HasAffineCoordinates₂ u x y)
    (Q : HPlace K L) (hx : x ∉ Q.1) : IsUnif Q (x / y) ∧ ∀ Q' : HPlace K L, x ∉ Q'.1 → Q' = Q := by
  obtain ⟨hF, x1, y1, hc1, hadj⟩ := hG
  obtain ⟨rfl, rfl⟩ := co_uniq hc hc1
  have q := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp hc.1).1
  have hy := y_ne Q q hx
  have hadj' : IntermediateField.adjoin K {x / y, 1 / y} = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hadj, IntermediateField.adjoin_le_iff]
    have hz : x / y ∈ IntermediateField.adjoin K {x / y, 1 / y} :=
      IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hw : 1 / y ∈ IntermediateField.adjoin K {x / y, 1 / y} :=
      IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    intro v hv
    rcases hv with rfl | hv
    · have h1 := div_mem hz hw
      rw [show v / y / (1 / y) = v by field_simp] at h1
      exact h1
    · rw [Set.mem_singleton_iff.mp hv]
      have h1 := div_mem (one_mem _) hw
      rw [show (1 : L) / (1 / y) = y by field_simp] at h1
      exact h1
  have hev : ArtinSchreierPicard.ev (algebraMap K L) (x / y) (1 / y) (LegendreChartAtInfinity a) = 0 := by
    rw [ev_Gi]; field_simp; linear_combination -q
  obtain ⟨v1, v2⟩ := inf_val Q q hy hx
  have key := hSP K L (x / y) (1 / y) (LegendreChartAtInfinity a) 0 0 Q hF hadj' hev (der_Gi a) v1 v2
  refine ⟨by simpa using key.1, fun Q' hx' => ?_⟩
  obtain ⟨w1, w2⟩ := inf_val Q' q hy hx'
  exact key.2 Q' w1 w2

end PadicSections.G.LegendreFunctionField
