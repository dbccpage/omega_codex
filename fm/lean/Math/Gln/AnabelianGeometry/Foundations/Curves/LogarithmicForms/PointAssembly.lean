import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem PointSumDivisor.unif_ne_zero {V : HPlace k F} {t : F} (ht : IsUnif V t) :
    V.1.valuation t ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ : ∃ x : F, x ∉ V.1 := by
    by_contra hc
    push Not at hc
    exact V.2.2 (eq_top_iff.2 fun x _ => hc x)
  have hx1 : 1 < V.1.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx V.1.zero_mem
  have hlt : V.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx1
  have := ht.2 _ hlt
  rw [h0, le_zero_iff, map_inv₀, inv_eq_zero, Valuation.zero_iff] at this
  exact hx0 this

theorem PointSumDivisor.formIn_mono {E E' : HDiv k F} {ω : KaehlerDifferential k F}
    (h : FormIn E ω) (hle : ∀ V, E V ≤ E' V) : FormIn E' ω := by
  intro V t ht
  obtain ⟨a, ha, hv⟩ := h V t ht
  refine ⟨a, ha, hv.trans ?_⟩
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (PointSumDivisor.unif_ne_zero ht)) ht.1.le
    (by have := hle V; omega)

theorem PointSumDivisor.pts_apply {n : ℕ} (z : Fin n → HPlace k F) (V : HPlace k F) :
    0 ≤ DivisorOfPlaces z V := by
  classical
  unfold DivisorOfPlaces
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun j _ => by
    rw [Finsupp.single_apply]; split_ifs <;> omega

theorem PointSumDivisor.pts_at {n : ℕ} (z : Fin n → HPlace k F) (hz : Function.Injective z) (j : Fin n) :
    DivisorOfPlaces z (z j) = 1 := by
  classical
  unfold DivisorOfPlaces
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Finsupp.single_apply, if_neg]
    exact fun h => hij (hz h)
  · simp

theorem PointSumDivisor.deg_pts {n : ℕ} (z : Fin n → HPlace k F) (hz : ∀ j, (z j).deg = 1) :
    (DivisorOfPlaces z).deg = n := by
  change degHom k F (DivisorOfPlaces z) = n
  unfold DivisorOfPlaces
  rw [map_sum]
  have : ∀ j, degHom k F (Finsupp.single (z j) 1) = 1 := fun j => by
    change HDiv.deg _ = 1
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hz j]; simp
  simp [this]

end G
end PadicSections

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem hAsm_holds : ThetaAvoidanceOfPoints := by
  intro k F _ _ _ p g B hB hex z hz hzB hcore
  refine ⟨?_, ?_⟩
  · have h1 := PointSumDivisor.deg_pts z (fun j => (hzB j).1)
    have h2 : (DivisorOfPlaces z - B).deg = (DivisorOfPlaces z).deg - B.deg := map_sub (degHom k F) _ _
    rw [h2, h1, hB.2.2.2.1]
    simp
  · rintro ⟨h, hne, hF⟩
    have hp : (0 : ℤ) ≤ p := by positivity
    have hFB : FormIn ((p : ℤ) • B) (dd (k := k) h) := PointSumDivisor.formIn_mono hF (fun V => by
      have hP := PointSumDivisor.pts_apply z V
      simp only [Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
      nlinarith [mul_nonneg hp hP])
    obtain ⟨f, hf, hdf⟩ := hex h hFB
    apply hne
    rw [hdf]
    apply hcore f hf
    intro j t ht
    obtain ⟨a, ha, hv⟩ := hF (z j) t ht
    have he : -((-((p : ℤ) • (DivisorOfPlaces z - B))) (z j)) = (p : ℤ) := by
      simp only [Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
        PointSumDivisor.pts_at z hz j, (hzB j).2]
      ring
    rw [he] at hv
    exact ⟨a, hdf ▸ ha, hv⟩

end G
end PadicSections

end
