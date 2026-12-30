import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part06
import Gln.AnabelianGeometry.Foundations.Algebra.WiebeTheorem.KoszulSyzygies
import Gln.AnabelianGeometry.Foundations.Algebra.WiebeTheorem.Determinant
import Gln.AnabelianGeometry.Foundations.Algebra.MonomialIdeals.PowerSeriesContraction

noncomputable section

namespace PadicSections.G

open Matrix

theorem monomial_ideal_statement_holds : PadicSections.G.Mv.PolynomialMatrixProperty := by
  classical
  intro k _ g M c hc
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      simp
    · have h1 : (1 : MvPolynomial (Fin g) k) ∈ Ideal.span (Set.range fun j : Fin g =>
          (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ 0) :=
        Ideal.subset_span ⟨⟨0, hg⟩, pow_zero _⟩
      rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]
      trivial
  let φ : MvPolynomial (Fin g) k →+* MvPowerSeries (Fin g) k :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  have hφX : ∀ j, φ (MvPolynomial.X j) = MvPowerSeries.X j := fun j => MvPolynomial.coe_X j
  apply mem_span_X_pow_of_coe_mem
  let x : Fin g → MvPowerSeries (Fin g) k := fun j => MvPowerSeries.X j
  let J := Ideal.span (Set.range fun j : Fin g => (MvPowerSeries.X j : MvPowerSeries (Fin g) k) ^ M)
  let C := c.map φ
  have hCx : ∀ r, (C *ᵥ x) r - x r ^ M ∈ Ideal.span (Set.range fun j => x j ^ (M + 1)) := by
    intro r
    have h1 := Ideal.mem_map_of_mem φ (hc r)
    rw [Ideal.map_span, ← Set.range_comp] at h1
    have e1 : φ ((c *ᵥ fun j => MvPolynomial.X j) r - MvPolynomial.X r ^ M) =
        (C *ᵥ x) r - x r ^ M := by
      have ex : ((⇑φ) ∘ fun j => (MvPolynomial.X j : MvPolynomial (Fin g) k)) = x := by
        ext1 j
        exact hφX j
      rw [map_sub, map_pow, hφX, RingHom.map_mulVec, ex]
    have e2 : ((⇑φ) ∘ fun j => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ (M + 1)) =
        fun j => x j ^ (M + 1) := by
      ext1 j
      simp only [Function.comp_apply, map_pow, hφX, x]
    rw [e1, e2] at h1
    exact h1
  choose a ha using fun r => Ideal.mem_span_range_iff_exists_fun.mp (hCx r)
  let D : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) k) := diagonal fun i => x i ^ (M - 1)
  let B : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) k) :=
    D + Matrix.of (fun r j => a r j * x j ^ M)
  have hBx : ∀ r, (B *ᵥ x) r = (C *ᵥ x) r := by
    intro r
    have : (B *ᵥ x) r = x r ^ (M - 1) * x r + ∑ j, a r j * x j ^ (M + 1) := by
      simp only [B, D, Matrix.add_mulVec, Pi.add_apply, mulVec_diagonal]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, ha r, ← pow_succ, Nat.sub_add_cancel hM]
    ring
  have hxJ : ∀ i, x i ^ M ∈ J := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hCJ : ∀ i, (C *ᵥ x) i ∈ J := by
    intro i
    have e : (C *ᵥ x) i = x i ^ M + ∑ j, a i j * x j ^ (M + 1) := by rw [ha i]; ring
    rw [e]
    refine J.add_mem (hxJ i) (J.sum_mem fun j _ => J.mul_mem_left _ ?_)
    rw [pow_succ]
    exact J.mul_mem_right _ (hxJ j)
  let π := Ideal.Quotient.mk J
  have hQC : C.map π *ᵥ (π ∘ x) = 0 := by
    ext i
    rw [← RingHom.map_mulVec, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hCJ i
  have hQB : B.map π *ᵥ (π ∘ x) = 0 := by
    ext i
    rw [← RingHom.map_mulVec, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, hBx]
    exact hCJ i
  have hsyz : ∀ i, ∃ b : Fin g → Fin g → (MvPowerSeries (Fin g) k ⧸ J),
      B.map π i - C.map π i = fun l => ∑ j, (b j l - b l j) * (π ∘ x) j := by
    intro i
    have hr : ∑ l, (fun l => B i l - C i l) l * MvPowerSeries.X l = 0 := by
      have e1 := hBx i
      simp only [Matrix.mulVec, dotProduct, x] at e1
      simp only [sub_mul, Finset.sum_sub_distrib, e1, sub_self]
    refine ⟨fun j l => π (koszulSyzygyCoeff (fun l => B i l - C i l) j l), ?_⟩
    ext l
    have := syzygy_eq_koszul_sum (fun l => B i l - C i l) hr l
    simp only [Pi.sub_apply, Matrix.map_apply, Function.comp_apply]
    rw [← map_sub, this, map_sum]
    simp only [map_mul, map_sub, x]
  have hdet := det_eq_of_sub_koszul (C.map π) (B.map π) (π ∘ x) hQC hQB hsyz
  have hBD : B.map π = D.map π := by
    ext r j
    simp only [B, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add]
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (J.mul_mem_left _ (hxJ j)), add_zero]
  rw [hBD, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.map_det, Ideal.Quotient.eq] at hdet
  have hDd : D.det = ∏ i, x i ^ (M - 1) := by simp only [D, det_diagonal]
  have hCd : C.det = φ c.det := by rw [RingHom.map_det]; rfl
  have e3 : ((c.det - ∏ r, (MvPolynomial.X r : MvPolynomial (Fin g) k) ^ (M - 1) :
      MvPolynomial (Fin g) k) : MvPowerSeries (Fin g) k) = C.det - D.det := by
    rw [hCd, hDd]
    have hφ : ∀ p : MvPolynomial (Fin g) k, φ p = (p : MvPowerSeries (Fin g) k) := fun p => rfl
    rw [← hφ, map_sub, map_prod]
    simp only [map_pow, hφX, x]
  rw [e3]
  exact hdet

end PadicSections.G
