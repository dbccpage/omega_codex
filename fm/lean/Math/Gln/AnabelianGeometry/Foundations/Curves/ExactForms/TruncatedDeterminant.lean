import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part06
import Gln.AnabelianGeometry.Foundations.Algebra.MonomialIdeals.Main
import Gln.AnabelianGeometry.Foundations.Algebra.WiebeTheorem.Main

noncomputable section

namespace PadicSections.G

open Matrix

theorem prod_X_pow_notMem_span_X_pow {k : Type} [Field k] {g M : ℕ} (hM : 1 ≤ M) :
    (∏ r, (MvPolynomial.X r : MvPolynomial (Fin g) k) ^ (M - 1)) ∉
      Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M) := by
  classical
  intro h
  let φ : MvPolynomial (Fin g) k →+* MvPowerSeries (Fin g) k :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  have hφX : ∀ j, φ (MvPolynomial.X j) = MvPowerSeries.X j := fun j => MvPolynomial.coe_X j
  have h1 := Ideal.mem_map_of_mem φ h
  rw [Ideal.map_span, ← Set.range_comp, map_prod] at h1
  have e2 : ((⇑φ) ∘ fun j => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M) =
      fun j => (MvPowerSeries.X j : MvPowerSeries (Fin g) k) ^ M := by
    ext1 j
    simp only [Function.comp_apply, map_pow, hφX]
  rw [e2] at h1
  simp only [map_pow, hφX] at h1
  exact prod_X_pow_pred_notMem_span_X_pow (k := k) hM h1

theorem map_det_ne_zero_of_pow_eq_mulVec {k R : Type} [Field k] [CommRing R] {g M : ℕ} (hM : 1 ≤ M)
    (ψ : R →+* MvPolynomial (Fin g) k ⧸
      Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ (M + 1)))
    (x : Fin g → R) (hx : ∀ i, ψ (x i) = Ideal.Quotient.mk _ (MvPolynomial.X i))
    (a b : Matrix (Fin g) (Fin g) R) (hz : ∀ i, x i ^ M = ((b * a) *ᵥ x) i) :
    ψ a.det ≠ 0 := by
  classical
  let I := Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ (M + 1))
  let J := Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M)
  let π := Ideal.Quotient.mk I
  choose c0 hc0 using fun r j => Ideal.Quotient.mk_surjective (I := I) (ψ ((b * a) r j))
  let c : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) k) := Matrix.of c0
  have hcm : c.map π = (b * a).map ψ := by
    ext r j
    exact hc0 r j
  have hX : (⇑π ∘ fun j => (MvPolynomial.X j : MvPolynomial (Fin g) k)) = ⇑ψ ∘ x := by
    ext1 j
    exact (hx j).symm
  have hW := monomial_ideal_statement_holds k g M c (fun r => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π _ = 0
    rw [map_sub, map_pow, RingHom.map_mulVec, hcm, hX, ← RingHom.map_mulVec, ← hz r, map_pow,
      hx r, sub_self])
  intro h0
  have hdc : π c.det = 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hcm, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, det_mul, map_mul, h0, mul_zero]
  have hIJ : I ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    show MvPolynomial.X j ^ (M + 1) ∈ J
    rw [pow_succ]
    exact J.mul_mem_right _ (Ideal.subset_span ⟨j, rfl⟩)
  have hcJ : c.det ∈ J := hIJ (Ideal.Quotient.eq_zero_iff_mem.mp hdc)
  apply prod_X_pow_notMem_span_X_pow (k := k) (g := g) hM
  have := J.sub_mem hcJ hW
  rwa [sub_sub_cancel] at this

end PadicSections.G
