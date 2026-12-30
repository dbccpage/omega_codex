import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.SemilinearTransport

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections PowerSeries Matrix
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R n : ℕ}
  {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {y : Fin n → CC} {w : Fin n → Fin R → PowerSeries CC}

theorem constantCoeff_theta_eq_mulVec (c : Fin R → PowerSeries CC) (r : Fin R) :
    constantCoeff (ThetaConnection T c r) = (T.map constantCoeff *ᵥ fun r => constantCoeff (c r)) r := by
  simp [ThetaConnection, Matrix.mulVec, dotProduct]

theorem eucl_val_pow (hw : ∀ i r, ThetaConnection T (w i) r = (1 + C (y i) * X) * w i r) (k : ℕ) :
    ∀ c : Fin R → PowerSeries CC, (X ^ k : PowerSeries CC) • c ∈ Submodule.span (PowerSeries CC) (Set.range w) →
      (T.map constantCoeff *ᵥ fun r => constantCoeff (c r)) = (fun r => constantCoeff (c r)) →
      (fun r => constantCoeff (c r)) ∈ Submodule.span CC (Set.range fun f r => constantCoeff (w f r)) := by
  induction k with
  | zero =>
    intro c hc _
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hc
    rw [pow_zero, one_smul] at hg
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun f => constantCoeff (g f), funext fun r => ?_⟩
    simp [← hg]
  | succ k ih =>
    intro c hc h0
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hc
    have e : (fun r => constantCoeff ((ThetaConnection T c + (k : PowerSeries CC) • c) r)) =
        ((k : CC) + 1) • fun r => constantCoeff (c r) := funext fun r => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, constantCoeff_theta_eq_mulVec, h0, map_natCast]
      ring
    have h1 := ih (ThetaConnection T c + (k : PowerSeries CC) • c) ((Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun f => derivative (R := CC) (g f) + C (y f) * g f, funext fun r => mul_left_cancel₀ X_ne_zero ?_⟩)
      (by rw [e, mulVec_smul, h0])
    · rw [e] at h1
      exact (Submodule.smul_mem_iff _ (Nat.cast_add_one_ne_zero k)).1 h1
    have h2 := congrFun (congrArg (ThetaConnection T) hg) r
    have h3 := congrFun hg r
    simp only [thetaOperator_sum, Finset.sum_apply, thetaOperator_smul₂, hw, Pi.smul_apply, smul_eq_mul, Derivation.leibniz_pow,
      derivative_X, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_succ, mul_one] at h2 h3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.mul_sum]
    have h4 : ∑ f, X * ((derivative (R := CC) (g f) + C (y f) * g f) * w f r) =
        ∑ f, (X * derivative (R := CC) (g f) * w f r + g f * ((1 + C (y f) * X) * w f r)) - ∑ f, g f * w f r := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [h4, h2, h3]
    ring

theorem eucl_val_sat (hw : ∀ i r, ThetaConnection T (w i) r = (1 + C (y i) * X) * w i r) {x : CC} {v c : Fin R → PowerSeries CC}
    (hv : ∀ r, ThetaConnection T v r = (1 + C x * X) * v r) {d : PowerSeries CC} (d0 : d ≠ 0)
    (hc : d • c ∈ Submodule.span (PowerSeries CC) (Set.range w))
    (e : ∀ r, constantCoeff (v r) = constantCoeff (c r)) :
    (fun r => constantCoeff (v r)) ∈ Submodule.span CC (Set.range fun f r => constantCoeff (w f r)) := by
  have h1 : (T.map constantCoeff *ᵥ fun r => constantCoeff (v r)) = fun r => constantCoeff (v r) :=
    funext fun r => by rw [← constantCoeff_theta_eq_mulVec, hv]; simp
  simp only [e] at h1 ⊢
  refine eucl_val_pow hw d.order.toNat c ?_ h1
  rw [← X_pow_order_mul_divXPowOrder (f := d), mul_comm, mul_smul] at hc
  exact (Submodule.smul_mem_iff_of_isUnit _ (isUnit_divided_by_X_pow_order d0)).1 hc

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
