import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_algHom_eq_inv (h : ℕ) : ∃ R : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h, ∀ f, R f = inv p h f := by
  obtain ⟨R, hR⟩ := ((groupRingSubstitutionRules_holds p).2 h h (fun i : Fin h => -(Pi.single i 1 : Fin h → ℤ_[p]))).1
  exact ⟨R, fun f => (hR f).trans rfl⟩

theorem neg_pi_single_eq_neg_one (h : ℕ) :
    (fun i : Fin h => -(Pi.single i 1 : Fin h → ℤ_[p])) = (-1 : Matrix (Fin h) (Fin h) ℤ_[p]) := by
  funext i j; simp [Pi.single_apply, Matrix.one_apply, eq_comm]

theorem ex_inv_inv {h : ℕ} (f : padicIntMvPowerSeries p h) : inv p h (inv p h f) = f := by
  show push p _ (push p _ f) = f
  rw [neg_pi_single_eq_neg_one, ((groupRingSubstitutionRules_holds p).2 h h _).2.2.1, neg_one_mul, neg_neg]
  exact (groupRingSubstitutionRules_holds p).1 h f

theorem ex_inv_grp {h : ℕ} (z : Fin h → ℤ_[p]) : inv p h (grp p z) = grp p (-z) := by
  show push p _ (grp p z) = _
  rw [neg_pi_single_eq_neg_one, ((groupRingSubstitutionRules_holds p).2 h h _).2.1]
  simp [Matrix.vecMul_neg]

theorem ex_X_grp {h : ℕ} (k : Fin h) : (X k : padicIntMvPowerSeries p h) = grp p (Pi.single k 1) - 1 := by
  rw [(w64_GR p h).2.2.2.1 k]; ring

theorem ex_grp_smul {h : ℕ} (a : Fin h → ℤ_[p]) (c : ℤ_[p]) :
    ∃ q : padicIntMvPowerSeries p h, grp p (c • a) - 1 = (grp p a - 1) * q := by
  obtain ⟨R, hR⟩ := ((groupRingSubstitutionRules_holds p).2 1 h (fun _ : Fin 1 => a)).1
  have hpush := ((groupRingSubstitutionRules_holds p).2 1 h (fun _ : Fin 1 => a)).2.1
  obtain ⟨q0, hq0⟩ : (X 0 : padicIntMvPowerSeries p 1) ∣ grp p ![c] - 1 := by
    rw [X_dvd_iff]; intro m hm
    have : m = 0 := Finsupp.ext fun i => by fin_cases i; simpa using hm
    subst this
    rw [coeff_zero_eq_constantCoeff]; simp [((w64_GR p 1).2.2.1 ![c]).1]
  refine ⟨R q0, ?_⟩
  have e1 : R (grp p ![c]) = grp p (c • a) := by
    rw [hR, hpush]; congr 1; funext j; simp [Matrix.vecMul, dotProduct]
  have e2 : R (X 0) = grp p a - 1 := by
    rw [ex_X_grp, map_sub, map_one, hR, hpush]; congr 2; funext j; simp [Matrix.vecMul, dotProduct]
  rw [← e1, ← e2, ← map_one R, ← map_sub, hq0, map_mul]

theorem ex_X_mem {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (hsp : ∀ a : Fin h → ℤ_[p], ∃ c : Fin R → ℤ_[p],
    a = ∑ r, c r • δ r) (k : Fin h) : (X k : padicIntMvPowerSeries p h) ∈ Ideal.span (Set.range fun r => th p (δ r) - 1) := by
  set S := Ideal.span (Set.range fun r => th p (δ r) - 1)
  have hP : ∀ c : Fin R → ℤ_[p], grp p (∑ r, c r • δ r) - 1 ∈ S := by
    intro c
    refine Finset.sum_induction _ (fun a => grp p a - 1 ∈ S) (fun a b ha hb => ?_) ?_ (fun r _ => ?_)
    · rw [(w64_GR p h).2.1]
      have : grp p a * grp p b - 1 = (grp p a - 1) * grp p b + (grp p b - 1) := by ring
      rw [this]; exact S.add_mem (S.mul_mem_right _ ha) hb
    · rw [(w64_GR p h).1, sub_self]; exact S.zero_mem
    · obtain ⟨q, hq⟩ := ex_grp_smul (δ r) (c r)
      rw [hq]; exact S.mul_mem_right _ (Ideal.subset_span ⟨r, rfl⟩)
  obtain ⟨c, hc⟩ := hsp (Pi.single k 1)
  rw [ex_X_grp, hc]; exact hP c

theorem ex_span_inv {h R : ℕ} (v : Fin R → padicIntMvPowerSeries p h) (hv : ∀ k, (X k : padicIntMvPowerSeries p h) ∈ Ideal.span (Set.range v))
    (k : Fin h) : (X k : padicIntMvPowerSeries p h) ∈ Ideal.span (Set.range fun r => inv p h (v r)) := by
  obtain ⟨R, hR⟩ := exists_algHom_eq_inv (p := p) h
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hv k)
  have e1 : inv p h (X k) = ∑ r, R (g r) * inv p h (v r) := by
    rw [← hR, ← hg, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, hR (v r)]
  have e2 : (X k : padicIntMvPowerSeries p h) = -(grp p (Pi.single k 1)) * inv p h (X k) := by
    have := (w64_GR p h).2.1 (Pi.single k 1) (-(Pi.single k 1))
    rw [add_neg_cancel, (w64_GR p h).1] at this
    rw [ex_X_grp, ← hR, map_sub, map_one, hR, ex_inv_grp]
    linear_combination -this
  rw [e2, e1, Finset.mul_sum]
  exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩))

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
