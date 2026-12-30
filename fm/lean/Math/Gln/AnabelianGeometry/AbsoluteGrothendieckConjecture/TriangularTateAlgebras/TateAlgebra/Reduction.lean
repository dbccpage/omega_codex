import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.Basic
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {σ : Type}

theorem residueMap_zero (r : Red p K) : r.res 0 = 0 := by
  have h := r.res_add 0 0 (by simp) (by simp)
  rw [add_zero] at h
  linear_combination -h

theorem residueMap_neg (r : Red p K) {x : K} (hx : ‖x‖ ≤ 1) : r.res (-x) = -r.res x := by
  have h := r.res_add x (-x) hx (by rwa [norm_neg])
  rw [add_neg_cancel, residueMap_zero] at h
  linear_combination -h

theorem norm_sum_le_one_and_residueMap_sum (r : Red p K) {ι : Type*} (s : Finset ι) (x : ι → K) (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    ‖∑ i ∈ s, x i‖ ≤ 1 ∧ r.res (∑ i ∈ s, x i) = ∑ i ∈ s, r.res (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueMap_zero]
  | insert a s has ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have ha := hx a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha h1),
      by rw [r.res_add _ _ ha h1, h2]⟩

variable {r : Red p K}

theorem isReduction_zero : IsRed r (0 : MvPowerSeries σ K) 0 :=
  ⟨restrictedSeries_zero, fun I => by simp, fun I => by simp [residueMap_zero]⟩

theorem isReduction_C {c : K} (hc : ‖c‖ ≤ 1) :
    IsRed r (C c : MvPowerSeries σ K) (MvPolynomial.C (r.res c)) := by
  classical
  refine ⟨restrictedSeries_C c, fun I => ?_, fun I => ?_⟩
  · rw [coeff_C]; split_ifs
    · exact hc
    · simp
  · rw [coeff_C, CompatibilityTheory.MvPolynomial.coeff_C]
    rcases eq_or_ne I 0 with h | h
    · subst h; simp
    · simp [h, Ne.symm h, residueMap_zero]

theorem isReduction_one : IsRed r (1 : MvPowerSeries σ K) 1 := by
  have := isReduction_C (σ := σ) (r := r) (c := 1) (by simp)
  rwa [map_one, r.res_one, map_one] at this

theorem isReduction_X (i : σ) : IsRed r (X i : MvPowerSeries σ K) (MvPolynomial.X i) := by
  classical
  refine ⟨restrictedSeries_X i, fun I => ?_, fun I => ?_⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_X, CompatibilityTheory.MvPolynomial.coeff_X']
    rcases eq_or_ne I (Finsupp.single i 1) with h | h
    · subst h; simp [r.res_one]
    · simp [h, Ne.symm h, residueMap_zero]

theorem isReduction_add {f h : MvPowerSeries σ K} {P Q : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsRed r h Q) : IsRed r (f + h) (P + Q) :=
  ⟨restrictedSeries_add hf.1 hh.1, fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf.2.1 I) (hh.2.1 I)),
   fun I => by rw [map_add, CompatibilityTheory.MvPolynomial.coeff_add, r.res_add _ _ (hf.2.1 I) (hh.2.1 I), hf.2.2, hh.2.2]⟩

theorem isReduction_neg {f : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P) :
    IsRed r (-f) (-P) :=
  ⟨restrictedSeries_neg hf.1, fun I => by rw [map_neg, norm_neg]; exact hf.2.1 I,
   fun I => by rw [map_neg, CompatibilityTheory.MvPolynomial.coeff_neg, residueMap_neg r (hf.2.1 I), hf.2.2]⟩

theorem isReduction_sub {f h : MvPowerSeries σ K} {P Q : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsRed r h Q) : IsRed r (f - h) (P - Q) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact isReduction_add hf (isReduction_neg hh)

theorem isReduction_mul {f h : MvPowerSeries σ K} {P Q : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsRed r h Q) : IsRed r (f * h) (P * Q) := by
  classical
  have hR := restrictedSeries_mul hf.1 hh.1
  have hI : HasIntegralCoeffs₃ (f * h) := by
    rw [integralSeries_iff_unitGaussNorm_le_one hR]
    have h1 := (integralSeries_iff_unitGaussNorm_le_one hf.1).mp hf.2.1
    have h2 := (integralSeries_iff_unitGaussNorm_le_one hh.1).mp hh.2.1
    calc gn (f * h) ≤ gn f * gn h := unitGaussNorm_mul_le hf.1 hh.1
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (unitGaussNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨hR, hI, fun I => ?_⟩
  rw [MvPowerSeries.coeff_mul, CompatibilityTheory.MvPolynomial.coeff_mul]
  rw [(norm_sum_le_one_and_residueMap_sum r _ _ fun x _ => (norm_mul_le _ _).trans
    (mul_le_one₀ (hf.2.1 _) (norm_nonneg _) (hh.2.1 _))).2]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [r.res_mul _ _ (hf.2.1 _) (hh.2.1 _), hf.2.2, hh.2.2]

theorem isReduction_pow {f : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P) (n : ℕ) :
    IsRed r (f ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using (isReduction_one (σ := σ) (r := r))
  | succ n ih => rw [pow_succ, pow_succ]; exact isReduction_mul ih hf

theorem isReduction_sum {ι : Type} (s : Finset ι) {f : ι → MvPowerSeries σ K}
    {P : ι → MvPolynomial σ r.k} (h : ∀ i ∈ s, IsRed r (f i) (P i)) :
    IsRed r (∑ i ∈ s, f i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isReduction_zero (σ := σ) (r := r))
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact isReduction_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

end AbsoluteGrothendieck.UltrametricPolydiscs
