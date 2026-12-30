import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.FactorialNorm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.PolynomialNormAttained

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem tendsto_pow_sum_finsupp_cofinite_zero {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Tendsto (fun I : Fin m →₀ ℕ => q ^ (∑ i, I i)) cofinite (𝓝 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).comp ?_
  rw [tendsto_atTop]
  intro N
  refine Filter.eventually_cofinite.mpr ((Set.finite_Iic
    (Finsupp.equivFunOnFinite.symm (fun _ : Fin m => N))).subset ?_)
  intro I hI
  simp only [Set.mem_ofPred_eq, not_le] at hI
  rw [Set.mem_Iic, Finsupp.le_def]
  intro i
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (I j)) (Finset.mem_univ i)).trans hI.le

def normRadiusRatio (S : W4Base p Cp G) (t : padicRationalSpace p S.h) : ℝ := S.gnorm t / expConvergenceRadius p

theorem rad_mul_norm_lin_le_gnorm (S : W4Base p Cp G) (t : padicRationalSpace p S.h) (i : Fin S.g) :
    S.rad i * ‖S.lin t i‖ ≤ S.gnorm t :=
  le_ciSup (f := fun i => S.rad i * ‖S.lin t i‖) (Set.finite_range _).bddAbove i

theorem gnorm_nonneg₃ (S : W4Base p Cp G) (t : padicRationalSpace p S.h) : 0 ≤ S.gnorm t :=
  (mul_nonneg (polydisc_rad_pos S 0).le (norm_nonneg _)).trans (rad_mul_norm_lin_le_gnorm S t 0)

theorem normRadiusRatio_nonneg (S : W4Base p Cp G) (t : padicRationalSpace p S.h) : 0 ≤ normRadiusRatio S t :=
  div_nonneg (gnorm_nonneg₃ S t) (expConvergenceRadius_pos₂ p).le

theorem normRadiusRatio_lt (S : W4Base p Cp G) {t : padicRationalSpace p S.h} (ht : t ∈ S.T) : normRadiusRatio S t < 1 := by
  rw [normRadiusRatio, div_lt_one (expConvergenceRadius_pos₂ p)]; exact ht

theorem coeff_expLin (S : W4Base p Cp G) (lam : Fin S.g → Cp) (I : Fin S.g →₀ ℕ) :
    coeff I (S.expLin lam) = ∏ i, lam i ^ I i / ((I i).factorial : Cp) := rfl

theorem expLin_weight (S : W4Base p Cp G) (t : padicRationalSpace p S.h) (I : Fin S.g →₀ ℕ) :
    ‖coeff I (S.expLin (S.lin t))‖ * I.prod (S.rad · ^ ·) ≤ normRadiusRatio S t ^ (∑ i, I i) := by
  rw [coeff_expLin, Finsupp.prod_fintype _ _ (fun i => pow_zero _), norm_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _)
    (pow_pos (polydisc_rad_pos S i) _).le) (fun i _ => ?_)
  have h1 := norm_pow_div_factorial_le₂ S (S.lin t i) (I i)
  have hr := polydisc_rad_pos S i
  have hom := expConvergenceRadius_pos₂ p
  calc ‖S.lin t i ^ I i / ((I i).factorial : Cp)‖ * S.rad i ^ I i
      ≤ (‖S.lin t i‖ / expConvergenceRadius p) ^ I i * S.rad i ^ I i :=
        mul_le_mul_of_nonneg_right h1 (pow_pos hr _).le
    _ = (S.rad i * ‖S.lin t i‖ / expConvergenceRadius p) ^ I i := by rw [← mul_pow]; ring_nf
    _ ≤ normRadiusRatio S t ^ I i := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        exact div_le_div_of_nonneg_right (rad_mul_norm_lin_le_gnorm S t i) hom.le

theorem lin_mem_coefficient_field (S : W4Base p Cp G) (t : padicRationalSpace p S.h) (i : Fin S.g) : S.lin t i ∈ S.F' := by
  refine Fin.cases ?_ ?_ i
  · simp only [W4Base.lin, Fin.cons_zero, W4Base.be]
    exact sum_mem fun j _ => mul_mem (S.C_le_F' (S.c_mem j t)) (S.H'_le_F' (S.pointCoordMem j))
  · intro l
    simp only [W4Base.lin, Fin.cons_succ]
    exact S.C_le_F' (S.up_mem l t)

theorem expLin_lin_mem_OP (S : W4Base p Cp G) {t : padicRationalSpace p S.h} (ht : t ∈ S.T) :
    S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra S.F' := by
  refine Subring.mem_inf.mpr ⟨?_, fun I => ?_⟩
  · show IsRestricted S.rad (S.expLin (S.lin t))
    unfold IsRestricted
    refine squeeze_zero (fun I => mul_nonneg (norm_nonneg _)
      (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (polydisc_rad_pos S) I).le) (fun I => expLin_weight S t I)
      (tendsto_pow_sum_finsupp_cofinite_zero (normRadiusRatio_nonneg S t) (normRadiusRatio_lt S ht))
  · rw [coeff_expLin]
    exact prod_mem fun i _ => div_mem (pow_mem (lin_mem_coefficient_field S t i) _) (natCast_mem _ _)

theorem specializationTerm_exp (S : W4Base p Cp G) (t : padicRationalSpace p S.h) (u0 : Fin S.e → Cp) (n : ℕ)
    (J : Fin S.e →₀ ℕ) :
    specializationTerm S u0 (S.expLin (S.lin t)) n J = S.be t ^ n / (n.factorial : Cp) *
      ∏ l, (S.up l t * u0 l) ^ J l / ((J l).factorial : Cp) := by
  unfold specializationTerm
  rw [coeff_expLin, show (∏ i : Fin S.g, S.lin t i ^ (consIndex S.e n J) i /
      (((consIndex S.e n J) i).factorial : Cp)) = ∏ i : Fin (S.e + 1), S.lin t i ^
      (consIndex S.e n J) i / (((consIndex S.e n J) i).factorial : Cp) from rfl,
    Fin.prod_univ_succ]
  simp only [consIndex_eq_finsupp_cons, Finsupp.cons_zero, Finsupp.cons_succ, W4Base.lin, Fin.cons_zero,
    Fin.cons_succ]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [mul_pow]; ring

theorem specializeSeries_expLin_eq_C_mul_expOneVarSeries (S : W4Base p Cp G) {t : padicRationalSpace p S.h} (ht : t ∈ S.T) {u0 : Fin S.e → Cp}
    (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖) :
    ∃ c : Cp, c ≠ 0 ∧
      specializeSeries S u0 (S.expLin (S.lin t)) = MvPowerSeries.C c * expOneVarSeries (S.vr * S.be t) := by
  classical
  set x : Fin S.e → Cp := fun l => S.up l t * u0 l with hx
  set f : (Fin S.e →₀ ℕ) → Cp := fun J => ∏ l, x l ^ J l / ((J l).factorial : Cp) with hf
  set q := normRadiusRatio S t with hqdef
  have hq0 : 0 ≤ q := normRadiusRatio_nonneg S t
  have hq1 : q < 1 := normRadiusRatio_lt S ht
  have hom := expConvergenceRadius_pos₂ p
  have hxq : ∀ l, ‖x l‖ / expConvergenceRadius p ≤ q := by
    intro l
    refine div_le_div_of_nonneg_right ?_ hom.le
    have := rad_mul_norm_lin_le_gnorm S t l.succ
    simp only [W4Base.rad, W4Base.lin, Fin.cons_succ] at this
    show ‖S.up l t * u0 l‖ ≤ S.gnorm t
    rw [norm_mul]
    calc ‖S.up l t‖ * ‖u0 l‖ ≤ ‖S.up l t‖ * ‖S.vr' l‖ :=
          mul_le_mul_of_nonneg_left (hu l) (norm_nonneg _)
      _ = ‖S.vr' l‖ * ‖S.up l t‖ := mul_comm _ _
      _ ≤ S.gnorm t := this
  have hfle : ∀ J, ‖f J‖ ≤ q ^ (∑ l, J l) := by
    intro J
    rw [hf, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
    exact (norm_pow_div_factorial_le₂ S (x l) (J l)).trans
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hom.le) (hxq l) _)
  have hfs : Summable f := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm hfle (tendsto_pow_sum_finsupp_cofinite_zero hq0 hq1))
  set c := ∑' J, f J with hc
  have hf0 : f 0 = 1 := by simp [hf]
  have hrest : ‖∑' J, (if J = 0 then 0 else f J)‖ ≤ q := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hq0 fun J => ?_
    split_ifs with hJ
    · simpa using hq0
    · refine (hfle J).trans (pow_le_of_le_one hq0 hq1.le ?_)
      intro hs
      apply hJ
      ext l
      have := (Finset.sum_eq_zero_iff.mp hs) l (Finset.mem_univ l)
      simpa using this
  have hc1 : ‖c - 1‖ < 1 := by
    rw [hc, hfs.tsum_eq_add_tsum_ite 0, hf0, add_sub_cancel_left]
    exact hrest.trans_lt hq1
  refine ⟨c, fun h0 => ?_, ?_⟩
  · have := AbsoluteGrothendieck.PadicPeriodAnalysis.R.norm_eq_one_of_sub_one hc1
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · ext t'
    rw [coeff_specializeSeries, MvPowerSeries.coeff_C_mul]
    simp only [specializationTerm_exp]
    rw [tsum_mul_left]
    show _ = c * ((S.vr * S.be t) ^ (t' 0) / ((t' 0).factorial : Cp))
    rw [mul_pow]
    ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
