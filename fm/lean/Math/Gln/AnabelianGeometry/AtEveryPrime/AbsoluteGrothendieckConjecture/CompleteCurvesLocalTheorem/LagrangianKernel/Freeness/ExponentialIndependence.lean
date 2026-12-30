import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.ExponentialIndependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.GlobalEigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.GramEntries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Surjectivity


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem holR_C_atEveryPrime (n : ℕ) (c : D.K) : IsHolomorphicOverRadius D.β (D.r n) (PowerSeries.C c) :=
  ⟨{0}, fun _ => PowerSeries.C c, by simp [fr_β0_atEveryPrime, expSeries_zero₅], fun _ _ =>
    (fr_TT_iff (D.r_pos n) _).1 (fr_C_TT (D.r_pos n) c)⟩

def levelDiscFunctionsAtEveryPrime (n : ℕ) : Subring (PowerSeries D.K) where
  carrier := {f | IsHolomorphicOverRadius D.β (D.r n) f}
  zero_mem' := by simpa using holR_C_atEveryPrime D n 0
  one_mem' := by simpa using holR_C_atEveryPrime D n 1
  add_mem' := fun hf hg => ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 _ (D.r_pos n) _ _ hf hg).1
  mul_mem' := fun hf hg => ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 _ (D.r_pos n) _ _ hf hg).2.1
  neg_mem' := fun {f} hf => by
    have := ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 _ (D.r_pos n) _ _ (holR_C_atEveryPrime D n (-1)) hf).2.1
    simpa using this

theorem es_beta_mem_holomorphic_atEveryPrime (n : ℕ) (a : Fin h → ℤ_[p]) : es (D.β a) ∈ levelDiscFunctionsAtEveryPrime D n :=
  ⟨{a}, fun _ => 1, by simp, fun _ _ => (fr_TT_iff (D.r_pos n) _).1 (one_mem _)⟩

theorem eventually_expConvergenceRadius_lt_of_not_eqv_atEveryPrime (W : Finset D.K) : ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∀ y ∈ W, ∀ y' ∈ W, ¬ Eqv D.β y' y →
    ∀ a, expConvergenceRadius p < D.r n * ‖(y - y') - D.β a‖ := by
  obtain ⟨n0, h0⟩ := eventually_expConvergenceRadius_le_of_not_equiv_atEveryPrime D W
  refine ⟨n0 + 1, fun n hn y hy y' hy' hE a => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := h0 m (by omega) y hy y' hy' hE a
  have h2 : D.r (m + 1) = p * D.r m := by simp only [PBAtEveryPrime.r]; ring
  have h3 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h4 := expConvergenceRadius_pos₅ (p := p)
  rw [h2, mul_assoc, mul_comm (D.r m)]
  nlinarith

theorem eq_zero_of_sum_es_mul_eq_zero_atEveryPrime {n : ℕ} {ι : Type} [Fintype ι] (z : ι → D.K) (H : ι → PowerSeries D.K)
    (hz : ∀ i j, i ≠ j → ∀ a, expConvergenceRadius p < D.r n * ‖(z i - z j) - D.β a‖) (hH : ∀ i, H i ∈ levelDiscFunctionsAtEveryPrime D n)
    (h0 : ∑ i, es (z i) * H i = 0) (i0 : ι) : H i0 = 0 := by
  classical
  have hr := D.r_pos n
  obtain ⟨c, -, -, hc, hc'⟩ := D.r_val n
  obtain ⟨Ξ, -, hΞ, h1, -⟩ := (D.hInd D.K D.io h D.β D.io_norm D.β_lin).2 (D.r n) hr ⟨c, hc⟩ hc'
  choose g hg using fun i => h1 _ (hH i)
  obtain ⟨-, -, hI, -⟩ := D.hFun D.K D.io h D.β D.io_norm D.β_lin
  set e := (Fintype.equivFin (ι × Ξ)).symm
  have key := hI (D.r n) _ (fun i => z (e i).1 + D.β (e i).2) (fun i => g (e i).1 (e i).2) hr ⟨c, hc⟩
    (fun i => (hg _).2 _ (e i).2.2) ?_ ?_
  · rw [(hg i0).1]
    refine Finset.sum_eq_zero fun a ha => ?_
    have := congrFun key (e.symm (i0, ⟨a, ha⟩))
    simp only [Equiv.apply_symm_apply, Pi.zero_apply] at this
    rw [this, mul_zero]
  · intro i j hij
    by_cases h2 : (e i).1 = (e j).1
    · have h3 : ((e i).2 : Fin h → ℤ_[p]) ≠ (e j).2 := fun h3 => hij (e.injective (Prod.ext h2 (Subtype.ext h3)))
      rw [h2, add_sub_add_left_eq_sub, ← D.lp_βs]
      refine lt_of_le_of_ne (not_lt.1 fun hl => h3 ?_) (hc' _).symm
      exact (hΞ (e i).2).unique ⟨(e i).2.2, D.inLevelSublattice_sub_self n _⟩ ⟨(e j).2.2, hl⟩
    · have := hz _ _ h2 ((e j).2 - (e i).2)
      rw [D.lp_βs] at this
      convert this using 3; ring
  · rw [Equiv.sum_comp e (fun q : ι × Ξ => es (z q.1 + D.β q.2) * g q.1 q.2), Fintype.sum_prod_type, ← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hg i).1, Finset.mul_sum, Finset.sum_coe_sort Ξ (fun a => es (z i + D.β a) * g i a)]
    exact Finset.sum_congr rfl fun a _ => by rw [expSeries_add₅, mul_assoc]

open Classical in
theorem sum_class_es_mul_eq_zero_atEveryPrime {n : ℕ} {ι : Type} [Fintype ι] (z : ι → D.K) (H : ι → PowerSeries D.K)
    (hz : ∀ i j, ¬ Eqv D.β (z j) (z i) → ∀ a, expConvergenceRadius p < D.r n * ‖(z i - z j) - D.β a‖)
    (hH : ∀ i, H i ∈ levelDiscFunctionsAtEveryPrime D n) (h0 : ∑ i, es (z i) * H i = 0) (i0 : ι) :
    ∑ i ∈ Finset.univ.filter (fun i => Eqv D.β (z i) (z i0)), es (z i) * H i = 0 := by
  let s : Setoid ι := ⟨fun i j => Eqv D.β (z i) (z j), fun i => ⟨0, by rw [fr_β0_atEveryPrime, add_zero]⟩,
    fr_eqv_symm_atEveryPrime D, fr_eqv_trans_atEveryPrime D⟩
  have ha : ∀ i, ∃ a, z i = z (Quotient.mk s i).out + D.β a := fun i => Quotient.mk_out (s := s) i
  choose a ha using ha
  have e : ∀ C : Quotient s, es (z C.out) * ∑ i ∈ Finset.univ.filter (fun i => Quotient.mk s i = C),
      es (D.β (a i)) * H i = ∑ i ∈ Finset.univ.filter (fun i => Quotient.mk s i = C), es (z i) * H i := by
    intro C
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, ← expSeries_add₅, ← (Finset.mem_filter.1 hi).2, ← ha]
  have h1 := eq_zero_of_sum_es_mul_eq_zero_atEveryPrime D (n := n) (fun C : Quotient s => z C.out)
    (fun C => ∑ i ∈ Finset.univ.filter (fun i => Quotient.mk s i = C), es (D.β (a i)) * H i)
    (fun C C' hC => hz _ _ fun hE => hC (Quotient.out_equiv_out.1 (show s _ _ from hE)).symm)
    (fun C => sum_mem fun i _ => mul_mem (es_beta_mem_holomorphic_atEveryPrime D n _) (hH i))
    (by simp only [e]; rw [Finset.sum_fiberwise, h0]) (Quotient.mk s i0)
  have h2 := e (Quotient.mk s i0)
  rw [h1, mul_zero] at h2
  rw [h2]
  exact Finset.sum_congr (Finset.filter_congr fun i _ => (Quotient.eq (r := s)).symm) fun _ _ => rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
