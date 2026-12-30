import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Surjectivity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Basic


namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PBAtEveryPrime p h)

theorem fr_eqv_symm_atEveryPrime {x y : D.K} (h1 : Eqv D.β x y) : Eqv D.β y x := by
  obtain ⟨a, rfl⟩ := h1
  exact ⟨-a, by rw [(D.β_neg a).1]; ring⟩

theorem fr_eqv_trans_atEveryPrime {x y z : D.K} (h1 : Eqv D.β x y) (h2 : Eqv D.β y z) : Eqv D.β x z := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  exact ⟨a + b, by rw [(D.β_add a b).1]; ring⟩

open Classical in
theorem eq_sum_filter_coeff_one_smul_atEveryPrime {T : Matrix (Fin R) (Fin R) (PowerSeries D.K)} {xs ws} (hB : EigBasis p D.β T xs ws) {N : ℕ}
    {x : D.K} {ys : Fin N → D.K} {u : Fin R → PowerSeries D.K} {v : Fin N → Fin R → PowerSeries D.K}
    (hu : u ∈ Eig D.β T x) (hv : ∀ j, v j ∈ Eig D.β T (ys j)) (hx : ∀ j, Eqv D.β x (ys j) → ys j = x)
    (φ : Fin N → PowerSeries D.K) (hφ : (PowerSeries.X : PowerSeries D.K) • u = ∑ j, φ j • v j) :
    u = ∑ j ∈ Finset.univ.filter (fun j => ys j = x), PowerSeries.coeff 1 (φ j) • v j := by
  obtain ⟨c, hc, hu'⟩ := fr_eig_co hB hu
  choose e he hv' using fun j => fr_eig_co hB (hv j)
  have h1 := eigBasis_eq_zero_of_sum_smul_eq_zero hB (fun i => PowerSeries.X * (PowerSeries.C (c i) * es (x - xs i)) -
      ∑ j, φ j * (PowerSeries.C (e j i) * es (ys j - xs i))) (by
    simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul _ (_ * _)]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ← hu', ← hv', hφ, sub_self])
  have h2 : ∀ i, c i = ∑ j ∈ Finset.univ.filter (fun j => ys j = x), PowerSeries.coeff 1 (φ j) * e j i := by
    intro i
    by_cases hi : Eqv D.β (xs i) x
    · have h3 := sub_eq_zero.1 (congrFun h1 i)
      have h4 : ∑ j, φ j * (PowerSeries.C (e j i) * es (ys j - xs i)) =
          (∑ j ∈ Finset.univ.filter (fun j => ys j = x), φ j * PowerSeries.C (e j i)) * es (x - xs i) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rw [hj, mul_assoc]
        · rw [he j i fun h5 => hj (hx j (fr_eqv_trans_atEveryPrime D (fr_eqv_symm_atEveryPrime D hi) h5))]; simp
      rw [h4, ← mul_assoc] at h3
      have h5 := congrArg (PowerSeries.coeff 1) (mul_right_cancel₀ (expSeries_ne_zero _) h3)
      simpa [PowerSeries.coeff_mul_C, PowerSeries.coeff_X] using h5
    · rw [hc i hi]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      rw [he j i (by rwa [(Finset.mem_filter.1 hj).2]), mul_zero]
  rw [hu']
  simp only [h2, map_sum, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hv' j, Finset.smul_sum, (Finset.mem_filter.1 hj).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_assoc, PowerSeries.smul_eq_C_mul, map_mul, mul_assoc]

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
