import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.Means

open NumberField IsDedekindDomain RamanujanSelberg Filter Topology Set
open scoped Classical NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerMeanValueThird
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.PrimePowerMeans

lemma pow_id (x t : ℝ) (j : ℕ) (hx : 0 < x) : (x ^ j) ^ t / x ^ j = (x ^ (t - 1)) ^ j := by
  have h : 0 < x ^ j := pow_pos hx j
  rw [← Real.rpow_sub_one h.ne', ← Real.rpow_natCast x j, ← Real.rpow_natCast (x ^ (t - 1)) j,
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, mul_comm]

lemma summable_prod_of_finite_support_fst {α : Type} (T : Finset α) (f : α × ℕ+ → ℝ) (h0 : ∀ p, p.1 ∉ T → f p = 0)
    (h : ∀ v ∈ T, Summable fun j : ℕ+ => f (v, j)) : Summable f := by
  have e : f = fun p => ∑ v ∈ T, (if p.1 = v then f p else 0) := by
    funext p
    rw [Finset.sum_ite_eq]
    split_ifs with hp
    · rfl
    · exact h0 p hp
  rw [e]
  refine summable_sum fun v hv => ?_
  have hi : Function.Injective (fun j : ℕ+ => ((v, j) : α × ℕ+)) := fun a b hab => (Prod.mk.inj hab).2
  refine (hi.summable_iff ?_).1 ?_
  · intro p hp
    rw [if_neg]
    intro hpv
    exact hp ⟨p.2, by simp [← hpv]⟩
  · simpa [Function.comp_def] using h v hv

theorem main : NumberFieldPlaces.St_q1 → PrimePowerMeanLinearCombination → PrimePowerMeanOfSummable → PrimePowerMeanFinitePlacesInvariance := by
  intro hq ha hd F _ _ S T g A t hST ht hg
  have hq2 : ∀ v : Pl F, 2 ≤ q v := (hq F).1
  set g1 : PlaceExponentPair F → ℝ≥0 := fun p => if p.1 ∈ T then 0 else g p with hg1
  set g2 : PlaceExponentPair F → ℝ≥0 := fun p => if p.1 ∈ T then g p else 0 with hg2
  have e : g = fun p => 1 * g2 p + g1 p := by
    funext p
    by_cases hp : p.1 ∈ T <;> simp [hg1, hg2, hp]
  have h2 : M1 S g2 = 0 := by
    apply hd
    apply summable_prod_of_finite_support_fst T
    · intro p hp
      simp [hg2, hp]
    · intro v hv
      by_cases hvS : v ∈ S
      · simp [hvS]
      have hqv : 0 < q v := by linarith [hq2 v]
      have hl : 0 ≤ Real.log (q v) := Real.log_nonneg (by linarith [hq2 v])
      have hr : q v ^ (t - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hq2 v]) (by linarith)
      have hs : Summable fun j : ℕ+ => A * Real.log (q v) * (q v ^ (t - 1)) ^ (j : ℕ) :=
        ((summable_geometric_of_lt_one (Real.rpow_nonneg hqv.le _) hr).comp_injective
          PNat.coe_injective).mul_left _
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hs
      · simp only [hvS, if_false]
        exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) hl) (pow_pos hqv _).le
      · simp only [hvS, if_false, hg2, hv, if_true]
        have h1 := hg (v, j) hvS
        rw [← pow_id (q v) t j hqv]
        have hQ : Qp ((v, j) : PlaceExponentPair F) = q v ^ (j : ℕ) := rfl
        rw [hQ] at h1 ⊢
        have hp : 0 < q v ^ (j : ℕ) := pow_pos hqv _
        calc (g (v, j) : ℝ) * Real.log (q v) / q v ^ (j : ℕ)
            ≤ (A * (q v ^ (j : ℕ)) ^ t) * Real.log (q v) / q v ^ (j : ℕ) := by gcongr
          _ = A * Real.log (q v) * ((q v ^ (j : ℕ)) ^ t / q v ^ (j : ℕ)) := by ring
  have h1 : M1 S g1 = M1 T g := by
    unfold M1
    congr 1
    funext p
    by_cases hp : p.1 ∈ T
    · simp [hg1, hp, lw]
    · have hpS : p.1 ∉ S := fun h => hp (hST h)
      simp [hg1, hp, hpS, lw]
  calc M1 S g = M1 S (fun p => 1 * g2 p + g1 p) := by rw [← e]
    _ = ((1 : ℝ≥0) : ℝ≥0∞) * M1 S g2 + M1 S g1 := (ha F S).1 1 g2 g1
    _ = M1 T g := by rw [h2, h1]; simp

end GeneralLinearForms.Proofs₂.PrimePowerMeanValueThird
