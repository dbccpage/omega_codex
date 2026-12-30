import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
theorem ds_holds₂ : CocycleDescent₂ := by
  intro G E _ _ _ _ _ o iso H 𝒩 c δ u ba con tr c1 cd coc cu un
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (un 1)
  have d1 : δ < 1 := by nlinarith
  have u1 : u 1 = 1 := by
    have h := coc 1 1
    rw [one_mul, one_smul] at h
    have hu : IsUnit (u 1) := by
      have := (Units.oneSub (1 - u 1) (by rw [norm_sub_rev]; exact (un 1).trans_lt d1)).isUnit
      simpa using this
    exact (hu.mul_left_cancel (by rw [mul_one]; exact h)).symm
  have nu : ∀ s y, ‖u s * s • y‖ ≤ ‖y‖ := fun s y => by
    have : ‖u s‖ ≤ 1 := by
      rw [← sub_add_cancel (u s) 1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((un s).trans d1.le) o)
    exact (norm_mul_le _ _).trans (by rw [iso]; exact mul_le_of_le_one_left (norm_nonneg _) this)
  have step : ∀ (d : E) (η η' : ℝ), 0 < η' → (∀ s ∈ H, ‖u s * s • d - d‖ ≤ η) → ∃ d', ‖d' - d‖ ≤ c * η ∧ ∀ s ∈ H, ‖u s * s • d' - d'‖ ≤ η' := by
    intro d η η' h' h
    have η0 : 0 ≤ η := (norm_nonneg _).trans (h 1 (one_mem _))
    have e0 : 0 < η' / c := by positivity
    obtain ⟨N1, m1, h1⟩ := con d _ e0
    obtain ⟨N2, m2, h2⟩ := cu (η' / c / (‖d‖ + 1)) (by positivity)
    obtain ⟨N, m, hN⟩ := ba.2.2 N1 m1 N2 m2
    have sm : ∀ n ∈ N, ‖u n * n • d - d‖ ≤ η' / c := fun n hn => by
      rw [show u n * n • d - d = (u n - u 1) * n • d + (n • d - (1 : G) • d) by rw [u1, one_smul]; noncomm_ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans ?_) (h1 n (hN hn).1))
      have := h2 n (hN hn).2
      rw [le_div_iff₀ (by positivity)] at this
      rw [iso]; nlinarith [norm_nonneg (u n - u 1)]
    obtain ⟨x, ⟨x1, x2⟩, x3⟩ := tr N m
    have := (ba.2.1 N m).2
    have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
    rw [finsum_eq_sum_of_fintype] at x2
    refine ⟨∑ q : H ⧸ N.subgroupOf H, u q.out * (q.out : G) • (d * x), ?_, fun s hs => ?_⟩
    · rw [show ∑ q : H ⧸ N.subgroupOf H, u q.out * (q.out : G) • (d * x) - d = ∑ q : H ⧸ N.subgroupOf H, (u q.out * (q.out : G) • d - d) * (q.out : G) • x by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, x2, smul_mul', mul_assoc, mul_one]]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => (norm_mul_le _ _).trans ?_
      rw [iso, mul_comm]; exact mul_le_mul x3 (h _ q.out.2) (norm_nonneg _) (by linarith)
    · rw [Finset.smul_sum, Finset.mul_sum, ← Equiv.sum_comp (MulAction.toPerm (⟨s, hs⟩ : H)) fun q : H ⧸ N.subgroupOf H => u q.out * (q.out : G) • (d * x), ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h'.le fun q _ => ?_
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) ((⟨s, hs⟩ : H) * q.out)
      have e : (MulAction.toPerm (⟨s, hs⟩ : H)) q = QuotientGroup.mk ((⟨s, hs⟩ : H) * q.out) := (MulAction.Quotient.mk_smul_out _ _ _).symm
      have nx : (n.1.1 : G) • x = x := x1 _ ⟨n.1.2, n.2⟩
      rw [e, hn]
      rw [show u s * s • (u q.out * (q.out : G) • (d * x)) - u (((⟨s, hs⟩ : H) * q.out * n : H) : G) * (((⟨s, hs⟩ : H) * q.out * n : H) : G) • (d * x) =
          u (s * q.out) * (s * q.out : G) • (-(u n.1.1 * n.1.1 • d - d) * x) by
        simp only [Subgroup.coe_mul, coc, mul_smul, smul_mul', nx, neg_sub, sub_mul, smul_sub, mul_sub, mul_assoc]]
      refine (nu _ _).trans ((norm_mul_le _ _).trans ?_)
      rw [norm_neg]
      exact (mul_le_mul (sm _ n.2) x3 (norm_nonneg _) e0.le).trans (by rw [div_mul_cancel₀ _ (by linarith)])
  rcases d0.eq_or_lt with z | z
  · exact ⟨1, by simp [← z], fun s _ => by simpa [← z, sub_eq_zero] using un s⟩
  let I : ℕ → E → Prop := fun k d => ‖d - 1‖ ≤ c * δ ∧ ∀ s ∈ H, ‖u s * s • d - d‖ ≤ δ * (1 / 2) ^ k
  have st : ∀ k d, ∃ d', I k d → I (k + 1) d' ∧ dist d d' ≤ c * δ * (1 / 2) ^ k := fun k d => by
    by_cases hd : I k d
    swap
    · exact ⟨0, fun h => absurd h hd⟩
    obtain ⟨d', a, b⟩ := step d _ (δ * (1 / 2) ^ (k + 1)) (by positivity) hd.2
    refine ⟨d', fun _ => ⟨⟨?_, b⟩, by rwa [dist_comm, dist_eq_norm, mul_assoc]⟩⟩
    rw [← sub_add_sub_cancel d' d 1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right d0 (pow_le_one₀ (by norm_num) (by norm_num))) (by linarith))) hd.1)
  choose F hF using st
  let f : ℕ → E := fun k => Nat.rec 1 F k
  have hf : ∀ k, I k (f k) := fun k => by
    induction k with
    | zero => exact ⟨by simp [f]; positivity, fun s _ => by simpa [f] using un s⟩
    | succ k ih => exact (hF k _ ih).1
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) (c * δ) (by norm_num) fun k => (hF k _ (hf k)).2 : CauchySeq f)
  refine ⟨d, le_of_tendsto' (hd.sub_const 1).norm fun k => (hf k).1, fun s hs => ?_⟩
  have sc : Continuous fun x : E => s • x := AddMonoidHomClass.continuous_of_bound (MulSemiringAction.toRingHom G E s) 1 fun x => by simp [iso]
  have l1 := ((((sc.tendsto d).comp hd).const_mul (u s)).sub hd).norm
  have l2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul δ
  have := le_of_tendsto_of_tendsto' l1 l2 fun k => (hf k).2 s hs
  rwa [mul_zero, norm_le_zero_iff, sub_eq_zero] at this
end ProPGrothendieck.SenTheoryCharts
