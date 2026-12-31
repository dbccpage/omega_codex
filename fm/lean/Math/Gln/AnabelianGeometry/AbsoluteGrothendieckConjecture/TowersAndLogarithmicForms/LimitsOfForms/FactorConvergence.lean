import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitsOfForms.RootConvergence

namespace AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
open Filter Topology Polynomial

noncomputable section
variable {Ω : Type} [NormedField Ω]

theorem lm_prod_conv [IsAlgClosed Ω] [CharZero Ω] {U : Ultrafilter ℕ} {δ : ℕ} (c : ℕ → Ω) (u : ℕ → Fin δ → Ω)
    {c0 : Ω} (hc0 : c0 ≠ 0) (hc : Tendsto c (U : Filter ℕ) (𝓝 c0)) (G : Ω → Ω)
    (hG : ∀ s, Tendsto (fun t => c t * ∏ i, (u t i - s)) (U : Filter ℕ) (𝓝 (G s))) (i : Fin δ) :
    ∃ ρ, Tendsto (fun t => u t i) (U : Filter ℕ) (𝓝 ρ) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, δ = d + 1 := ⟨δ - 1, by have := i.pos; omega⟩
  set v : Fin (d + 2) → Ω := fun k => ((k : ℕ) : Ω) with hv
  have hvi : Set.InjOn v (Finset.univ : Finset (Fin (d + 2))) := by
    intro a _ b _ h; simp only [hv, Nat.cast_inj] at h; exact Fin.ext h
  set Qt : ℕ → Polynomial Ω := fun t => C (c t * (-1) ^ (d + 1)) * ∏ i, (X - C (u t i)) with hQtd
  have hmon : ∀ t, (∏ i, (X - C (u t i)) : Polynomial Ω).Monic := fun t =>
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdegp : ∀ t, (∏ i, (X - C (u t i)) : Polynomial Ω).natDegree = d + 1 := by
    intro t; rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have hdeg : ∀ t, (Qt t).natDegree ≤ d + 1 := fun t => (natDegree_C_mul_le _ _).trans (hdegp t).le
  have hev : ∀ t s, (Qt t).eval s = c t * ∏ i, (u t i - s) := by
    intro t s
    simp only [hQtd, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [mul_assoc]; congr 1
    rw [show ∏ i : Fin (d + 1), (u t i - s) = ∏ i : Fin (d + 1), ((-1) * (s - u t i)) from
      Finset.prod_congr rfl fun i _ => by ring, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hlt : ∀ t, (Qt t).degree < ((Finset.univ : Finset (Fin (d + 2))).card : WithBot ℕ) := by
    intro t
    rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le (hdeg t)).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  set Q := Lagrange.interpolate (Finset.univ : Finset (Fin (d + 2))) v (fun k => G (v k)) with hQd
  have hco : ∀ k, Tendsto (fun t => (Qt t).coeff k) (U : Filter ℕ) (𝓝 (Q.coeff k)) := by
    intro k
    have e : ∀ t, (Qt t).coeff k =
        ∑ j, (Qt t).eval (v j) * (Lagrange.basis (Finset.univ : Finset (Fin (d + 2))) v j).coeff k := by
      intro t
      conv_lhs => rw [Lagrange.eq_interpolate hvi (hlt t)]
      rw [Lagrange.interpolate_apply, finsetSum_coeff]
      simp [coeff_C_mul]
    simp only [e, hQd, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]
    refine tendsto_finsetSum _ fun j _ => ?_
    simp only [hev]
    exact (hG (v j)).mul tendsto_const_nhds
  have hQdeg : Q.natDegree ≤ d + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    exact tendsto_nhds_unique (hco N) (tendsto_const_nhds.congr fun t =>
      (coeff_eq_zero_of_natDegree_lt ((hdeg t).trans_lt (by exact_mod_cast hN))).symm)
  have hlead : Q.coeff (d + 1) ≠ 0 := by
    have h1 : ∀ t, (Qt t).coeff (d + 1) = c t * (-1) ^ (d + 1) := by
      intro t
      rw [hQtd]; simp only; rw [coeff_C_mul]
      have := (hmon t).coeff_natDegree
      rw [hdegp t] at this
      rw [this, mul_one]
    have h2 : Tendsto (fun t => (Qt t).coeff (d + 1)) (U : Filter ℕ) (𝓝 (c0 * (-1) ^ (d + 1))) := by
      simp only [h1]; exact hc.mul tendsto_const_nhds
    rw [tendsto_nhds_unique (hco (d + 1)) h2]
    exact mul_ne_zero hc0 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨ρ, -, hρ⟩ := lm_root_conv (Eventually.of_forall hdeg) hQdeg hco hlead (r := fun t => u t i)
    (Eventually.of_forall fun t => by rw [hev, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero])
  exact ⟨ρ, hρ⟩

end
end AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
