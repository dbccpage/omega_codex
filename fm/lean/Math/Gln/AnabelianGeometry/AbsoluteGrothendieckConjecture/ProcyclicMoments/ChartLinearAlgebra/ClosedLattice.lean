import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.NonEigenvectorLevel

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

lemma prim_decomp {h : ℕ} (z : Lat p (Fin h)) (hz : z ≠ 0) :
    ∃ (r : ℕ) (z₀ : Lat p (Fin h)), Prim p z₀ ∧ z = ((p : ℤ_[p]) ^ r) • z₀ := by
  have hne : ∃ i, z i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz (funext hc)
  obtain ⟨i0, -⟩ := hne
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) ⟨i0, Finset.mem_univ _⟩
  have hz1 : z i1 ≠ 0 := by
    intro h1
    apply hz
    funext i
    have := hi1 i (Finset.mem_univ _)
    rw [h1, norm_zero] at this
    exact norm_le_zero_iff.mp this
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (z i1).valuation := ⟨_, rfl⟩
  have hn1 : ‖z i1‖ = (p : ℝ) ^ (-(r : ℤ)) := by
    rw [hr]; exact PadicInt.norm_eq_zpow_neg_valuation hz1
  have hdiv : ∀ i, ∃ y : ℤ_[p], z i = (p : ℤ_[p]) ^ r * y := by
    intro i
    have : ‖z i‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := hn1 ▸ hi1 i (Finset.mem_univ _)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp this)
    exact ⟨y, by rw [← hy, mul_comm]⟩
  choose z₀ hz₀ using hdiv
  refine ⟨r, z₀, ⟨i1, ?_⟩, funext fun i => by rw [Pi.smul_apply, smul_eq_mul, hz₀ i]⟩
  have h2 := hn1
  rw [hz₀ i1, norm_mul, PadicInt.norm_p_pow] at h2
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(r : ℤ)) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  nlinarith [h2]

theorem closed_lat : NonEigenvectorSetOpen p := by
  intro h L
  have hpZ : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have : {z : Lat p (Fin h) | ¬ ∃ j : ℕ, Eig p (One p 2 L ^ (p ^ j)) z} =
      {z : Lat p (Fin h) | ¬ Eig p (One p 2 L) z} := by
    ext z
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hz he
      exact hz ⟨0, by simpa only [pow_zero, pow_one] using he⟩
    · rintro hz ⟨j, u, hu⟩
      by_cases h0 : z = 0
      · exact hz ⟨1, by rw [h0, map_zero, smul_zero]⟩
      obtain ⟨r, z₀, hz₀, rfl⟩ := prim_decomp p z h0
      have hne0 : ¬ Eig p (One p 2 L) z₀ := by
        rintro ⟨u', hu'⟩
        exact hz ⟨u', by rw [map_smul, hu', smul_comm]⟩
      obtain ⟨κ, hκ⟩ := exists_level_norm_annihilating_forms p h L z₀ hz₀ hne0
      have hc : z₀ ∈ cell p (κ + 1) z₀ := fun i => by
        rw [sub_self, norm_zero]; positivity
      apply ((hκ z₀ hc).2.2 j).1
      refine ⟨u, ?_⟩
      rw [map_smul, smul_comm u] at hu
      exact smul_right_injective _ (pow_ne_zero r hpZ) hu
  rw [this]
  exact open_ne p h L

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
