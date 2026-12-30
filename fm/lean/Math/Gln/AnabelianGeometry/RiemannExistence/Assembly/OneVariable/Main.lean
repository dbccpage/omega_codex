import Gln.AnabelianGeometry.RiemannExistence.OneVariableStatement
import Gln.AnabelianGeometry.RiemannExistence.Assembly.OneVariable.Construction

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Filter Topology Set Polynomial
open scoped Classical

theorem one_variable_case_holds : P8P := by
  intro S Y _ p hc Z c
  obtain ⟨f, hf, hfZ, L, hLc, hLS, δ, hδ0, hδL, B, M, hB⟩ := WirtingerWeakHolomorphy.exists_function_on_cover_polynomial_growth hc Z c
  have hS := hc.fin
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℂ, k0 ∉ S := hS.infinite_compl.nonempty
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (hc.fib ⟨k0, hk0⟩).toFinset.card := ⟨_, rfl⟩
  have hcard : ∀ x : Base S, (hc.fib x).toFinset.card = d := fun x => by
    rw [hd]; exact WirtingerWeakHolomorphy.card_fib_const hc ⟨k0, hk0⟩ x
  refine ⟨f, continuousOn_univ.1 hf.2.1, hfZ, ?_⟩
  have key : ∀ j : ℕ, ∃ P : ℂ[X], ∀ (z : ℂ) (h : z ∉ S),
      ((hc.fib ⟨z, h⟩).toFinset.val.map (fun y => X - C (f y))).prod.coeff j = P.eval z := by
    intro j
    obtain ⟨cj, hcj⟩ : ∃ cj : ℂ → ℂ, cj = fun z : ℂ => if h : z ∈ S then 0 else
        ((hc.fib ⟨z, h⟩).toFinset.val.map (fun y => X - C (f y))).prod.coeff j := ⟨_, rfl⟩
    have hdiff : DifferentiableOn ℂ cj Sᶜ := by rw [hcj]; exact charpoly_hol hc f hf j
    have hB' : 0 ≤ max B 0 := le_max_right _ _
    have hoff : ∀ z (h : z ∉ S), z ∉ L →
        ‖cj z‖ ≤ (1 + max B 0) ^ d * (1 + ‖z‖) ^ (M * d) := by
      intro z h hzL
      have hX : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      have hXM : 1 ≤ (1 + ‖z‖) ^ M := one_le_pow₀ hX
      have hval : cj z = (((hc.fib ⟨z, h⟩).toFinset.val.map f).map
          (fun a => X - C a)).prod.coeff j := by
        rw [hcj, Multiset.map_map]
        simp only [dif_neg h]
        rfl
      have hm : ∀ a ∈ (hc.fib ⟨z, h⟩).toFinset.val.map f, ‖a‖ ≤ max B 0 * (1 + ‖z‖) ^ M := by
        intro a ha
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
        have hpy : p y = ⟨z, h⟩ := by
          have := (hc.fib ⟨z, h⟩).mem_toFinset.1 hy
          exact this
        have hpz : ((p y : Base S) : ℂ) = z := by rw [hpy]
        have := hB y (by rw [hpz]; exact hzL)
        rw [hpz] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have hcb := WirtingerWeakHolomorphy.coeff_bound (max B 0 * (1 + ‖z‖) ^ M) (by positivity) _ hm j
      rw [Multiset.card_map, Finset.card_val, hcard] at hcb
      rw [hval]
      refine hcb.trans ?_
      calc (1 + max B 0 * (1 + ‖z‖) ^ M) ^ d ≤ ((1 + max B 0) * (1 + ‖z‖) ^ M) ^ d := by
            refine pow_le_pow_left₀ (by positivity) ?_ d
            nlinarith
        _ = (1 + max B 0) ^ d * (1 + ‖z‖) ^ (M * d) := by rw [mul_pow, ← pow_mul]
    obtain ⟨BL, hBL⟩ := hLc.exists_bound_of_continuousOn (hdiff.continuousOn.mono fun z hz => hLS z hz)
    have hCf0 : 0 ≤ max BL 0 + (1 + max B 0) ^ d := by positivity
    have hg : ∀ z ∉ S, ‖cj z‖ ≤ (max BL 0 + (1 + max B 0) ^ d) * (1 + ‖z‖) ^ (M * d) := by
      intro z h
      have hX : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      by_cases hzL : z ∈ L
      · calc ‖cj z‖ ≤ max BL 0 + (1 + max B 0) ^ d := by
              have := hBL z hzL
              have h2 : 0 ≤ (1 + max B 0) ^ d := by positivity
              linarith [le_max_left BL 0]
          _ ≤ _ := le_mul_of_one_le_right hCf0 (one_le_pow₀ hX)
      · exact (hoff z h hzL).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (le_max_right _ _)) (by positivity))
    have hb : ∀ s ∈ S, ∃ ε > 0, ∃ B : ℝ, ∀ z ∈ ball s ε \ S, ‖cj z‖ ≤ B := by
      intro s _
      refine ⟨δ, hδ0, (max BL 0 + (1 + max B 0) ^ d) * (1 + ‖s‖ + δ) ^ (M * d), fun z hz => ?_⟩
      have hzs : ‖z - s‖ < δ := by have := hz.1; rwa [mem_ball, dist_eq_norm] at this
      have hz1 : 1 + ‖z‖ ≤ 1 + ‖s‖ + δ := by linarith [norm_le_insert' z s]
      exact (hg z hz.2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hz1 _) hCf0)
    obtain ⟨P, hP⟩ := eq_poly S hS cj hdiff hb (M * d) _ hg
    refine ⟨P, fun z h => ?_⟩
    have := hP z h
    rw [hcj] at this
    simp only [dif_neg h] at this
    exact this
  choose a ha using key
  exact ⟨a, fun w j => ha j w w.2⟩

end NonPolarizableAndCovers

end
