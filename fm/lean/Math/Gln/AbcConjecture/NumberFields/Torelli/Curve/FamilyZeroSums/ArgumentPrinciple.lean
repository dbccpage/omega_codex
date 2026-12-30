import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli.ArgumentPrinciple
open Complex Set Filter Metric
open scoped Topology Real

theorem exists_multiset_zeros {φ : ℂ → ℂ} {c : ℂ} {r ε : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hφ : AnalyticOnNhd ℂ φ (ball c ε)) (hs : ∀ z ∈ sphere c r, φ z ≠ 0) :
    ∃ Z : Multiset ℂ, (∀ z ∈ Z, z ∈ ball c r) ∧
      (∀ z ∈ closedBall c r, analyticOrderAt φ z = (Z.count z : ℕ)) ∧
      ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c r) →
        (2 * π * I)⁻¹ * ∮ z in C(c, r), g z * (deriv φ z / φ z) = (Z.map g).sum := by
  classical
  have hball : closedBall c r ⊆ ball c ε := closedBall_subset_ball hrε
  obtain ⟨w, hw⟩ : (sphere c r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  have hwU : w ∈ ball c ε := hball (sphere_subset_closedBall hw)
  have hpre : IsPreconnected (ball c ε) := (convex_ball c ε).isPreconnected
  have hnz : ∀ z ∈ ball c ε, analyticOrderAt φ z ≠ ⊤ := by
    intro z hz htop
    have h0 := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz
      (analyticOrderAt_eq_top.1 htop)
    exact hs w hw (h0 hwU)
  have hcod : ∀ᶠ x in codiscreteWithin (closedBall c r), φ x ≠ 0 := by
    rcases hφ.eqOn_zero_or_eventually_ne_zero_of_preconnected hpre with h | h
    · exact absurd (h hwU) (hs w hw)
    · exact codiscreteWithin_mono hball h
  have hfin : (closedBall c r \ {x | φ x ≠ 0}).Finite :=
    (isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin hcod
  set T := hfin.toFinset
  have hT : ∀ z, z ∈ T ↔ z ∈ closedBall c r ∧ φ z = 0 := by
    intro z; simp [T]
  have hTb : ∀ z ∈ T, z ∈ ball c r := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hT z).1 hz
    rcases (mem_closedBall.1 h1).lt_or_eq with h | h
    · exact h
    · exact absurd h2 (hs z h)
  set n : ℂ → ℕ := fun z => analyticOrderNatAt φ z
  have hord : ∀ z ∈ closedBall c r, analyticOrderAt φ z = (n z : ℕ) := fun z hz =>
    (Nat.cast_analyticOrderNatAt (hnz z (hball hz))).symm
  refine ⟨∑ z ∈ T, Multiset.replicate (n z) z, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := Multiset.mem_sum.1 hz
    rw [Multiset.eq_of_mem_replicate hzt]
    exact hTb t ht
  · intro z hz
    rw [hord z hz, Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [Finset.sum_ite_eq' T z n]
    split_ifs with hzT
    · rfl
    · have h0 : φ z ≠ 0 := fun h0 => hzT ((hT z).2 ⟨hz, h0⟩)
      have : analyticOrderAt φ z = 0 := analyticOrderAt_eq_zero.2 (Or.inr h0)
      rw [← hord z hz] at *
      simpa using this
  · intro g hg
    have hmer : ∀ u ∈ T, MeromorphicAt (fun z => g z * (deriv φ z / φ z)) u := by
      intro u hu
      have hu' := ((hT u).1 hu).1
      have hφu := hφ u (hball hu')
      exact (hg u hu').meromorphicAt.mul (hφu.deriv.meromorphicAt.div hφu.meromorphicAt)
    have han : AnalyticOnNhd ℂ (fun z => g z * (deriv φ z / φ z)) (closedBall c r \ ↑T) := by
      intro z hz
      have h0 : φ z ≠ 0 := fun h0 => hz.2 ((hT z).2 ⟨hz.1, h0⟩)
      have hφz := hφ z (hball hz.1)
      exact (hg z hz.1).mul (hφz.deriv.div hφz h0)
    rw [circleIntegral_eq_sum_planeResidue hr T (fun u hu => hTb u hu) hmer han]
    have hres : ∀ u ∈ T, planeResidue (fun z => g z * (deriv φ z / φ z)) u = (n u : ℂ) * g u := by
      intro u hu
      have hu' := ((hT u).1 hu).1
      have hφu := hφ u (hball hu')
      have hm : meromorphicOrderAt φ u = ((n u : ℕ) : ℤ) := by
        rw [hφu.meromorphicOrderAt_eq, hord u hu']
        rfl
      rw [planeResidue_mul_logDeriv hφu.meromorphicAt hm (hg u hu')]
      push_cast
      ring
    rw [Finset.sum_congr rfl hres]
    have hmap := map_sum (Multiset.mapAddMonoidHom g) (fun z => Multiset.replicate (n z) z) T
    have hsum := map_sum Multiset.sumAddMonoidHom
      (fun z => Multiset.map g (Multiset.replicate (n z) z)) T
    simp only [Multiset.mapAddMonoidHom_apply, Multiset.coe_sumAddMonoidHom] at hmap hsum
    rw [hmap, hsum]
    simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

end AbcNumberFields.Torelli.ArgumentPrinciple
