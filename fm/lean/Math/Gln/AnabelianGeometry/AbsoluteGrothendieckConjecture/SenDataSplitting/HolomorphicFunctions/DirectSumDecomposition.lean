import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.GenericRadii

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}

theorem exists_rep_of_holR (hL : extendsPadicNorm CC p) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {r : ℝ} (hr : 0 < r) {Ξ : Finset (Fin h → ℤ_[p])}
    (hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p) (f : PowerSeries CC) (hf : IsHolomorphicOverRadius β r f) :
    ∃ g, Rep β r f Ξ g := by
  classical
  obtain ⟨T, g, hfe, hg⟩ := hf
  have hl := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear hβ
  let φ : (Fin h → ℤ_[p]) → (Fin h → ℤ_[p]) := fun a => Classical.choose (hΞ a).exists
  have hφ : ∀ a, φ a ∈ Ξ ∧ r * ‖β (a - φ a)‖ < expConvergenceRadius p := fun a => Classical.choose_spec (hΞ a).exists
  let G : (Fin h → ℤ_[p]) → PowerSeries CC := fun ξ =>
    ∑ a ∈ T.filter (fun a => φ a = ξ), es (β (a - ξ)) * g a
  have hes : ∀ a ξ : Fin h → ℤ_[p], es (β ξ) * es (β (a - ξ)) = es (β a) := by
    intro a ξ
    rw [← expSeries_add₅, ← hl.2.1, add_sub_cancel]
  refine ⟨G, ?_, fun ξ _ => ?_⟩
  · rw [hfe]
    simp only [G, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (fun a _ => (hφ a).1)]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, hes]
  · refine fn_conv_sum hr.le _ _ fun a ha => ?_
    have ha' := Finset.mem_filter.mp ha
    have hs := (hφ a).2
    rw [ha'.2] at hs
    exact fn_conv_mul hr.le (conv_es_of_extendsPadicNorm hL hr.le hs) (hg a ha'.1)

theorem fn_uniq (hL : extendsPadicNorm CC p) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {r : ℝ} (hr : 0 < r) (hrω : ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p) {Ξ : Finset (Fin h → ℤ_[p])}
    (hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p) (g : (Fin h → ℤ_[p]) → PowerSeries CC)
    (hg : Rep β r 0 Ξ g) : ∀ a ∈ Ξ, g a = 0 := by
  classical
  have hl := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear hβ
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  refine fn_indep hL hr Ξ.card Ξ le_rfl β g hg.2 (fun i hi j hj hij => ?_) hg.1.symm
  have hsub : β i - β j = β (i - j) := by rw [sub_eq_add_neg, sub_eq_add_neg i j, hl.2.1, hl.2.2.1]
  rw [hsub]
  refine lt_of_le_of_ne (not_lt.mp fun hlt => hij ?_) (hrω _).symm
  have h1 : r * ‖β (i - i)‖ < expConvergenceRadius p := by rw [sub_self, hl.1, norm_zero, mul_zero]; exact hom
  exact (hΞ i).unique ⟨hi, h1⟩ ⟨hj, hlt⟩

theorem fn_divX (hL : extendsPadicNorm CC p) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {r : ℝ} (hr : 0 < r) (hrω : ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p) {Ξ : Finset (Fin h → ℤ_[p])}
    (hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p) (f : PowerSeries CC)
    (g : (Fin h → ℤ_[p]) → PowerSeries CC) (hg : Rep β r f Ξ g) :
    (∃ f', IsHolomorphicOverRadius β r f' ∧ f = PowerSeries.X * f') ↔ ∀ a ∈ Ξ, PowerSeries.constantCoeff (g a) = 0 := by
  classical
  constructor
  · rintro ⟨f', hf', rfl⟩
    obtain ⟨g', hg'⟩ := exists_rep_of_holR hL hβ hr hΞ f' hf'
    have h0 : Rep β r 0 Ξ (fun a => g a - PowerSeries.X * g' a) := by
      refine ⟨?_, fun a ha => fn_conv_sub hr.le (hg.2 a ha) (fn_conv_mul hr.le fn_conv_X (hg'.2 a ha))⟩
      have e1 := hg.1
      rw [hg'.1, Finset.mul_sum] at e1
      simp only [mul_sub, Finset.sum_sub_distrib, ← e1]
      rw [eq_comm, sub_eq_zero]
      exact Finset.sum_congr rfl fun a _ => by ring
    intro a ha
    have := fn_uniq hL hβ hr hrω hΞ _ h0 a ha
    rw [sub_eq_zero.mp this, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  · intro hc
    have hdv : ∀ a, ∃ u, a ∈ Ξ → g a = PowerSeries.X * u := by
      intro a
      by_cases ha : a ∈ Ξ
      · obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr (hc a ha)
        exact ⟨u, fun _ => hu⟩
      · exact ⟨0, fun h' => absurd h' ha⟩
    choose u hu using hdv
    refine ⟨∑ a ∈ Ξ, es (β a) * u a, ⟨Ξ, u, rfl, fun a ha => ?_⟩, ?_⟩
    · exact fn_conv_divX hr (by rw [← hu a ha]; exact hg.2 a ha)
    · rw [hg.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha => by rw [hu a ha]; ring

theorem fn_ind : IndependenceStatement p := by
  intro CC _ _ _ _ _ io h β hio hβ
  have hL := fn_padic io hio
  refine ⟨fn_radius hio hβ, fun r hr _ hrω => ?_⟩
  obtain ⟨Ξ, h0, hΞ⟩ := fn_Xi hio hβ hr
  exact ⟨Ξ, h0, hΞ, exists_rep_of_holR hL hβ hr hΞ, fn_uniq hL hβ hr hrω hΞ, fn_divX hL hβ hr hrω hΞ⟩
end
end AbsoluteGrothendieck.W71.Fn
