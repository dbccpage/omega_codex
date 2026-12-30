import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.FiniteRepresentatives

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem exists_components_normLe_of_holomorphicNormLe (hR : Rg β r) (hS : Sys β r Ξ) {f : PS m CC} {K : ℝ} (hK : 0 ≤ K) (hf : HLe β r f K) :
    ∃ g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC,
      f = ∑ a ∈ Fintype.piFinset Ξ, br β a * g a ∧ ∀ a, HasGaussNormLe r (g a) K := by
  classical
  have hr : ∀ i, 0 ≤ r i := fun i => (hR.gen i).1.le
  have hL := extendsPadicNorm_of_norm_prime_eq_inv hR.np
  obtain ⟨T, u, rfl, hu⟩ := hf
  choose π hπ _ using hS
  let ρ : (Fin (m + 1) → Fin h → ℤ_[p]) → Fin (m + 1) → Fin h → ℤ_[p] := fun a i => π i (a i)
  have hb : ∀ c, HasGaussNormLe r (∑ a ∈ T.filter (fun a => ρ a = c),
      ex (fun i => β i (a i) - β i (ρ a i)) * u a) K := fun c =>
    gaussLe_sum hr _ _ hK fun a ha => by
      simpa using gaussLe_mul hr (gaussLe_expSeries_one hL hr fun i => (hπ i (a i)).2) (hu a (Finset.mem_filter.mp ha).1)
  refine ⟨fun c => ∑ a ∈ T.filter (fun a => ρ a = c), ex (fun i => β i (a i) - β i (ρ a i)) * u a,
    ?_, hb⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Fintype.piFinset Ξ) (g := ρ)
    (fun a _ => Fintype.mem_piFinset.mpr fun i => (hπ i (a i)).1)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← mul_assoc, expSeries_mul_expSeries, ← (Finset.mem_filter.mp ha).2]
  congr 2
  funext i
  simp

theorem expConvergenceRadius_lt_of_representatives_ne (hR : Rg β r) (hS : Sys β r Ξ) (i : Fin (m + 1)) {ξ ξ' : Fin h → ℤ_[p]} (hξ : ξ ∈ Ξ i)
    (hξ' : ξ' ∈ Ξ i) (hne : ξ ≠ ξ') : expConvergenceRadius p < r i * ‖β i ξ - β i ξ'‖ := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  refine lt_of_le_of_ne (not_lt.mp fun hlt => hne ?_) ?_
  · exact (hS i ξ).unique ⟨hξ, by simp [hom]⟩ ⟨hξ', hlt⟩
  · intro he
    exact (hR.gen i).2.2 (ξ - ξ') (by rw [thickLeaf_beta_sub hR.add]; exact he.symm)

theorem components_eq_zero_of_sum_bracket_mul_eq_zero (hR : Rg β r) (hS : Sys β r Ξ) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC)
    (hg : ∀ a ∈ Fintype.piFinset Ξ, MvPowerSeries.IsRestricted r (g a))
    (h0 : ∑ a ∈ Fintype.piFinset Ξ, br β a * g a = 0) : ∀ a ∈ Fintype.piFinset Ξ, g a = 0 := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  refine eq_zero_of_sum_expSeries_mul_eq_zero (extendsPadicNorm_of_norm_prime_eq_inv hR.np) (fun i => (hR.gen i).1) (Fintype.piFinset Ξ) (fun a i => β i (a i)) g hg
    (fun i a ha b hb hne => expConvergenceRadius_lt_of_representatives_ne hR hS i (Fintype.mem_piFinset.mp ha i) (Fintype.mem_piFinset.mp hb i)
      fun he => hne (by simp only [he])) (fun a ha b hb he => ?_) h0
  funext i
  have e : β i (a i) = β i (b i) := congrFun he i
  exact (hS i (a i)).unique ⟨Fintype.mem_piFinset.mp ha i, by simp [hom]⟩
    ⟨Fintype.mem_piFinset.mp hb i, by simp [e, hom]⟩

theorem component_uniqueness_on_representatives (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.Uniq_Cut p := by
  intro CC _ _ _ _ _ m h β r hR
  have hr : ∀ i, 0 ≤ r i := fun i => (hR.gen i).1.le
  exact ⟨fun y κ h0 h1 hy => normLe_exp_and_exp_sub_one hR.np hr y κ h0 h1 hy, exists_p_pow_norm_lt_expConvergenceRadius hR, sys_exists hR,
    fun Ξ hS => ⟨fun g0 K hK hg => exists_components_normLe_of_holomorphicNormLe hR hS hK hg, fun g hg h0 => components_eq_zero_of_sum_bracket_mul_eq_zero hR hS g hg h0⟩⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
