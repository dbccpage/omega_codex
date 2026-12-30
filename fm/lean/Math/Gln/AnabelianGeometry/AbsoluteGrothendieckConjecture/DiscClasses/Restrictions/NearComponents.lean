import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement

namespace AbsoluteGrothendieck.DiscClassDeformation.NearComponentRestrictions
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

omit [IsUltrametricDist CC] [CharZero CC] in
theorem on_sum_ext (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) [DecidableEq (Fin (m + 1) → Fin h → ℤ_[p])]
    {T T' : Finset (Fin (m + 1) → Fin h → ℤ_[p])} (hT : T ⊆ T') (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) :
    ∑ a ∈ T', br β a * (if a ∈ T then g a else 0) = ∑ a ∈ T, br β a * g a := by
  rw [← Finset.sum_subset hT fun a _ ha => by rw [if_neg ha, mul_zero]]
  exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]

omit [CharZero CC] in
theorem on_Cl_add (hr : ∀ i, 0 ≤ r i) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) {f0 f1 g0 g1 : PS m CC}
    (hf : HasNearComponents β β1 r K ε f0 f1) (hg : HasNearComponents β β1 r K ε g0 g1) : HasNearComponents β β1 r K ε (f0 + g0) (f1 + g1) := by
  classical
  obtain ⟨T, u, u', rfl, rfl, hu⟩ := hf
  obtain ⟨T', v, v', rfl, rfl, hv⟩ := hg
  refine ⟨T ∪ T', fun a => (if a ∈ T then u a else 0) + (if a ∈ T' then v a else 0),
    fun a => (if a ∈ T then u' a else 0) + (if a ∈ T' then v' a else 0), ?_, ?_, fun a _ => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib]
    rw [on_sum_ext β Finset.subset_union_left, on_sum_ext β Finset.subset_union_right]
  · simp only [mul_add, Finset.sum_add_distrib]
    rw [on_sum_ext β1 Finset.subset_union_left, on_sum_ext β1 Finset.subset_union_right]
  · have h1 : HasGaussNormLe r (if a ∈ T then u a else 0) K ∧
        HasGaussNormLe r ((if a ∈ T then u' a else 0) - (if a ∈ T then u a else 0)) ε := by
      split_ifs with ha
      · exact hu a ha
      · exact ⟨gaussLe_zero r hK, by rw [sub_zero]; exact gaussLe_zero r hε⟩
    have h2 : HasGaussNormLe r (if a ∈ T' then v a else 0) K ∧
        HasGaussNormLe r ((if a ∈ T' then v' a else 0) - (if a ∈ T' then v a else 0)) ε := by
      split_ifs with ha
      · exact hv a ha
      · exact ⟨gaussLe_zero r hK, by rw [sub_zero]; exact gaussLe_zero r hε⟩
    refine ⟨by simpa only [max_self] using gaussLe_add hr h1.1 h2.1, ?_⟩
    have := gaussLe_add hr h1.2 h2.2
    rw [max_self] at this
    rwa [add_sub_add_comm]

omit [CharZero CC] in
theorem on_Cl_small (hr : ∀ i, 0 ≤ r i) {K ε : ℝ} (hε : 0 ≤ ε) (hK : ε ≤ K) {f0 f1 : PS m CC}
    (h0 : HLe β r f0 ε) (h1 : HLe β1 r f1 ε) : HasNearComponents β β1 r K ε f0 f1 := by
  have a0 : HasNearComponents β β1 r K ε f0 0 := by
    obtain ⟨T, u, rfl, hu⟩ := h0
    exact ⟨T, u, fun _ => 0, rfl, by simp, fun a ha =>
      ⟨gaussLe_mono (hu a ha) hK, by rw [zero_sub]; exact gaussLe_neg (hu a ha)⟩⟩
  have a1 : HasNearComponents β β1 r K ε 0 f1 := by
    obtain ⟨T, u, rfl, hu⟩ := h1
    exact ⟨T, fun _ => 0, u, by simp, rfl, fun a ha =>
      ⟨gaussLe_zero r (hε.trans hK), by rw [sub_zero]; exact hu a ha⟩⟩
  simpa using on_Cl_add hr (hε.trans hK) hε a0 a1

theorem on_Cl_pol (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (h1 : ∀ i a b, β1 i (a + b) = β1 i a + β1 i b)
    {ι : Type} [Fintype ι] (a : ι → Fin (m + 1) → Fin h → ℤ_[p]) (c : ι → CC) {K ε Q : ℝ} (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hβ : ∀ i b, r i * ‖β1 i b - β i b‖ ≤ Q * expConvergenceRadius p)
    (hc : ∀ x, Q * ‖c x‖ ≤ ε) (hf : HLe β r (∑ x, br β (a x) * MvPowerSeries.C (c x)) K) :
    HasNearComponents β β1 r K ε (∑ x, br β (a x) * MvPowerSeries.C (c x)) (∑ x, br β1 (a x) * MvPowerSeries.C (c x)) := by
  classical
  have hr := Set_nn S
  choose π hπ _ using S.rep
  let ρ : ι → Fin (m + 1) → Fin h → ℤ_[p] := fun x i => π i (a x i)
  let G : (Fin (m + 1) → (Fin h → ℤ_[p]) → CC) → (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC := fun γ q =>
    ∑ x ∈ Finset.univ.filter (fun x => ρ x = q), ex (fun i => γ i (a x i - ρ x i)) * MvPowerSeries.C (c x)
  have e : ∀ γ : Fin (m + 1) → (Fin h → ℤ_[p]) → CC, (∀ i a b, γ i (a + b) = γ i a + γ i b) →
      ∑ x, br γ (a x) * MvPowerSeries.C (c x) = ∑ q ∈ Fintype.piFinset Ξ, br γ q * G γ q := fun γ hγ => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Fintype.piFinset Ξ) (g := ρ)
      (fun x _ => Fintype.mem_piFinset.mpr fun i => (hπ i (a x i)).1)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.mem_filter.mp hx).2, ← mul_assoc, br, br, expSeries_mul_expSeries]
    congr 2
    funext i
    simp [thickLeaf_beta_sub hγ]
  have hx0 : ∀ x, HasGaussNormLe r (ex (fun i => β i (a x i - ρ x i)) : PS m CC) 1 := fun x =>
    gaussLe_expSeries_one (extendsPadicNorm_of_thickLeaf S) hr fun i => (hπ i (a x i)).2
  have hcmp : isComponentDecomposition β r Ξ (∑ x, br β (a x) * MvPowerSeries.C (c x)) (G β) :=
    ⟨e β (Set_add S), fun q _ => (MvPowerSeries.IsRestricted.subring r).sum_mem
      fun x _ => (gaussLe_mul hr (hx0 x) (gaussLe_C _)).1⟩
  refine ⟨Fintype.piFinset Ξ, G β, G β1, e β (Set_add S), e β1 h1, fun q hq =>
    ⟨(HLe_iff S hG hcmp hK).mp hf q hq, ?_⟩⟩
  rw [← Finset.sum_sub_distrib]
  refine gaussLe_sum hr _ _ hε fun x _ => ?_
  have h2 := gaussLe_mul hr (gaussLe_mul hr (hx0 x) (Le_ex_sub_one (extendsPadicNorm_of_thickLeaf S) hr
    (y := fun i => β1 i (a x i - ρ x i) - β i (a x i - ρ x i)) hQ0 hQ1 fun i => hβ i _)) (gaussLe_C (c x))
  rw [mul_sub, expSeries_mul_expSeries, mul_one, one_mul, sub_mul] at h2
  have e2 : ((fun i => β i (a x i - ρ x i)) + fun i => β1 i (a x i - ρ x i) - β i (a x i - ρ x i)) =
      fun i => β1 i (a x i - ρ x i) := funext fun i => by simp
  rw [e2] at h2
  exact gaussLe_mono h2 (hc x)
end
end AbsoluteGrothendieck.DiscClassDeformation.NearComponentRestrictions
