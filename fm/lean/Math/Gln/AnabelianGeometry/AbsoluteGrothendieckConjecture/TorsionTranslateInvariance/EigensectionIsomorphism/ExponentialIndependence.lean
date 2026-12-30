import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.LinearBounds

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h h' : ℕ}

theorem exists_rep_reindex_constantCoeff {β : (Fin h → ℤ_[p]) → CC} {β0 : (Fin h' → ℤ_[p]) → CC} {r : ℝ} (hr : 0 ≤ r)
    {f : PowerSeries CC} {T : Finset (Fin h' → ℤ_[p])} {g : (Fin h' → ℤ_[p]) → PowerSeries CC}
    (hR : Rep β0 r f T g) (φ : (Fin h' → ℤ_[p]) → Fin h → ℤ_[p]) (hφ : ∀ a, β0 a = β (φ a)) :
    ∃ T' g', Rep β r f T' g' ∧ (∀ b ∈ T', ∃ a ∈ T, b = φ a) ∧
      ∀ F : (Fin h → ℤ_[p]) → CC, ∑ b ∈ T', F b * PowerSeries.constantCoeff (g' b) =
        ∑ a ∈ T, F (φ a) * PowerSeries.constantCoeff (g a) := by
  classical
  refine ⟨T.image φ, fun b => ∑ a ∈ T with φ a = b, g a,
    ⟨?_, fun b _ => conv_sum hr _ _ fun a ha => hR.2 a (Finset.mem_filter.1 ha).1⟩, fun b hb => ?_, fun F => ?_⟩
  · rw [hR.1, ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := T.image φ)
      (fun a ha => Finset.mem_image_of_mem φ ha)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hφ a, (Finset.mem_filter.1 ha).2]
  · obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, e.symm⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := T.image φ)
      (fun a ha => Finset.mem_image_of_mem φ ha)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]

theorem exists_exp_expansion_near {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} (hr : 0 < r)
    (hconv : ∀ y : CC, r * ‖y‖ < expConvergenceRadius p → Conv r (es y))
    {n : ℕ} {ζ : Fin n → Fin h → ℤ_[p]} (hS : ∀ a, ∃ i, r * ‖β a - β (ζ i)‖ < expConvergenceRadius p)
    {f : PowerSeries CC} {T : Finset (Fin h → ℤ_[p])} {g : (Fin h → ℤ_[p]) → PowerSeries CC}
    (hR : Rep β r f T g) :
    ∃ H : Fin n → PowerSeries CC, (∀ j, Conv r (H j)) ∧ f = ∑ j, es (β (ζ j)) * H j ∧
      ∀ j, H j ≠ 0 → ∃ a ∈ T, r * ‖β a - β (ζ j)‖ < expConvergenceRadius p := by
  classical
  choose J hJ using hS
  refine ⟨fun j => ∑ a ∈ T with J a = j, es (β a - β (ζ j)) * g a, fun j => ?_, ?_, fun j hj => ?_⟩
  · refine conv_sum hr.le _ _ fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    refine conv_mul hr.le (hconv _ ?_) (hR.2 a ha1)
    rw [← ha2]; exact hJ a
  · rw [hR.1, ← Finset.sum_fiberwise T J]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← expSeries_add₅]
    congr 2
    ring
  · by_contra hne
    push Not at hne
    apply hj
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    exact absurd (ha2 ▸ hJ a) (not_lt.2 (hne a ha1))

theorem holR_sum {β : (Fin h → ℤ_[p]) → CC} {r : ℝ}
    (hadd : ∀ f g, IsHolomorphicOverRadius β r f → IsHolomorphicOverRadius β r g → IsHolomorphicOverRadius β r (f + g)) {ι : Type*} (s : Finset ι)
    (u : ι → PowerSeries CC) (hu : ∀ i ∈ s, IsHolomorphicOverRadius β r (u i)) : IsHolomorphicOverRadius β r (∑ i ∈ s, u i) :=
  Finset.sum_induction u (IsHolomorphicOverRadius β r) hadd ⟨∅, fun _ => 0, by simp, by simp⟩ hu

theorem holR_es_mul_of_conv {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} (a : Fin h → ℤ_[p]) {g : PowerSeries CC}
    (hg : Conv r g) : IsHolomorphicOverRadius β r (es (β a) * g) :=
  ⟨{a}, fun _ => g, by simp, fun _ _ => hg⟩

theorem exp_independent_of_separated {r : ℝ}
    (hF : ∀ (n : ℕ) (y : Fin n → CC) (g : Fin n → PowerSeries CC), (∀ i, Conv r (g i)) →
      (∀ i j, i ≠ j → expConvergenceRadius p < r * ‖y i - y j‖) → ∑ i, es (y i) * g i = 0 → g = 0)
    {κ : Type*} [Fintype κ] (y : κ → CC) (g : κ → PowerSeries CC) (hg : ∀ i, Conv r (g i))
    (hy : ∀ i j, i ≠ j → expConvergenceRadius p < r * ‖y i - y j‖) (hs : ∑ i, es (y i) * g i = 0) : g = 0 := by
  classical
  let e := Fintype.equivFin κ
  have h0 := hF (Fintype.card κ) (y ∘ e.symm) (g ∘ e.symm) (fun i => hg _)
    (fun i j hij => hy _ _ (fun hh => hij (e.symm.injective hh)))
    (by rw [← hs]; exact e.symm.sum_comp (fun i => es (y i) * g i))
  funext i
  have h1 := congrFun h0 (e i)
  simpa using h1

end
end AbsoluteGrothendieck.W72.Iso
