import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

theorem generation_expConvergenceRadius_pos (p : ℕ) [Fact p.Prime] : 0 < expConvergenceRadius p := by
  unfold expConvergenceRadius
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {p h : ℕ} [Fact p.Prime]

theorem lin_apply_sub {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hL : Lin io β)
    (a b : Fin h → ℤ_[p]) : β (a - b) = β a - β b := by
  rw [hL (a - b), hL a, hL b, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [map_sub, sub_mul]

theorem lin_apply_zero {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hL : Lin io β) : β 0 = 0 := by
  simpa using lin_apply_sub hL 0 0

theorem exists_exp_expansion_of_holR [IsUltrametricDist CC] {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} {n : ℕ}
    {ξ : Fin n → Fin h → ℤ_[p]} (hes : ∀ y : CC, r * ‖y‖ < expConvergenceRadius p → Conv r (es y)) (hr : 0 < r)
    (hS : Sys β r ξ) (f : PowerSeries CC) (hf : IsHolomorphicOverRadius β r f) :
    ∃ g : Fin n → PowerSeries CC, (∀ i, Conv r (g i)) ∧ f = ∑ i, es (β (ξ i)) * g i := by
  obtain ⟨T, g, hfT, hg⟩ := hf
  choose c hc using hS.1
  refine ⟨fun i => ∑ a ∈ T.filter (fun a => c a = i), es (β a - β (ξ i)) * g a, fun i => ?_, ?_⟩
  · refine conv_sum hr.le _ _ fun a ha => conv_mul hr.le ?_ (hg a (Finset.mem_filter.1 ha).1)
    have := (Finset.mem_filter.1 ha).2
    subst this
    exact hes _ (hc a)
  · rw [hfT, ← Finset.sum_fiberwise T c]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_assoc, ← expSeries_add₅, add_sub_cancel]
end

theorem gen_main (p : ℕ) [Fact p.Prime] : GenerationReduction p := by
  intro hF hI CC _ _ _ _ _ io h β hio hL
  obtain ⟨hR, hΞ⟩ := hI CC io h β hio hL
  obtain ⟨-, -, -, hes, -⟩ := hF CC io h β hio hL
  refine ⟨fun r0 => ?_, fun r n ξ hr hS f hf => exists_exp_expansion_of_holR (fun y hy => hes r y hr hy) hr hS f hf⟩
  obtain ⟨r, hr0, hr, ht, hne⟩ := hR r0
  obtain ⟨Ξ, -, hu, -⟩ := hΞ r hr ht hne
  refine ⟨r, hr0, hr, ht, Ξ.card, fun i => (Ξ.equivFin.symm i : Fin h → ℤ_[p]), ?_, ?_⟩
  · intro a
    obtain ⟨x, ⟨hx, hlt⟩, -⟩ := hu a
    refine ⟨Ξ.equivFin ⟨x, hx⟩, ?_⟩
    simpa [lin_apply_sub hL] using hlt
  · intro i j hij
    by_contra hcon
    have hlt : r * ‖β (Ξ.equivFin.symm i : Fin h → ℤ_[p]) - β (Ξ.equivFin.symm j)‖ < expConvergenceRadius p := by
      refine lt_of_le_of_ne (not_lt.1 hcon) ?_
      rw [← lin_apply_sub hL]
      exact hne _
    obtain ⟨x, -, hx⟩ := hu (Ξ.equivFin.symm i)
    have h1 := hx _ ⟨(Ξ.equivFin.symm i).2, by simpa [lin_apply_zero hL] using generation_expConvergenceRadius_pos p⟩
    have h2 := hx _ ⟨(Ξ.equivFin.symm j).2, by rw [lin_apply_sub hL]; exact hlt⟩
    exact hij (Ξ.equivFin.symm.injective (Subtype.ext (h1.trans h2.symm)))

end
end AbsoluteGrothendieck.W72.Mult
