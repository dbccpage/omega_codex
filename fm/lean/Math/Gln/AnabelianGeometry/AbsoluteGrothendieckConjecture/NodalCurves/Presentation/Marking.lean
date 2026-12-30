import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.FlowRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.VertexMultiplierUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mark_main : Mark_Cut p := by
  intro F _ _ _ _ _ _ g n α β x k G hP hM hS hC hN hPP
  choose Λ dd hΛ using exists_padicPower_conj_flagCusp hP hM G hS
  choose μ tt hμ using exists_padicPower_conj_leg hP hM G hS
  obtain ⟨m, hm1, hm2⟩ := ps_mk_units G hC hM.1 Λ μ (ps_flow_rel hM G hS hPP Λ dd hΛ μ tt hμ)
  choose y' hy' using fun b : GraphFlag k n => exists_padicPower hP (G.y b) ((Λ b * m (G.vx b) : ℤ_[p]ˣ) : ℤ_[p])
  have hyD : ∀ b, y' b ∈ G.D (G.vx b) := fun b =>
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy b)) (hS.1 _).1 (power_mem_aux (hy' b))
  have key : ∀ (w : Fin (G.r + 1)) (b : {b : GraphFlag k n // G.vx b = w}), ∃ d ∈ G.D w,
      IsPadicPower₄ p (y' b.1) ((m w)⁻¹ : ℤ_[p]ˣ) (d⁻¹ * G.z w ((G.ev w).symm b) * d) := by
    rintro w ⟨b, rfl⟩
    refine ⟨dd b, (hΛ b).1, ?_⟩
    have h := padicPower_trans (padicPower_symm (hy' b)) (hΛ b).2
    rw [← Units.val_mul, mul_inv_rev, inv_mul_cancel_right] at h
    exact h
  refine ⟨{ G with y := y', hy := hyD }, ⟨fun v => ⟨(hS.1 v).1, (hS.1 v).2.1, fun j => ?_⟩, fun e => ?_,
    fun j => ?_⟩, hC, hN, ⟨⟨fun v => (m v)⁻¹, fun v j => ?_⟩, fun j => ?_⟩, fun e => cyc_eq_of_padicPower_unit (hy' _)⟩
  · obtain ⟨d, hd, h⟩ := (hS.1 v).2.2 j
    exact ⟨d, hd, h.trans (cyc_eq_of_padicPower_unit (padicPower_conj d (hy' _))).symm⟩
  · have h1 := padicPower_conj (G.t e) (hy' (Sum.inl (e, false)))
    have h2 := padicPower_inv_inv (hy' (Sum.inl (e, true)))
    rw [eq_inv_of_mul_eq_one_left (hS.2.1 e)] at h1
    have h3 : Λ (Sum.inl (e, false)) * m (G.vx (Sum.inl (e, false))) =
      Λ (Sum.inl (e, true)) * m (G.vx (Sum.inl (e, true))) := hm2 e
    rw [h3] at h1
    show G.t e * y' (Sum.inl (e, false)) * (G.t e)⁻¹ * y' (Sum.inl (e, true)) = 1
    rw [padicPower_unique h1 h2, inv_mul_cancel]
  · obtain ⟨t, ht⟩ := hS.2.2 j
    exact ⟨t, (cyc_eq_of_padicPower_unit (hy' _)).trans ht⟩
  · have h := key v (G.ev v j)
    rw [Equiv.symm_apply_apply] at h
    exact h
  · have h := hy' (Sum.inr j)
    rw [← hm1 j] at h
    show IsConj (y' (Sum.inr j)) (x j)
    rw [padicPower_unique h (hμ j)]
    exact (isConj_iff.2 ⟨tt j, rfl⟩).symm

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
