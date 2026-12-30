import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.SingleContraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.EdgeGroupsMaximal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.Marking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.Presentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.UniversalProperty

namespace AbsoluteGrothendieck.LevelTreeComparison.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem exists_contraction_of_bivalent_vertices₂ (hg : 3 ≤ 2 * g + n) (k : ℕ) : ∀ G : CuspidalGraphOfGroups F k n, IsStructureWithBivalentVertices p G x → G.Conn p →
    ∑ v : Fin (G.r + 1), (2 * G.gv v + G.nv v) + 2 = 2 * g + n + 2 * (G.r + 1) →
    ∃ (k' : ℕ) (G' : CuspidalGraphOfGroups F k' n) (φ : Fin (G'.r + 1) → Fin (G.r + 1)), IsGraphContraction p G G' φ ∧ G'.Str p x ∧ G'.Conn p ∧
      G'.Cnt g := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  intro G hS hC hN
  by_cases h : ∃ w, Mid G w
  · obtain ⟨w, hw⟩ := h
    obtain ⟨k1, G1, φ, hk, h1, h2, h3, h4⟩ := exists_single_bivalent_contraction hg hS hC hN hw
    obtain ⟨k2, G2, ψ, h5, h6⟩ := ih k1 (by omega) G1 h2 h3 h4
    exact ⟨k2, G2, φ ∘ ψ, isGraphContraction_trans p h1 h5, h6⟩
  refine ⟨k, G, id, isGraphContraction_refl p G, ⟨fun v => ⟨(hS.1 v).1, (hS.1 v).2.resolve_right fun h' => h ⟨v, h'⟩⟩, hS.2⟩,
    hC, ?_⟩
  rw [Finset.sum_add_distrib, sum_nv_eq_two_mul_add, ← Finset.mul_sum] at hN
  unfold CuspidalGraphOfGroups.Cnt
  omega

theorem exists_flag_generators_structure {k : ℕ} (G : CuspidalGraphOfGroups F k n) (hP : ProP p F) (hM : MarkSys p α β x) (hS : G.Str p x) (hC : G.Conn p)
    (hPP : G.IsProPPresentation p) : ∃ (y' : GraphFlag k n → F) (hy : ∀ b, y' b ∈ G.D (G.vx b)), (∀ b, Cyc (y' b) = Cyc (G.y b)) ∧
      CuspidalGraphOfGroups.Str p { G with y := y', hy := hy } x ∧ CuspidalGraphOfGroups.IsMarkedGraph p { G with y := y', hy := hy } x := by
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
  refine ⟨y', hyD, fun b => cyc_eq_of_padicPower_unit (hy' b), ⟨fun v => ⟨(hS.1 v).1, (hS.1 v).2.1, fun j => ?_⟩, fun e => ?_,
    fun j => ?_⟩, ⟨fun v => (m v)⁻¹, fun v j => ?_⟩, fun j => ?_⟩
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

variable (p) in
theorem good_of_bivalent_contraction : Good_Cut p := by
  intro hp F _ _ _ _ _ _ g n α β x k G hP hM hS hC hN
  obtain ⟨k', G1, φ, ⟨h1, h2, h3, h4, h5⟩, hS1, hC1, hN1⟩ := exists_contraction_of_bivalent_vertices₂ hM.2.1 k G hS hC hN
  obtain ⟨y', hy, hc, hS2, hK⟩ := exists_flag_generators_structure G1 hP hM hS1 hC1
    (lim_main p F k' n G1 (pres_main F g n α β x k' G1 hP hM hS1 hC1 hN1))
  have hR := pres_main F g n α β x k' _ hP hM hS2 hC1 hN1
  have hCl := edge_classes_of_presentation hp hP hS2 hC1 hR
  refine ⟨k', { G1 with y := y', hy := hy }, φ, ⟨hS2, hCl, hC1, hN1, hR, hK⟩,
    rig_main p hp F g n α β x k' _ hP hM hS2 hCl hC1 hR, h1, h2, fun w => (h3 w).trans
      ⟨fun ⟨v, a, _⟩ => ⟨v, a⟩, fun ⟨v, a⟩ => ⟨v, a, (hS1.1 v).2⟩⟩, fun b' => ?_, fun b => ?_⟩
  · obtain ⟨b, a1, a2⟩ := h4 b'
    exact ⟨b, a1, 1, one_mem _, by rw [one_mul, inv_one, mul_one]; exact (hc b').trans a2⟩
  · obtain ⟨b', a⟩ := h5 b
    exact ⟨b', conjCyc_trans ⟨1, by rw [one_mul, inv_one, mul_one]; exact (hc b').symm⟩ a⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.Gd
