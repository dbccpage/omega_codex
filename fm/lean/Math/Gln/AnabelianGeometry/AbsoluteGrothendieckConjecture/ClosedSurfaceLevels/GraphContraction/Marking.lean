import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.Marking

namespace AbsoluteGrothendieck.ClosedGroupLevels.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Ps AbsoluteGrothendieck.NodalSurfaceGroup AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_marking_with_same_flag_groups {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} (G : CuspidalGraphOfGroups F k 0) (hP : ProP p F)
    (hM : SurfSys p ⊤ g a b) (hS : G.Str p (nl F)) (hC : G.Conn p) (hPr : G.Pres p) :
    ∃ (y' : GraphFlag k 0 → F) (hy : ∀ f, y' f ∈ G.D (G.vx f)), (∀ f, Cyc (y' f) = Cyc (G.y f)) ∧
      CuspidalGraphOfGroups.Str p { G with y := y', hy := hy } (nl F) ∧ CuspidalGraphOfGroups.Pres p { G with y := y', hy := hy } ∧
      CuspidalGraphOfGroups.IsMarkedGraph p { G with y := y', hy := hy } (nl F) := by
  choose Λ dd hΛ using exists_unit_padicPow_flag_generator hP hM G hS
  obtain ⟨l, l', hl, hl', h1⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hM
  have hz : IsHom p (⊤ : Subgroup F) fun _ => 0 := ⟨continuousOn_const, fun _ _ _ _ => (add_zero _).symm⟩
  have hL := isCharacterQuadruple_of_isHom hl hl' hz hz
  choose c hc using fun v => exists_vertex_cochain hL (hS.1 v).1 (hS.1 v).2.1
  obtain ⟨μ, m0, k1, k2⟩ := exists_multiplier_defect_ne_zero G hS (w89_Lim p F k 0 G hPr) hL Λ dd hΛ c hc _ _ (surfaceSystem_prod_commutators_eq_one hM) (by
    have : ∑ i, PulledBackHeisenbergForm (fun x : F => ![l x, l' x, 0, 0]) (a i) (b i) = om p a b l l' :=
      Finset.sum_congr rfl fun i _ => by simp [PulledBackHeisenbergForm, wf]
    rw [this, h1]
    exact one_ne_zero)
  obtain ⟨e0, -, he0⟩ := Finset.exists_ne_zero_of_sum_ne_zero k1
  obtain ⟨m, hm2⟩ := exists_unit_vertex_multipliers G hC Λ μ m0 e0 (left_ne_zero_of_mul he0) k2
  choose y' hy' using fun f : GraphFlag k 0 => exists_padicPower hP (G.y f) ((Λ f * m (G.vx f) : ℤ_[p]ˣ) : ℤ_[p])
  have hyD : ∀ f, y' f ∈ G.D (G.vx f) := fun f =>
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy f)) (hS.1 _).1 (power_mem_aux (hy' f))
  have key : ∀ (w : Fin (G.r + 1)) (f : {f : GraphFlag k 0 // G.vx f = w}), ∃ d ∈ G.D w,
      IsPadicPower₄ p (y' f.1) ((m w)⁻¹ : ℤ_[p]ˣ) (d⁻¹ * G.z w ((G.ev w).symm f) * d) := by
    rintro w ⟨f, rfl⟩
    refine ⟨dd f, (hΛ f).1, ?_⟩
    have h := padicPower_trans (padicPower_symm (hy' f)) (hΛ f).2
    rw [← Units.val_mul, mul_inv_rev, inv_mul_cancel_right] at h
    exact h
  have h3 : ∀ e, Λ (Sum.inl (e, false)) * m (G.vx (Sum.inl (e, false))) =
    Λ (Sum.inl (e, true)) * m (G.vx (Sum.inl (e, true))) := hm2
  refine ⟨y', hyD, fun f => cyc_eq_of_padicPower_unit (hy' f), ⟨fun v => ⟨(hS.1 v).1, (hS.1 v).2.1, fun j => ?_⟩, fun e => ?_,
    fun j => j.elim0⟩, fun P _ _ hp φ s hφ hc => hPr P hp φ s hφ fun e => ?_,
    ⟨⟨fun v => (m v)⁻¹, fun v j => ?_⟩, fun j => j.elim0⟩⟩
  · obtain ⟨d, hd, h⟩ := (hS.1 v).2.2 j
    exact ⟨d, hd, h.trans (cyc_eq_of_padicPower_unit (padicPower_conj d (hy' _))).symm⟩
  · exact conj_mul_eq_one_of_pw (hS.2.1 e) (h3 e ▸ hy' (Sum.inl (e, false))) (hy' (Sum.inl (e, true)))
  · letI : TopologicalSpace P := ⊥
    haveI : DiscreteTopology P := ⟨rfl⟩
    haveI : IsTopologicalGroup P :=
      { continuous_mul := continuous_of_discreteTopology, continuous_inv := continuous_of_discreteTopology }
    have k3 := fun f : GraphFlag k 0 => padicPower_map (φ (G.vx f)) (hφ _).continuous
      (padicPower_restrict_closed (hS.1 _).1 (hyD f) (G.hy f) (padicPower_symm (hy' f)))
    exact conj_mul_eq_one_of_pw (hc e) (h3 e ▸ k3 (Sum.inl (e, false))) (k3 (Sum.inl (e, true)))
  · have h := key v (G.ev v j)
    rw [Equiv.symm_apply_apply] at h
    exact h

end
end AbsoluteGrothendieck.ClosedGroupLevels.Gd
