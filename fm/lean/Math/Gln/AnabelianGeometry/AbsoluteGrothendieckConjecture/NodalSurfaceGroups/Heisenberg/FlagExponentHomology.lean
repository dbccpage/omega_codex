import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.CochainTransport

namespace AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {k : ℕ} {L : F → Fin 4 → ℤ_[p]}

theorem dF_trc_eq_mul {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hM : SurfSys p ⊤ g a b)
    {G : CuspidalGraphOfGroups F k 0} (hS : G.Str p (nl F)) (hC : G.Cls (nl F)) (hL : IsCharacterQuadruple L) (φ : F ≃* F) (I : CuspidalGraphOfGroups.Iso G G)
    {u : ℤ_[p]} (f : Fin (G.r + 1) → F) (c : Fin (G.r + 1) → F → ℤ_[p])
    (hc : ∀ v : Fin (G.r + 1), IsCochainWithCoboundary (PulledBackHeisenbergForm L) (G.D v) (c v)) (h : ∀ x : GraphFlag k 0, ∃ d ∈ G.D (I.σ (G.vx x)),
      IsPadicPower₄ p (G.y (I.τ x)) u ((f (G.vx x) * d)⁻¹ * φ (G.y x) * (f (G.vx x) * d))) (x : GraphFlag k 0) :
    dF G (fun y z : F => PulledBackHeisenbergForm L (φ y) (φ z)) (trc L φ I f c) x = u * dF G (PulledBackHeisenbergForm L) c (I.τ x) := by
  obtain ⟨s0, w0, p0, q0, c0⟩ := trc_apply_flag_generator hS hL φ I f c hc x (h x)
  obtain ⟨s1, w1, p1, q1, c1⟩ := trc_apply_flag_generator hS hL φ I f c hc (flip x) (h _)
  rw [I.hfl] at p1 c1
  have r1 := congrArg φ (tb_conj_mul_flip_eq_one hS x)
  rw [map_mul, map_mul, map_mul, map_inv, map_one, q0, q1] at r1
  have r2 := eq_inv_of_mul_eq_one_right (conj_mul_eq_one_of_pw (tb_conj_mul_flip_eq_one hS (I.τ x)) p0 p1)
  have hw : w0 ≠ 1 := fun h0 => (NodalSurfaceGroup.flag_generator_maximal_procyclic hS hC x).1 (φ.injective (by rw [q0, h0, map_one]; group))
  have hs : ((tb G (I.τ x))⁻¹ * s1⁻¹ * φ (tb G x) * s0) * w0 * ((tb G (I.τ x))⁻¹ * s1⁻¹ * φ (tb G x) * s0)⁻¹ =
      w0 := by
    calc _ = (tb G (I.τ x))⁻¹ * s1⁻¹ * (φ (tb G x) * (s0 * w0 * s0⁻¹) * (φ (tb G x))⁻¹ * (s1 * w1 * s1⁻¹)) *
        s1 * w1⁻¹ * tb G (I.τ x) := by group
      _ = w0 := by rw [r1, r2]; group
  obtain ⟨t, ht⟩ := exists_padicPower_of_mem_cyc hP ((malnormal_main p F g a b hP hM).2.1 _ _ w0 (NodalSurfaceGroup.flag_generator_maximal_procyclic hS hC (I.τ x)) hw
    (power_mem_aux p0) (by rw [hs]; exact power_mem_aux p0))
  have k1 := characterQuadruple_padicPow hL ht
  rw [characterQuadruple_map_mul hL, characterQuadruple_map_mul hL, characterQuadruple_map_mul hL, characterQuadruple_map_inv hL, characterQuadruple_map_inv hL] at k1
  have k2 : L (φ (tb G x)) = t • L (G.y (I.τ x)) + L (tb G (I.τ x)) + L s1 - L s0 := by
    rw [← k1]; abel
  have k3 : L (φ (G.y x)) = u • L (G.y (I.τ x)) := by
    rw [q0, characterQuadruple_map_mul hL, characterQuadruple_map_mul hL, characterQuadruple_map_inv hL, characterQuadruple_padicPow hL p0]; abel
  unfold dF
  rw [c0, c1, characterQuadruple_edge_eq_neg hL (tb_conj_mul_flip_eq_one hS (I.τ x))]
  simp only [PulledBackHeisenbergForm, k2, k3]
  simp [wf]
  ring

variable (p) in
theorem link_main : Link_Cut p := by
  intro _ F _ _ _ _ _ _ g a b k G φ u I hP hM ⟨hS, hC, hN, _, hPr, ⟨u0, hu0⟩, _⟩ hφ ⟨f, hf, hy⟩ l l' hl hl'
  have hz : IsHom p (⊤ : Subgroup F) fun _ => 0 := ⟨continuousOn_const, fun _ _ _ _ => (add_zero _).symm⟩
  have hL := isCharacterQuadruple_of_isHom hl hl' hz hz
  set L : F → Fin 4 → ℤ_[p] := fun x => ![l x, l' x, 0, 0] with hLd
  choose c hc using fun v => exists_vertex_cochain hL (hS.1 v).1 (hS.1 v).2.1
  have hL2 := isCharacterQuadruple_of_isHom (ActionOnDouble.phi_homComp p φ.toMonoidHom hφ hl) (ActionOnDouble.phi_homComp p φ.toMonoidHom hφ hl')
    (hom_smul (-u) hl) hl'
  change IsCharacterQuadruple (fun x : F => ![l (φ x), l' (φ x), -u * l x, l' x]) at hL2
  set L2 : F → Fin 4 → ℤ_[p] := fun x => ![l (φ x), l' (φ x), -u * l x, l' x] with hL2d
  have hW : ∀ x y, PulledBackHeisenbergForm L2 x y = PulledBackHeisenbergForm L (φ x) (φ y) - u * PulledBackHeisenbergForm L x y := fun x y => by
    simp [PulledBackHeisenbergForm, wf, hLd, hL2d]
    ring
  have hΛ : ∀ x : GraphFlag k 0, ∃ d, d ∈ G.D (G.vx x) ∧ IsPadicPower₄ p (G.y x) (u0 (G.vx x)) (d⁻¹ * flagCusp G x * d) := fun x => by
    have h := hu0 (G.vx x) ((G.ev (G.vx x)).symm ⟨x, rfl⟩)
    rw [Equiv.apply_symm_apply] at h
    exact h
  choose dd hΛ using hΛ
  by_contra hne
  obtain ⟨μ, m, k1, k2⟩ := exists_multiplier_defect_ne_zero G hS (w89_Lim p F k 0 G hPr) hL2 (fun x => u0 (G.vx x)) dd hΛ
    (fun v x => trc L φ I f c v x - u * c v x) (fun v => by
      have h := co_trc_transport hL φ hφ I f hf c hc v
      exact ⟨h.1.sub (continuousOn_const.mul (hc v).1), fun x hx y hy => by
        beta_reduce
        rw [h.2 x hx y hy, (hc v).2 x hx y hy, hW]; ring⟩) _ _ (surfaceSystem_prod_commutators_eq_one hM) (fun h0 => hne (by
      rw [← sub_eq_zero, ← h0, om, om, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hW]; simp [PulledBackHeisenbergForm, wf, hLd]))
  have k3 : ∀ e, μ e = ((u0 0 : ℤ_[p]) : ℚ_[p]) * m 0 := fun e =>
    (k2 (Sum.inl (e, false))).symm.trans (ps_conn_prop G hN
      (fun v => ((u0 v : ℤ_[p]) : ℚ_[p]) * m v = ((u0 0 : ℤ_[p]) : ℚ_[p]) * m 0) (fun e' => by
        rw [show ((u0 (G.vo e') : ℤ_[p]) : ℚ_[p]) * m (G.vo e') = ((u0 (G.vt e') : ℤ_[p]) : ℚ_[p]) * m (G.vt e')
          from (k2 (Sum.inl (e', false))).trans (k2 (Sum.inl (e', true))).symm]) 0 _ rfl)
  have k4 := sum_flag_defect_eq_two_mul_sum_edge hS hL2 fun v x => trc L φ I f c v x - u * c v x
  have k5 : ∀ x, dF G (PulledBackHeisenbergForm L2) (fun v x => trc L φ I f c v x - u * c v x) x =
      u * dF G (PulledBackHeisenbergForm L) c (I.τ x) - u * dF G (PulledBackHeisenbergForm L) c x := fun x => by
    rw [← dF_trc_eq_mul hP hM hS hC hL φ I f c hc hy x]
    simp only [dF, hW]
    ring
  rw [Finset.sum_congr rfl fun x _ => k5 x, Finset.sum_sub_distrib,
    Equiv.sum_comp I.τ fun x => u * dF G (PulledBackHeisenbergForm L) c x, sub_self] at k4
  have k6 := congrArg (algebraMap ℤ_[p] ℚ_[p]) ((mul_eq_zero.1 k4.symm).resolve_left two_ne_zero)
  rw [map_sum, map_zero] at k6
  simp only [k3, ← Finset.mul_sum] at k1
  exact right_ne_zero_of_mul k1 k6

end
end AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
