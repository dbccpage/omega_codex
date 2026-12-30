import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.FlagExponentHomology
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Ps

noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {k : ℕ} {L : F → Fin 4 → ℤ_[p]}

variable (p) in
theorem link_main_atEveryPrime : FlagExponentActsOnSecondHomologyAtEveryPrime p := by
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
