import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ForgetfulDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CocyclesKillCommutators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CocycleDetectsCommutator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.UniversalCocycles

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open MvPowerSeries Filter Multiplicative Module ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open scoped commutatorElement MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (Y : MovingFourthPointWithInvolution χ)
theorem cocycle_ne_of_squares_swapped {κ : Y.Q →* MvPowerSeries (Fin 2) ℤ_[p]} {z : Y.Q → MvPowerSeries (Fin 2) ℤ_[p]} (c : Continuous κ) (cz : Continuous z) (hz : ∀ u v, z (u * v) = z u + κ u * z v)
    (k0 : κ (Y.A.N.S.c 0 (ofAdd 1)) = 1 + X 1) (k1 : κ (Y.A.N.S.c 1 (ofAdd 1)) = 1) (k3 : κ (Y.A.N.S.c 3 (ofAdd 1)) = 1)
    (z0 : z (Y.A.N.S.c 0 (ofAdd 1)) = 0) (z1 : z (Y.A.N.S.c 1 (ofAdd 1)) = 1) (z3 : z (Y.A.N.S.c 3 (ofAdd 1)) = 0) {d d' : Y.D}
    (h : χ (Y.M.π (Y.A.N.π d)) = 1) (h' : χ (Y.M.π (Y.A.N.π d')) = 1) (G : Y.AreCuspMovingPair (Y.A.f d) (Y.A.f d'))
    (k : KernelConj Y.A.N d (Y.A.N.S.c 3 (ofAdd 1)) = Y.A.N.S.c 3 (ofAdd 1)) (k' : KernelConj Y.A.N d' (Y.A.N.S.c 3 (ofAdd 1)) = Y.A.N.S.c 3 (ofAdd 1)) :
    z (KernelConj Y.A.N (d * d * (d' * d')) (Y.A.N.S.c 0 (ofAdd 1))) ≠ z (KernelConj Y.A.N (d' * d' * (d * d)) (Y.A.N.S.c 0 (ofAdd 1))) := by
  obtain ⟨μ, w, cμ, cw, hw, e1, e2⟩ := exists_cocycle_descent_forget_cusp Y κ z c cz hz k3 z3
  obtain ⟨-, -, g1, g2, g3⟩ := G
  have i : ∀ u, μ u * μ u⁻¹ = 1 := fun u => by rw [← map_mul, mul_inv_cancel, map_one]
  obtain ⟨a, ha⟩ := isConj_iff.1 (Y.A.old 0)
  obtain ⟨b, hb⟩ := isConj_iff.1 (Y.A.old 1)
  rw [← Y.xy.1] at ha
  rw [← Y.xy.2] at hb
  have cj : ∀ u v, μ (u * v * u⁻¹) = μ v := fun u v => by rw [map_mul, map_mul, mul_right_comm, i, one_mul]
  have hx : μ (Y.Φ.x (ofAdd 1)) = 1 + X 1 := by rw [← cj a, ha, e1]; exact k0
  have hy : μ (Y.Φ.y (ofAdd 1)) = 1 := by rw [← cj b, hb, e1]; exact k1
  have uy : IsUnit (w (Y.Φ.y (ofAdd 1))) := by
    have := cocycle_conj_eq hw b (Y.Φ.y (ofAdd 1))
    rw [hb, e2, hy, sub_self, zero_mul, zero_add, mul_comm] at this
    exact .of_mul_eq_one _ (this.symm.trans z1)
  have key : ∀ {d : Y.D} {α b}, χ (Y.M.π (Y.A.N.π d)) = 1 → (∀ q, z (KernelConj Y.A.N d q) = α * z q + b * (κ q - 1)) → ∀ n,
      (⁅Y.A.f d, Y.M.j n⁆ ∈ Y.K2 ↔ (α - 1) * w n + b * (μ n - 1) = 0) := fun {d α b} h t n => by
    obtain ⟨q, rfl⟩ := Y.A.onto n
    have a1 : ⁅Y.A.f d, Y.M.j (Y.A.φ q)⁆ = Y.M.j.toMonoidHom (Y.A.φ (KernelConj Y.A.N d q * q⁻¹)) := by
      show _ = Y.M.j _
      rw [map_mul, map_mul, phi_kernelConj_eq_kernelConj_phi, j_kernelConj, map_inv, map_inv, commutatorElement_def]
    have a2 : w (Y.A.φ (KernelConj Y.A.N d q * q⁻¹)) = (α - 1) * w (Y.A.φ q) + b * (μ (Y.A.φ q) - 1) := by
      have := i (Y.A.φ q)
      rw [← map_inv, e1, e1] at this
      rw [e2, e2, e1, hz, t, IR.twistedCocycle_inv hz, pb_inv Y h c]
      linear_combination (-z q) * this
    rw [a1, MovingFourthPointWithInvolution.K2, Subgroup.mem_map_iff_mem Y.M.inj, ← a2]
    refine ⟨cocycle_eq_zero_on_commutator_closure Y.Φ cμ cw hw hy, mem_commutator_closure_of_cocycle_eq_zero Y.Φ 1 μ cμ hx hy cw hw uy ?_⟩
    have := pb_inv Y h (κ := Y.Φ.ex.toMonoidHom.comp Y.A.φ.toMonoidHom) (Y.Φ.ex.continuous.comp Y.A.φ.continuous) q
    show Y.Φ.ex _ = 1
    rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one]
    exact this
  obtain ⟨u, r, t⟩ := cocycle_action_triangular_form Y c cz hz k1 k3 z0 z3 h k
  obtain ⟨u', r', t'⟩ := cocycle_action_triangular_form Y c cz hz k1 k3 z0 z3 h' k'
  rw [key h t, hy, sub_self, mul_zero, add_zero, uy.mul_left_eq_zero] at g1
  rw [key h' t', hy, sub_self, mul_zero, add_zero, uy.mul_left_eq_zero] at g2
  rw [key h' t', g2, zero_mul, zero_add, hx, ← k0] at g3
  rw [sub_eq_zero] at g2
  have c1 : constantCoeff (κ u) = 1 := p0_ext Y.A.N.S (f := (constantCoeff (σ := Fin 2) (R := ℤ_[p])).toMonoidHom.comp κ) (g := 1)
    ((WithPiTopology.continuous_constantCoeff ℤ_[p]).comp c) continuous_const (by simp [k0]) (by simp [k1]) (by simp [k3]) u
  have c2 : (κ u + 1) * 2 ≠ 0 := fun e => by
    have := congrArg constantCoeff e
    rw [map_mul, map_add, c1, map_one, map_ofNat, map_zero] at this
    norm_num at this
  intro e
  simp only [map_mul, MulAut.mul_apply, t, t', pb_inv Y h c, pb_inv Y h' c, g2, z0] at e
  exact mul_ne_zero (mul_ne_zero g1 c2) g3 (by linear_combination e)
theorem cuspMovingPairOnSlopeCharacters_holds : CuspMovingPairOnSlopeCharacters := by
  intro p _ B _ _ _ χ Y _ g h G
  obtain ⟨d, rfl, f, k⟩ := exists_lift_fixing_last_cusp Y G.1
  obtain ⟨d', rfl, f', k'⟩ := exists_lift_fixing_last_cusp Y G.2.1
  obtain ⟨κ, c, k3, k1, k0, ex⟩ := exists_universal_character_and_cocycles Y.A.N.S
  obtain ⟨z, cz, hz, z0, z1, z3⟩ := ex 0 1 0
  obtain ⟨s, cs, e⟩ := IR.exists_continuous_eval_mvPowerSeries (p := p) (J := Fin 2) ![0, X 1] (Fin.forall_fin_two.2 (by simp))
  have ne := cocycle_ne_of_squares_swapped Y (κ := s.toMonoidHom.comp κ) (z := s ∘ z) (cs.comp c) (cs.comp cz) (fun u v => by simp [hz]) (by simp [k0, e])
    (by simpa [e] using congrArg s k1) (by simp [k3, e]) (by simp [z0]) (by simp [z1]) (by simp [z3]) G.1 G.2.1 (by rw [f, f']; exact G) k k'
  refine (eval_series_ne_zero_of_ne_zero _ (sub_ne_zero.2 fun a => ne (congrArg s a))).mono fun β hβ => hβ.mono fun m hm ψ t => ?_
  obtain ⟨lc, θ, hθ, e3, e1, e0⟩ := id t
  obtain ⟨ev, cv, l⟩ := exists_continuous_eval_at_prime_pow_roots_of_unity ![θ, θ ^ β] (Fin.forall_fin_two.2 ⟨⟨m, hθ.pow_eq_one⟩, m, by
    show (θ ^ β) ^ p ^ m = 1
    rw [pow_right_comm, hθ.pow_eq_one, one_pow]⟩)
  have a : ∀ q, ev (κ q) = ψ q := p0_ext Y.A.N.S (f := ev.toMonoidHom.comp κ) (cv.comp c) lc.continuous (by simp [k0, l, e0])
    (by rw [e1]; exact eq_inv_of_mul_eq_one_left (by simpa [l] using congrArg ev k1)) (by simp [k3, l, e3])
  refine forgetfulDescent_cm Y t G.1 G.2.1 k k' (z := ev ∘ z) (cv.comp cz) (fun u v => by simp [hz, a]) (by simp [z3]) fun b => hm θ hθ ev cv (l 0) (l 1) ?_
  rw [map_sub, sub_eq_zero]
  exact b
theorem cuspMovingPairOnSlopeCharacters_of (_ : P0) : CuspMovingPairOnSlopeCharacters := cuspMovingPairOnSlopeCharacters_holds
end ProPGrothendieck.FourPuncturedLine
