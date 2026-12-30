import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.ExactWeightStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.HomologyCoordinates

namespace ProPGrothendieck.SO.A
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P ProPGrothendieck.SO.C Finset
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {k : MulAut Y.Q} {l : Y.Q → ℂ_[p]}
theorem comp_sub_eq_log_of_log_fixed {N} (h : IsUnipotentLogarithm U k N) (o : IsZeroExtendedHom U l) (z : lg k l ∘ k = lg k l) : l ∘ k - l = lg k l := by
  have e := log_pow_form_eq_smul h 1 o
  rw [pow_one, one_smul] at e
  obtain ⟨m, n, rfl⟩ := h
  replace n : ((pb k - 1) ^ m) l = 0 := n l o
  replace z : (pb k - 1) (lg k l) = 0 := sub_eq_zero.2 z
  show (pb k - 1) l = _
  rw [e] at z ⊢
  generalize pb k - 1 = κ at *
  rcases m with _ | m
  · simp [show l = 0 from n]
  have up {a b} (q : (κ ^ a) l = 0) (u : a ≤ b) : (κ ^ b) l = 0 := by rw [← Nat.sub_add_cancel u, pow_add, Module.End.mul_apply, q, map_zero]
  have t (j) : (κ ^ (j + 2)) l = 0 → (κ ^ 2) l = 0 := by
    induction j with
    | zero => simp
    | succ j I =>
      refine fun q => I ?_
      have := congrArg (κ ^ j) z
      simp only [sum_range_succ', LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, ← Module.End.mul_apply, ← pow_succ', ← pow_add] at this
      simpa [show ∀ i, (κ ^ (j + (i + 1 + 1 + 1))) l = 0 from fun i => up q (by omega)] using this
  simp [sum_range_succ', show ∀ i, (κ ^ (i + 1 + 1)) l = 0 from fun i => up (t m (up n (by omega))) (by omega)]
theorem noPositiveBottomWithOneRoot_of_noOneRootShiftedPlane (hl : LogarithmsOnPolynomialFunctions) (fr : AffineActionFrame) (ew : ExactWeightModInner) (pq : RationalWeightPlane) (or : OneRootOnEachCoset) (jq : NoOneRootShiftedPlane) : NoPositiveBottomWithOneRoot := by
  intro p _ Y τ s q u tp s1 s2 s3 U cr l α o a0 z g r
  by_contra n
  obtain ⟨G, hG, le, sG, tG, wk⟩ := ew p Y τ s q u tp s1 s2 s3
  obtain ⟨x, a, x1, x2, hx, x0, p1, p2, p3, p4⟩ := pq p Y τ s q u tp s1 s2 s3 U cr l α o z g r n
  replace or := or p Y τ s q u tp s1 s2 s3 U cr x hx x0 (by simpa [lw] using p2) x2
  have L0 := (fr p Y τ s q u tp s1 s2 s3).1
  generalize τ (.ofAdd 1) = t at *
  generalize F.lm p (zC p q) = L at *
  have d0 : (α.den : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 α.den_nz
  have e : (α : ℂ_[p]) * L = α.num.toNat * (L / α.den) := by rw [Rat.cast_def, ← Int.cast_natCast α.num.toNat, Int.toNat_of_nonneg (Rat.num_pos.2 a0).le]; ring
  unfold NoOneRootShiftedPlane VirtuallySolubleAction.ForAllGroupRingPairs at jq
  refine hG _ jq (.single s 1) 0 U (by simpa) cr.1 _ (α * L + L) x a (mul_ne_zero (Rat.cast_ne_zero.2 a0.ne') L0) ⟨_, α.num.toNat + α.den, _, by simpa, lt_add_of_pos_right _ α.den_pos, e, by rw [e]; push_cast; field_simp⟩ le x1 fun ψ m => ?_
  obtain ⟨n, n0, c, cU, ⟨N, hN⟩, uc⟩ := or ψ m
  have ct (n : ℕ) : Continuous ⇑(t ^ n) := by
    induction n with
    | zero => exact continuous_id
    | succ n I => exact pow_succ t n ▸ I.comp s2.1
  have cc : Continuous (MulAut.conj c) := show Continuous fun y => c * y * c⁻¹ by fun_prop
  have i {l : Y.Q → ℂ_[p]} (o : IsZeroExtendedHom U l) (y) : l (MulAut.conj c y) = l y := (em (y ∈ U)).elim (fun m => by
    have := o.2.2 _ (mul_mem (mul_mem cU m) (inv_mem cU)) c cU
    rw [inv_mul_cancel_right, o.2.2 c cU y m] at this
    exact add_right_cancel (this.symm.trans (add_comm ..))) fun m => (o.2.1 _ (mt ((Ke_of_Cr cr cc).2 y).1 m)).trans (o.2.1 y m).symm
  have j {l : Y.Q → ℂ_[p]} (o : IsZeroExtendedHom U l) (m : ℕ) : ∀ y, l (((t ^ n * MulAut.conj c) ^ m) y) = l (((t ^ n) ^ m) y) := by
    induction m with
    | zero => exact fun _ => rfl
    | succ m I => exact fun y => by rw [pow_succ, MulAut.mul_apply, I, MulAut.mul_apply, ← MulAut.mul_apply, ← pow_succ, ← pow_mul]; exact i (isForm_comp_of_isOpenInvariant o (ct _) (Ke_of_Cr cr (ct _))) y
  have pw {l : Y.Q → ℂ_[p]} (o : IsZeroExtendedHom U l) : lg (t ^ n) l = (n : ℂ_[p]) • lw (.single t 1) l := by simpa [lw] using hG _ (log_pow_eq_smul hl) t tG l n (polynomial_of_homomorphism cr le_rfl o)
  have w {l : Y.Q → ℂ_[p]} (o : IsZeroExtendedHom U l) : lw (.single (t ^ n * MulAut.conj c) (n : ℂ_[p])⁻¹) l = lw (.single t 1) l := by
    rw [lw, Finsupp.sum_single_index (by simp), show lg _ l = lg (t ^ n) l from funext fun y => by simp only [lg, j o], pw o, inv_smul_smul₀ (Nat.cast_ne_zero.2 n0)]
  have xk : x ∘ ⇑(t ^ n) = x := sub_eq_zero.1 ((comp_sub_eq_log_of_log_fixed hN hx (by simp [pw hx, p2])).trans (by simp [pw hx, p2]))
  refine ⟨_, mul_mem (pow_mem tG n) (le ⟨c, rfl⟩), _, ⟨hx, x0, p1, (w hx).trans p2, p3, fun i f e => (w (p4 i f e).1).symm ▸ p4 i f e⟩, wk U cr n c _ _, uc, n, fun y _ => ⟨by simpa [show x _ = _ from congrFun xk y, -MulAut.conj_apply] using j hx 1 y, Polynomial.ext fun i => ?_⟩⟩
  obtain ⟨b1, b2, -⟩ := p4 i _ rfl
  have := congrFun (comp_sub_eq_log_of_log_fixed hN b1 (by rw [pw b1, b2]; split_ifs <;> simp [Pi.smul_comp, xk])) y
  have v := j b1 1 y
  simp only [pow_one, pw b1, b2, Pi.sub_apply, Function.comp, sub_eq_iff_eq_add'] at this v
  rw [v, this, Polynomial.coeff_add, Polynomial.coeff_C]
  split_ifs <;> simp
end ProPGrothendieck.SO.A
