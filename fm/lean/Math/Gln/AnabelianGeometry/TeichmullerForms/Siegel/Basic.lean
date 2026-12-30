import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Gaussian

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Theta

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n]

theorem stdChar_eq_one_iff {x : ℚ_[p]} : stdChar p x = 1 ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => ?_, stdChar_eq_one⟩
  obtain ⟨k, hk⟩ := e_eq_one_iff.1 h
  have hk : fract x = k := by exact_mod_cast hk
  simpa [hk] using (Padic.nonarchimedean _ _).trans
    (max_le (norm_sub_fract x) (Padic.norm_int_le_one k))

theorem summable_gaussian {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) (a : n → ℝ) :
    Summable fun m : n → ℤ => ‖e ((fun i => (m i + a i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (m i + a i : ℂ)) / 2)‖ := by
  simpa [← norm_e_quadratic] using (isPositive_of_posDef hτ.2).summable a

theorem realTheta_add_int (τ : Matrix n n ℂ) (y : n ⊕ n → ℝ) (m : n ⊕ n → ℤ) :
    realTheta τ (y + fun i => (m i : ℝ)) =
      e (((pairing y (fun i => (m i : ℝ)) + splitForm fun i => (m i : ℝ)) / 2 : ℝ)) * realTheta τ y := by
  rw [realTheta, realTheta, ← tsum_mul_left, ← (Equiv.addRight (m ∘ .inr)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [← e_add, add_left_comm]
  refine e_congr (∑ i, k i * m (.inl i)) ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, Function.comp, pairing, splitForm]
  push_cast
  simp only [add_sub_add_right_eq_sub, add_assoc, add_right_inj]
  simp only [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem theta_add_integral (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ_[p]) {m : n ⊕ n → ℚ_[p]} (hm : ‖m‖ ≤ 1) :
    theta τ (y + m) = stdChar p ((pairing y m + splitForm m) / 2) * theta τ y := by
  have hm (i) : m i ∈ PadicInt.subring p := (norm_le_pi_norm m i).trans hm
  have hy (i) : y i - fract (y i) ∈ PadicInt.subring p := norm_sub_fract _
  rw [theta_eq_tsum τ y _ (fun _ => fract_mem _) fun _ => hy _, ← tsum_mul_left,
    theta_eq_tsum τ (y + m) (fun i => fract (y (.inr i))) (fun _ => fract_mem _) fun i => by
      rw [Pi.add_apply, add_sub_right_comm]; exact add_mem (hy _) (hm _)]
  refine tsum_congr fun k => ?_
  rw [mul_left_comm, ← AddChar.map_add_eq_mul]
  refine congrArg _ (stdChar_congr ?_)
  simp only [pairing, splitForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (PadicInt.subring p).sum_mem fun i _ => ?_
  convert mul_mem (add_mem (intCast_mem _ (k i)) (hy (.inr i))) (hm (.inl i)) using 1
  simp only [Pi.add_apply]
  ring

theorem theta_neg (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ_[p]) : theta τ (-y) = theta τ y := by
  rw [theta_eq_tsum τ y _ (fun _ => fract_mem _) fun _ => norm_sub_fract _,
    theta_eq_tsum τ (-y) (fun i => -fract (y (.inr i))) (fun _ => neg_mem (fract_mem _)) fun i => by
      rw [Pi.neg_apply, Rat.cast_neg, neg_sub_neg, norm_sub_rev]; exact norm_sub_fract _,
    ← (Equiv.neg _).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, Rat.cast_neg, ← neg_sub', neg_div, ← neg_add,
    dotProduct, mulVec, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]

theorem Theta.eventually_theta_eq (y : n ⊕ n → ℚ_[p]) : ∀ᶠ z in 𝓝 y, ∀ τ, theta τ z = theta τ y := by
  have : Continuous fun z => (pairing y (z - y) + splitForm (z - y)) / 2 := by
    unfold pairing splitForm; fun_prop
  filter_upwards [Metric.closedBall_mem_nhds y one_pos,
    (this.tendsto y).eventually (eventually_stdChar_eq _)] with z hz h τ
  rw [← add_sub_cancel y z, theta_add_integral τ y (mem_closedBall_iff_norm.1 hz), h]
  simp [pairing, splitForm]

theorem isLocallyConstant_theta (τ : Matrix n n ℂ) : IsLocallyConstant (theta (p := p) τ) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun y => (eventually_theta_eq y).mono fun _ h => h τ

theorem theta_eq_realTheta (τ : Matrix n n ℂ) {y : n ⊕ n → ℚ} (hy : ∀ i, y i / 2 ∈ awayInt p) :
    theta τ (fun i => (y i : ℚ_[p])) = realTheta τ fun i => (y i : ℝ) := by
  have h (i) : y i ∈ awayInt p := by simpa using add_mem (hy i) (hy i)
  rw [theta_eq_tsum τ _ (fun i => y (.inr i)) (fun _ => h _) (by simp)]
  refine tsum_congr fun m => ?_
  have := stdChar_ratCast (p := p) (r := ∑ i, (m i - y (.inr i) + y (.inr i) / 2) * y (.inl i))
    (sum_mem fun i _ => mul_mem (add_mem (sub_mem (intCast_mem _ _) (h _)) (hy _)) (h _))
  push_cast at this ⊢
  rw [this, e_add]

section similitude
variable {R S : Type*} [CommRing R] [CommRing S] {ν ν' : Rˣ} {u u' : Matrix (n ⊕ n) (n ⊕ n) R}

theorem IsSimilitude.mul (h : IsSimilitude ν u) (h' : IsSimilitude ν' u') :
    IsSimilitude (ν * ν') (u * u') where
  pairing_eq y z := by simp [← mulVec_mulVec, h.1, h'.1, mul_assoc]
  two_dvd y := by simpa [mul_sub, mul_assoc] using (h.2 (u' *ᵥ y)).add ((h'.2 y).mul_left ν)

variable [DecidableEq n]

theorem IsSimilitude.one : IsSimilitude 1 (1 : Matrix (n ⊕ n) (n ⊕ n) R) := ⟨by simp, by simp⟩

theorem IsSimilitude.isUnit (h : IsSimilitude ν u) : IsUnit u :=
  (isUnit_iff_isUnit_det u).2 <| isUnit_det_of_left_inverse (B := (↑ν⁻¹ : R) • adjoint u) <| by
    simp [(isSimilitude_iff.1 h).1, smul_smul]

theorem IsSimilitude.inv (h : IsSimilitude ν u) : IsSimilitude ν⁻¹ u⁻¹ := by
  have hu := mul_nonsing_inv u ((isUnit_iff_isUnit_det u).1 h.isUnit)
  refine ⟨fun y z => ?_, fun y => ?_⟩
  · simpa [hu, Units.eq_inv_mul_iff_mul_eq] using (h.1 (u⁻¹ *ᵥ y) (u⁻¹ *ᵥ z)).symm
  · simpa [hu, mul_sub] using (dvd_sub_comm.1 (h.2 (u⁻¹ *ᵥ y))).mul_left ↑ν⁻¹

theorem isSimilitude_diagonal (ν : Rˣ) :
    IsSimilitude ν (fromBlocks ((ν : R) • 1) 0 0 (1 : Matrix n n R)) := by
  constructor <;>
    simp [pairing, splitForm, fromBlocks_mulVec, smul_mulVec, mul_sub, Finset.mul_sum, mul_assoc,
      mul_left_comm]

theorem IsSimilitude.map (f : R →+* S) (h : IsSimilitude ν u) :
    IsSimilitude (Units.map f.toMonoidHom ν) (u.map f) := by
  rw [isSimilitude_iff] at h ⊢
  refine ⟨?_, fun i => ?_⟩
  · simp [adjoint_map, ← Matrix.map_mul, h.1, smul_one_eq_diagonal]
  · simpa [splitForm, map_ofNat] using map_dvd f (h.2 i)

theorem Theta.isSimilitude_intCast {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ} (h : IsSimilitude 1 γ) :
    IsSimilitude 1 (γ.map (Int.cast : ℤ → R)) := by simpa using h.map (Int.castRingHom R)

theorem Theta.pairing_act {ν : ℤ_[p]ˣ} {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (h : IsSimilitude ν u)
    (y z : n ⊕ n → ℚ_[p]) : pairing (act u y) (act u z) = (ν : ℤ_[p]) * pairing y z :=
  (h.map PadicInt.Coe.ringHom).1 y z

end similitude

variable {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}

theorem IsThetaNull.add_integral (h : IsThetaNull ψ ϑ) (y : n ⊕ n → ℚ_[p]) {m : n ⊕ n → ℚ_[p]}
    (hm : ‖m‖ ≤ 1) : ϑ (y + m) = ψ ((pairing y m + splitForm m) / 2) * ϑ y := by
  classical
  obtain ⟨τ, u, -, ⟨ν, hu, hψ⟩, κ, h⟩ := h
  let m' : n ⊕ n → ℤ_[p] := fun i => ⟨m i, (norm_le_pi_norm m i).trans hm⟩
  obtain ⟨c, hc⟩ := hu.2 m'
  have hc : splitForm (act u m) - (ν : ℤ_[p]) * splitForm m = 2 * c := by
    have := congrArg PadicInt.Coe.ringHom hc
    rwa [map_sub, map_mul, map_splitForm, map_splitForm, comp_mulVec] at this
  rw [h, h, hψ, show act u (y + m) = act u y + act u m from mulVec_add _ _ _,
    theta_add_integral τ _ ((norm_act_le u m).trans hm), mul_left_comm, pairing_act hu]
  refine congrArg (· * _) (stdChar_congr ?_)
  convert c.2 using 2
  linear_combination hc / 2

theorem IsThetaNull.const_mul (h : IsThetaNull ψ ϑ) (c : ℂ) : IsThetaNull ψ fun y => c * ϑ y :=
  let ⟨τ, u, hτ, hu, κ, h⟩ := h
  ⟨τ, u, hτ, hu, c * κ, fun y => by rw [h, mul_assoc]⟩

theorem IsThetaNull.comp_act (h : IsThetaNull ψ ϑ) {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}
    (hu : IsSimilitude 1 u) : IsThetaNull ψ (ϑ ∘ act u) :=
  let ⟨τ, v, hτ, ⟨ν, hv, hψ⟩, κ, h⟩ := h
  ⟨τ, v * u, hτ, ⟨ν, mul_one ν ▸ hv.mul hu, hψ⟩, κ, fun y => by rw [act_mul]; exact h _⟩

end MainClauses.AnabelianReciprocity.Forms.Siegel
