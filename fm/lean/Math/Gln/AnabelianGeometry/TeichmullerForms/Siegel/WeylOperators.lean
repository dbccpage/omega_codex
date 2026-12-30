import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Series
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.StrongApproximation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Siegel.Theta Approximation

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}

def weylOperator {R : Type*} [CommRing R] (ψ : ℚ_[p] → R) (m : n ⊕ n → ℚ_[p])
    (F : (n ⊕ n → ℚ_[p]) → R) (y : n ⊕ n → ℚ_[p]) : R := ψ (pairing m y / 2) * F (y + m)

theorem weylOperator_weylOperator (hψ : IsUnramifiedChar ψ) (m m' : n ⊕ n → ℚ_[p])
    (F : (n ⊕ n → ℚ_[p]) → ℂ) :
    weylOperator ψ m (weylOperator ψ m' F) = ψ (pairing m' m / 2) • weylOperator ψ (m + m') F := by
  ext y
  simp only [weylOperator, pairing_add_left, pairing_add_right, add_div, hψ.map_add, add_assoc,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem weylOperator_comp {g : Matrix (n ⊕ n) (n ⊕ n) ℚ_[p]} (hg : g ∈ isometries n ℚ_[p])
    (m : n ⊕ n → ℚ_[p]) (F : (n ⊕ n → ℚ_[p]) → ℂ) (y : n ⊕ n → ℚ_[p]) :
    weylOperator ψ m (fun y => F (g *ᵥ y)) y = weylOperator ψ (g *ᵥ m) F (g *ᵥ y) := by
  rw [weylOperator, weylOperator, hg, mulVec_add]

theorem IsThetaNull.weylOperator_add_integral (h : IsThetaNull ψ ϑ) (m : n ⊕ n → ℚ_[p])
    {k : n ⊕ n → ℚ_[p]} (hk : ‖k‖ ≤ 1) :
    weylOperator ψ (m + k) ϑ = ψ ((pairing m k + splitForm k) / 2) • weylOperator ψ m ϑ := by
  ext y
  simp only [weylOperator, ← add_assoc, h.add_integral _ hk, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← h.isUnramifiedChar.map_add, pairing_add_left, pairing_swap k y]
  congr 2
  ring

theorem IsThetaNull.eventually_weylOperator_eq (h : IsThetaNull ψ ϑ) (m : n ⊕ n → ℚ_[p]) :
    ∀ᶠ m' in 𝓝 m, weylOperator ψ m' ϑ = weylOperator ψ m ϑ := by
  have hc : Tendsto (fun k => ‖(pairing m k + splitForm k) / 2‖) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by unfold pairing splitForm; fun_prop) _ _ (by simp [pairing, splitForm])
  rw [← map_add_left_nhds_zero, eventually_map]
  filter_upwards [hc.eventually_le_const one_pos, tendsto_norm_zero.eventually_le_const one_pos]
    with k h₁ h₂
  rw [h.weylOperator_add_integral m h₂, h.isUnramifiedChar.eq_one_iff.2 h₁, one_smul]

namespace Weyl

theorem locallyConstant (h : IsThetaNull ψ ϑ) : IsLocallyConstant ϑ :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun y => (h.eventually_weylOperator_eq y).mono fun z hz => by
    simpa [weylOperator, pairing, h.isUnramifiedChar.map_zero] using congrFun hz 0

variable (n) in
def dilation (c : ℚ_[p]) : Matrix (n ⊕ n) (n ⊕ n) ℚ_[p] := diagonal (Sum.elim (fun _ => c) fun _ => c⁻¹)

theorem dilation_mem {c : ℚ_[p]} (hc : c ≠ 0) : dilation n c ∈ isometries n ℚ_[p] := fun y z =>
  Finset.sum_congr rfl fun i _ => by
    simp only [dilation, mulVec_diagonal, Sum.elim_inl, Sum.elim_inr]
    field_simp

theorem descend_eq_sum (hψ : IsUnramifiedChar ψ) (F : (n ⊕ n → ℚ_[p]) → ℂ) :
    descend ψ F = fun y => ∑ j : n → ZMod p,
      weylOperator ψ (Sum.elim 0 fun i => -((j i).val / p : ℚ_[p])) F (dilation n (p : ℚ_[p]) *ᵥ y) := by
  have h0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  ext y
  simp only [descend, withChar, Finset.mul_sum, ← mul_assoc, ← hψ.map_add, ← add_div]
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (fun t z => ψ (t / 2) * F z) ?_ ?_
  · simp only [splitForm, dotProduct, pairing, ← Finset.sum_add_distrib, dilation, mulVec_diagonal,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
  · ext (i | i) <;> simp only [dilation, mulVec_diagonal, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Pi.add_apply, Pi.neg_apply] <;> ring

theorem ascend_eq_sum (hψ : IsUnramifiedChar ψ) (F : (n ⊕ n → ℚ_[p]) → ℂ) :
    ascend ψ F = fun y => ∑ j : n → ZMod p,
      weylOperator ψ (Sum.elim (fun i => ((j i).val / p : ℚ_[p])) 0) F (dilation n (p : ℚ_[p])⁻¹ *ᵥ y) := by
  have h0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  ext y
  simp only [ascend, withChar, Finset.mul_sum, ← mul_assoc, ← hψ.map_add]
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (fun t z => ψ t * F z) ?_ ?_
  · simp only [splitForm, dotProduct, pairing, ← Finset.sum_add_distrib, dilation, mulVec_diagonal,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
  · ext (i | i) <;> simp only [dilation, mulVec_diagonal, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Pi.add_apply, Pi.neg_apply, inv_inv] <;> ring

theorem coe_mem {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (hu : IsSimilitude 1 u) :
    u.map PadicInt.Coe.ringHom ∈ isometries n ℚ_[p] := fun y z =>
  ((hu.map PadicInt.Coe.ringHom).pairing_eq y z).trans (one_mul _)

theorem tendsto_coe : Tendsto (fun u : Matrix n n ℤ_[p] => u.map PadicInt.Coe.ringHom) (𝓝 1) (𝓝 1) :=
  (continuous_id.matrix_map continuous_subtype_val).tendsto' _ _ (map_one PadicInt.Coe.ringHom.mapMatrix)

omit [DecidableEq n] in
theorem act_eq (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y : n ⊕ n → ℚ_[p]) :
    act u y = u.map PadicInt.Coe.ringHom *ᵥ y := rfl

theorem tendsto_act (y : n ⊕ n → ℚ_[p]) :
    Tendsto (fun x : _ × _ => act x.1 x.2) (𝓝 (1, y)) (𝓝 y) :=
  ((continuous_fst.matrix_map continuous_subtype_val).matrix_mulVec continuous_snd).tendsto' _ _
    (show act 1 y = y by simp [act_eq])

theorem exists_inverse {R : Type*} [CommRing R] {g : Matrix (n ⊕ n) (n ⊕ n) R} (hg : g ∈ isometries n R) :
    ∃ g' ∈ isometries n R, g * g' = 1 ∧ g' * g = 1 := by
  have h : adjoint g * g = 1 := by
    simpa using (adjoint_mul_self_iff (ν := 1)).2 fun y z => (hg y z).trans (one_mul _).symm
  refine ⟨_, fun y z => ?_, mul_eq_one_comm.1 h, h⟩
  rw [← hg]
  simp [mul_eq_one_comm.1 h]

theorem eventually_isSimilitude : ∀ᶠ g in 𝓝 (1 : Matrix (n ⊕ n) (n ⊕ n) ℚ_[p]),
    g ∈ isometries n ℚ_[p] → ∃ u, IsSimilitude 1 u ∧ g = u.map PadicInt.Coe.ringHom := by
  have ho : IsOpenEmbedding fun u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p] => u.map PadicInt.Coe.ringHom :=
    PadicInt.isOpenEmbedding_coe.matrix_map
  rw [← Matrix.map_one PadicInt.Coe.ringHom (map_zero _) (map_one _), ← ho.map_nhds_eq, eventually_map]
  filter_upwards [Approximation.eventually_congr two_ne_zero 1] with u ⟨X, hX⟩ hu
  refine ⟨u, ⟨fun y z => ?_, fun y => ?_⟩, rfl⟩ <;> rw [Units.val_one, one_mul]
  · apply show Function.Injective (PadicInt.Coe.ringHom (p := p)) from Subtype.val_injective
    simp only [map_pairing, comp_mulVec]
    exact hu _ _
  · exact hX ▸ two_dvd_of_congr .one X y

end Weyl

end MainClauses.AnabelianReciprocity.Forms.Siegel
