import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionMatrices.PadicNormBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.WeilPairingMatrix

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace IntegralMatrixExistence

open PadicSections.G.PadicLimitIntegrality Matrix

variable {G' : Type} [AddCommGroup G'] {l : ℕ} [hl : Fact l.Prime] {n n' : Type} [Fintype n]
  [Fintype n']

theorem pow_nsmul_vv (j : ℕ) (i : n) : (l ^ j : ℕ) • PadicSections.G.WeilPairingData.vv (l := l) j i = Pi.single i 1 := by
  funext i'
  rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, PadicSections.G.WeilPairingData.lvv]

theorem exists_mat (ψ : (n → ℚ_[l]) →+ G') (ι' : (n' → ℚ_[l]) →+ G')
    (hψ : ∀ x, (∀ i, ‖x i‖ ≤ 1) → ψ x = 0) (hk' : ∀ x, ι' x = 0 ↔ ∀ i, ‖x i‖ ≤ 1)
    (hr' : ∀ y, y ∈ ι'.range ↔ ∃ j : ℕ, l ^ j • y = 0) :
    ∃ a : Matrix n' n ℚ_[l], ∀ x, ψ x = ι' (a *ᵥ x) := by
  have hne : ∀ J : ℕ, ((l : ℚ_[l]) ^ J) ≠ 0 := fun J => pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
  have hsingle : ∀ i : n, ψ (Pi.single i 1) = 0 := fun i => hψ _ fun i' => by
    by_cases h : i' = i
    · subst h; simp
    · simp [h]
  have htor : ∀ (i : n) (j : ℕ), l ^ j • ψ (PadicSections.G.WeilPairingData.vv j i) = 0 := fun i j => by
    rw [← map_nsmul, pow_nsmul_vv, hsingle]
  choose W hW using fun (i : n) (j : ℕ) => (hr' (ψ (PadicSections.G.WeilPairingData.vv j i))).2 ⟨j, htor i j⟩
  have hWi : ∀ i j i', ‖(l : ℚ_[l]) ^ j * W i j i'‖ ≤ 1 := by
    intro i j i'
    have : ι' ((l ^ j : ℕ) • W i j) = 0 := by rw [map_nsmul, hW, htor]
    have := (hk' _).1 this i'
    simpa [nsmul_eq_mul] using this
  have hWc : ∀ i j i', ‖(l : ℚ_[l]) * W i (j + 1) i' - W i j i'‖ ≤ 1 := by
    intro i j i'
    have : ι' ((l : ℕ) • W i (j + 1) - W i j) = 0 := by
      rw [map_sub, map_nsmul, hW, hW, ← map_nsmul, PadicSections.G.WeilPairingData.nsmul_levelVector, sub_self]
    have := (hk' _).1 this i'
    simpa [nsmul_eq_mul] using this
  let cv : n → ℕ → n' → ℤ_[l] := fun i j i' => ⟨_, hWi i j i'⟩
  have hcv : ∀ i j i', ((cv i j i' : ℤ_[l]) : ℚ_[l]) = (l : ℚ_[l]) ^ j * W i j i' := fun _ _ _ => rfl
  have hcomp : ∀ i i' j, cv i (j + 1) i' - cv i j i' ∈ Ideal.span {(l : ℤ_[l]) ^ j} := by
    intro i i' j
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
    show ‖((cv i (j + 1) i' - cv i j i' : ℤ_[l]) : ℚ_[l])‖ ≤ _
    rw [PadicInt.coe_sub, hcv, hcv]
    have e : (l : ℚ_[l]) ^ (j + 1) * W i (j + 1) i' - (l : ℚ_[l]) ^ j * W i j i' =
        (l : ℚ_[l]) ^ j * ((l : ℚ_[l]) * W i (j + 1) i' - W i j i') := by ring
    rw [e, padic_norm_prime_pow_mul, _root_.zpow_neg, zpow_natCast]
    have hpos : (0 : ℝ) < ((l : ℝ) ^ j)⁻¹ := inv_pos.2 (pow_pos (by exact_mod_cast hl.out.pos) j)
    calc ((l : ℝ) ^ j)⁻¹ * ‖(l : ℚ_[l]) * W i (j + 1) i' - W i j i'‖ ≤ ((l : ℝ) ^ j)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hWc i j i') hpos.le
      _ = ((l : ℝ) ^ j)⁻¹ := mul_one _
  choose al hal using fun i i' => padicInt_exists_limit_of_compatible (fun j => cv i j i') (hcomp i i')
  refine ⟨fun i' i => (al i i' : ℚ_[l]), fun x => ?_⟩
  obtain ⟨J, hJ⟩ := good_ex x
  let u : n → ℤ_[l] := fun i => ⟨_, hJ i⟩
  have hu : ∀ i, ((u i : ℤ_[l]) : ℚ_[l]) = (l : ℚ_[l]) ^ J * x i := fun _ => rfl
  let N : n → ℕ := fun i => (u i).appr J
  have s1 : ψ x = ψ (∑ i, N i • PadicSections.G.WeilPairingData.vv J i) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hψ _ fun i => ?_
    rw [Pi.sub_apply, PadicSections.G.WeilPairingFormula.sum_smul_levelVector]
    have e : x i - ((l : ℚ_[l]) ^ J)⁻¹ * (N i : ℚ_[l]) =
        ((l : ℚ_[l]) ^ J)⁻¹ * (((u i - (N i : ℤ_[l]) : ℤ_[l])) : ℚ_[l]) := by
      rw [PadicInt.coe_sub, hu, PadicInt.coe_natCast, mul_sub, inv_mul_cancel_left₀ (hne J)]
    rw [e]
    exact div_int J _ (PadicInt.appr_spec J (u i))
  have s2 : ψ (∑ i, N i • PadicSections.G.WeilPairingData.vv J i) = ι' (∑ i, N i • W i J) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul, map_nsmul, hW]
  rw [s1, s2, eq_comm, ← sub_eq_zero, ← map_sub, hk']
  intro i'
  have e : (((fun i' i => (al i i' : ℚ_[l])) : Matrix n' n ℚ_[l]) *ᵥ x - ∑ i, N i • W i J) i' =
      ((l : ℚ_[l]) ^ J)⁻¹ * ((∑ i, (al i i' * u i - (N i : ℤ_[l]) * cv i J i') : ℤ_[l]) : ℚ_[l]) := by
    rw [Pi.sub_apply, Finset.sum_apply, PadicInt.coe_sum, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, nsmul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_mul, hu, hcv, PadicInt.coe_natCast]
    field_simp
    rw [mul_div_assoc, div_self (hne J), mul_one]
  rw [e]
  refine div_int J _ (Ideal.sum_mem _ fun i _ => ?_)
  have e2 : al i i' * u i - (N i : ℤ_[l]) * cv i J i' =
      al i i' * (u i - (N i : ℤ_[l])) + (N i : ℤ_[l]) * (al i i' - cv i J i') := by ring
  rw [e2]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (PadicInt.appr_spec J (u i)))
    (Ideal.mul_mem_left _ _ (hal i i' J))

end IntegralMatrixExistence
end G
end PadicSections
