import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GaloisActionBdRComponents
open scoped Matrix

theorem elementaryDivisor_exponent_le {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ξ : V} (hξ : Irreducible ξ)
    {n : ℕ} {a b : Fin n → ℕ} (ha : Antitone a) (hb : Antitone b) (Y W : Matrix (Fin n) (Fin n) V)
    (hY : IsUnit Y.det)
    (h : Matrix.diagonal (fun l => ξ ^ a l) * Y = W * Matrix.diagonal (fun l => ξ ^ b l)) (j : Fin n) :
    b j ≤ a j := by
  by_contra hj
  push Not at hj
  have hdiv : ∀ r c : Fin n, j ≤ r → c ≤ j → ξ ∣ Y r c := by
    intro r c hr hc
    have e := congrFun (congrFun h r) c
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    have hlt : a r < b c := lt_of_le_of_lt (ha hr) (lt_of_lt_of_le hj (hb hc))
    obtain ⟨k, hk⟩ : ∃ k, b c = a r + (k + 1) := ⟨b c - a r - 1, by omega⟩
    rw [hk, pow_add, mul_comm (W r c), mul_assoc] at e
    have e2 := mul_left_cancel₀ (pow_ne_zero _ hξ.ne_zero) e
    rw [e2]
    exact Dvd.dvd.mul_right (dvd_pow_self ξ (Nat.succ_ne_zero k)) _
  set K := IsLocalRing.ResidueField V
  set π := IsLocalRing.residue V
  have hz : ∀ r c : Fin n, j ≤ r → c ≤ j → π (Y r c) = 0 := by
    intro r c hr hc
    rw [IsLocalRing.residue_eq_zero_iff]
    have hm : ξ ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal _).2 hξ.not_isUnit
    obtain ⟨z, hz⟩ := hdiv r c hr hc
    rw [hz]; exact Ideal.mul_mem_right _ _ hm
  let Yb : Matrix (Fin n) (Fin n) K := Y.map π
  have hYb : IsUnit Yb := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have : Yb.det = π Y.det := by simp [Yb, RingHom.map_det]
    rw [this]; exact hY.map π
  have hli := Matrix.linearIndependent_cols_of_isUnit hYb
  have hjn : j.val + 1 ≤ n := j.isLt
  let v : Fin (j.val + 1) → (Fin n → K) := fun i => Ybᵀ (Fin.castLE hjn i)
  have hv : LinearIndependent K v := hli.comp _ (Fin.castLE_injective hjn)
  have hsupp : ∀ i r, j ≤ r → v i r = 0 := by
    intro i r hr
    simp only [v, Matrix.transpose_apply, Yb, Matrix.map_apply]
    refine hz r _ hr ?_
    rw [Fin.le_def]; simp only [Fin.val_castLE]; omega
  let w : Fin (j.val + 1) → (Fin j.val → K) := fun i l => v i (Fin.castLE j.isLt.le l)
  have hw : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg
    apply hv g
    funext r
    by_cases hr : j ≤ r
    · simp [Finset.sum_apply, hsupp _ r hr]
    · have := congrFun hg ⟨r.val, by rw [Fin.le_def] at hr; omega⟩
      simpa [w, Finset.sum_apply] using this
  have := hw.fintype_card_le_finrank
  simp at this

theorem elementaryDivisor_exponent_unique {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ξ : V} (hξ : Irreducible ξ)
    {n : ℕ} {a b : Fin n → ℕ} (ha : Antitone a) (hb : Antitone b) (Y W : GL (Fin n) V)
    (h : Matrix.diagonal (fun l => ξ ^ a l) * Y.val = W.val * Matrix.diagonal (fun l => ξ ^ b l)) : a = b := by
  funext j
  refine le_antisymm ?_ (elementaryDivisor_exponent_le hξ ha hb Y.val W.val (Matrix.isUnits_det_units Y) h j)
  have h' : Matrix.diagonal (fun l => ξ ^ b l) * (Y⁻¹).val = (W⁻¹).val * Matrix.diagonal (fun l => ξ ^ a l) := by
    calc Matrix.diagonal (fun l => ξ ^ b l) * (Y⁻¹).val
        = (W⁻¹).val * (W.val * Matrix.diagonal (fun l => ξ ^ b l)) * (Y⁻¹).val := by
          rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = (W⁻¹).val * (Matrix.diagonal (fun l => ξ ^ a l) * Y.val) * (Y⁻¹).val := by rw [h]
      _ = (W⁻¹).val * Matrix.diagonal (fun l => ξ ^ a l) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  exact elementaryDivisor_exponent_le hξ hb ha _ _ (Matrix.isUnits_det_units _) h' j

end ArtinAllFieldsProofs.GaloisActionBdRComponents
