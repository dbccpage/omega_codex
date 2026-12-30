import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerReduction.TupleReduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KummerTowerFixesReductions
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {E : PadicCoeffField p}

theorem psi_small (ψ : SpecialFibreComponents E) (a : OE E) (ha : ‖(a : Qp p)‖ < 1) : ψ a = 0 := by
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hp0) ha
  have hc : (a : Qp p) ^ k / p ∈ OE E := ⟨div_mem (pow_mem a.2.1 k) (natCast_mem E p), by
    rw [norm_div, norm_pow]; exact (div_le_one (norm_pos_iff.2 hp0)).2 hk.le⟩
  have e : a ^ k = (p : OE E) * ⟨_, hc⟩ := Subtype.ext (by
    change (a : Qp p) ^ k = (p : Qp p) * ((a : Qp p) ^ k / p)
    field_simp)
  have h0 : ψ a ^ k = 0 := by
    rw [← map_pow, e, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  exact pow_eq_zero_iff'.1 h0 |>.1

theorem psi_one (ψ : SpecialFibreComponents E) (r : GL (Fin n) (OE E))
    (hr : ∀ i j, ‖((r.val.map (OE E).val.toRingHom) - 1) i j‖ < 1) : r.val.map ψ = 1 := by
  ext i j
  have h := psi_small ψ (r.val i j - (1 : Matrix (Fin n) (Fin n) (OE E)) i j) (by
    have := hr i j
    simpa [Matrix.one_apply, apply_ite] using this)
  rw [map_sub, sub_eq_zero] at h
  rw [Matrix.map_apply, h, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem red_fix (Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p)) (r : GL (Fin n) (OE E)) (g : Γ p)
    (hY : r.val.map (algebraMap _ _) * Y.val.map (coeffTensorMap _ (σW g)) = Y.val)
    (hr : ∀ i j, ‖((r.val.map (OE E).val.toRingHom) - 1) i j‖ < 1) (ψ : SpecialFibreComponents E) :
    (Y.val.map (coeffTensorMap _ (σW g))).map (wittTensorReduction ψ) = Y.val.map (wittTensorReduction ψ) := by
  have e := congrArg (fun M => M.map (wittTensorReduction ψ)) hY
  simp only [Matrix.map_mul] at e
  have e1 : (r.val.map (algebraMap (OE E) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p))).map (wittTensorReduction ψ) = 1 := by
    have := psi_one ψ r hr
    ext i j
    have h1 := congrFun (congrFun this i) j
    simp only [Matrix.map_apply] at h1 ⊢
    rw [Algebra.TensorProduct.algebraMap_apply]
    simp [wittTensorReduction, h1, Matrix.one_apply]
  rw [e1, Matrix.one_mul] at e
  exact e

end ArtinAllFieldsProofs.KummerTowerFixesReductions
