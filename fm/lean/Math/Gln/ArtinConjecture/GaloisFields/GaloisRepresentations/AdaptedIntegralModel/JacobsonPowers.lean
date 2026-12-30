import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.ExtendedModel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open scoped Matrix Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section final
variable {p : ℕ} [Fact p.Prime]

theorem liftGL {n : ℕ} (S : Subring (Ql p)) (X : GL (Fin n) (Ql p)) (h1 : ∀ i j, X.val i j ∈ S)
    (h2 : ∀ i j, (X⁻¹).val i j ∈ S) : ∃ Y : GL (Fin n) S, Matrix.GeneralLinearGroup.map S.subtype Y = X := by
  let A : Matrix (Fin n) (Fin n) S := fun i j => ⟨X.val i j, h1 i j⟩
  let B : Matrix (Fin n) (Fin n) S := fun i j => ⟨(X⁻¹).val i j, h2 i j⟩
  have hA : A.map S.subtype = X.val := by ext i j; rfl
  have hB : B.map S.subtype = (X⁻¹).val := by ext i j; rfl
  have hinj : Function.Injective (fun M : Matrix (Fin n) (Fin n) S => M.map S.subtype) :=
    Matrix.map_injective Subtype.val_injective
  have hAB : A * B = 1 := hinj (by
    simp only; rw [Matrix.map_mul, hA, hB, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)])
  have hBA : B * A = 1 := hinj (by
    simp only; rw [Matrix.map_mul, hA, hB, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨⟨A, B, hAB, hBA⟩, Units.ext hA⟩

theorem map_invT {n : ℕ} {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (X : GL (Fin n) S) :
    Matrix.GeneralLinearGroup.map f (inverseTranspose₆ X) = inverseTranspose₆ (Matrix.GeneralLinearGroup.map f X) := Units.ext (by
  show ((inverseTranspose₆ X).val).map f = (inverseTranspose₆ (Matrix.GeneralLinearGroup.map f X)).val
  rw [invTranspose_val_eq_transpose_inv, invTranspose_val_eq_transpose_inv, ← map_inv]
  show ((X⁻¹).val)ᵀ.map f = ((X⁻¹).val.map f)ᵀ
  rw [Matrix.transpose_map])

theorem map_th {n : ℕ} {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (u : ℤˣ) (X : GL (Fin n) S) :
    Matrix.GeneralLinearGroup.map f (th u X) = th u (Matrix.GeneralLinearGroup.map f X) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [th_one]
  · simp [th_neg, map_invT]

theorem jac_eq (E : Cf p) : Ring.jacobson (OE E) = IsLocalRing.maximalIdeal (OE E) := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_antisymm (sInf_le (IsLocalRing.maximalIdeal.isMaximal _)) (le_sInf fun I hI => ?_)
  exact (IsLocalRing.eq_maximalIdeal hI).ge

theorem mem_jac {E : Cf p} {o : OE E} : o ∈ Ring.jacobson (OE E) ↔ ‖(o : Ql p)‖ < 1 := by
  rw [jac_eq, LocalLiftingRing.mem_lam]

theorem mem_jac_pow {E : Cf p} (hE : FiniteDimensional ℚ_[p] E) : ∃ c > (0 : ℝ), c < 1 ∧
    ∀ N : ℕ, ∀ o : OE E, ‖(o : Ql p)‖ ≤ c ^ N → o ∈ Ring.jacobson (OE E) ^ N := by
  obtain ⟨ϖ, hϖ0, hϖ1, hϖ⟩ := LocalLiftingRing.unif hE
  refine ⟨‖(ϖ : Ql p)‖, norm_pos_iff.2 hϖ0, hϖ1, fun N => ?_⟩
  induction N with
  | zero => intro o _; simp
  | succ N ih =>
    intro o ho
    have hlt : ‖(o : Ql p)‖ < 1 := ho.trans_lt (pow_lt_one₀ (norm_nonneg _) hϖ1 (Nat.succ_ne_zero N))
    obtain ⟨y, rfl⟩ := hϖ o hlt
    have hy : ‖((y : OE E) : Ql p)‖ ≤ ‖(ϖ : Ql p)‖ ^ N := by
      have : ‖((ϖ * y : OE E) : Ql p)‖ = ‖(ϖ : Ql p)‖ * ‖(y : Ql p)‖ := by
        rw [Subring.coe_mul, norm_mul]
      rw [this, pow_succ, mul_comm (‖(ϖ : Ql p)‖ ^ N)] at ho
      exact le_of_mul_le_mul_left ho (norm_pos_iff.2 hϖ0)
    rw [pow_succ, mul_comm]
    exact Ideal.mul_mem_mul (mem_jac.2 hϖ1) (ih y hy)
end final
end ArtinGaloisProofs.SchurConjugationElimination
