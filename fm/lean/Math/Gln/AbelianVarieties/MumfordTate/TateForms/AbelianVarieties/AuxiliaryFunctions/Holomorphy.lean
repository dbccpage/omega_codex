import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.TensorTransport

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
variable {T : Type} {ν r p j : ℕ} [Fact p.Prime]

variable {S : Sys (g + g) ν r} {ψ₀ ψ ψ' : T → Ten (ZMod (p ^ ν)) J (g + g)} {e : Fin r → ℤ}
  {X X' : Co g} {Q : ℝ}
theorem Sys.IsAdmissibleSystem₂.mono (h : S.IsAdmissibleSystem₂ p Q) {Q' : ℝ} (k : Q ≤ Q') : S.IsAdmissibleSystem₂ p Q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3.trans k, h4.trans k, fun i s β => (h5 i s β).trans k,
    h6.trans (Real.exp_le_exp.2 k)⟩
theorem Sys.auxiliaryFunction_smul (c : ℂ) :
    S.fe j ψ₀ e (c • X) ψ = c ^ (5 * (g + g) * ν * S.D) * S.fe j ψ₀ e X ψ := by
  have hv : ∀ i, S.fv j ψ₀ i (c • X) ψ = c ^ (5 * (g + g) * ν * S.D) * S.fv j ψ₀ i X ψ := by
    intro i
    unfold Sys.fv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [prod_sum_mul_const_mul, mul_pow, ← pow_mul]
    congr 2
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  unfold Sys.fe
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hv]; ring
theorem Sys.auxiliaryFunction_bound₂ (g p : ℕ) [Fact p.Prime] : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν r j : ℕ) (S : Sys (g + g) ν r)
    (ψ₀ ψ : T → Ten (ZMod (p ^ ν)) J (g + g)) (e : Fin r → ℤ) (X : Co g) (Q L : ℝ), S.IsAdmissibleSystem₂ p Q → 1 ≤ Q →
    1 ≤ L → (∀ i, |e i| ≤ 1) →
    ((∀ β x, ‖X β x‖ ≤ Real.exp L) → ‖S.fe j ψ₀ e X ψ‖ ≤ Real.exp (C * Q ^ 3 * L) ∧
      ∀ i, ‖S.fv j ψ₀ i X ψ‖ ≤ Real.exp (C * Q ^ 3 * L)) ∧
    ((∀ β m, IsSmallAlgebraicInteger (Real.exp L) (X β (rr (p ^ ν) m))) →
      IsSmallAlgebraicInteger (Real.exp (C * Q ^ 3 * L)) (S.fe j ψ₀ e X ψ)) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  refine ⟨1 + 4 * g ^ 2 * Real.log p + 10 * g * (2 * g * Real.log 4 + 2), ?_, ?_⟩
  · have := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp1)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    positivity
  intro ν r j S ψ₀ ψ e X Q L hS hQ hL he
  obtain ⟨-, -, hν, hD, ha, hr⟩ := hS
  have hcardM : (Fintype.card (Mat (ZMod (p ^ ν)) (g + g)) : ℝ) =
      ((p : ℝ) ^ ν) ^ ((g + g) * (g + g)) := by
    simp [Matrix, ZMod.card, pow_mul]
  have hcardC : (Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) = (4 : ℝ) ^ (g + g) := by simp
  have hcardS : Fintype.card (Fin ν × Fin (g + g) × Fin 5) = ν * ((g + g) * 5) := by simp
  have key := real_bound_le_exp_mul_cube g p ν S.D hp1 hQ hL hν hD
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hEL : (0 : ℝ) ≤ Real.exp L := (Real.exp_pos L).le
  have hEQ : 1 ≤ Real.exp Q := Real.one_le_exp (by linarith)
  have hHv0 : (0 : ℝ) ≤ (Fintype.card (Mat (ZMod (p ^ ν)) (g + g)) : ℝ) *
      (((Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * Real.exp L)) ^
        Fintype.card (Fin ν × Fin (g + g) × Fin 5)) ^ S.D := by positivity
  have hfe : (r : ℝ) * ((Fintype.card (Mat (ZMod (p ^ ν)) (g + g)) : ℝ) *
      (((Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * Real.exp L)) ^
        Fintype.card (Fin ν × Fin (g + g) × Fin 5)) ^ S.D) ≤
      Real.exp ((1 + 4 * g ^ 2 * Real.log p + 10 * g * (2 * g * Real.log 4 + 2)) * Q ^ 3 * L) := by
    refine (mul_le_mul_of_nonneg_right hr hHv0).trans ?_
    rw [hcardM, hcardC, hcardS]; exact key
  have hfv : (Fintype.card (Mat (ZMod (p ^ ν)) (g + g)) : ℝ) *
      (((Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * Real.exp L)) ^
        Fintype.card (Fin ν × Fin (g + g) × Fin 5)) ^ S.D ≤
      Real.exp ((1 + 4 * g ^ 2 * Real.log p + 10 * g * (2 * g * Real.log 4 + 2)) * Q ^ 3 * L) := by
    refine (le_mul_of_one_le_left hHv0 hEQ).trans ?_
    rw [hcardM, hcardC, hcardS]; exact key
  refine ⟨fun hX => ?_, fun hX => ?_⟩
  · have hv := fun i => norm_auxiliaryCoordinate_le (j := j) S ψ₀ ψ i X hQ0 hEL (fun s β => ha i s β)
      (fun β m => hX β _)
    refine ⟨?_, fun i => (hv i).trans hfv⟩
    unfold Sys.fe
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((Fintype.card (Mat (ZMod (p ^ ν)) (g + g)) : ℝ) *
      (((Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * Real.exp L)) ^
        Fintype.card (Fin ν × Fin (g + g) × Fin 5)) ^ S.D) fun i _ => ?_).trans ?_)
    · rw [norm_mul]
      have h1 : ‖((e i : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast he i
      exact (mul_le_mul h1 (hv i) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact hfe
  · have hv := fun i => small_auxiliaryCoordinate (j := j) S ψ₀ ψ i X hQ0 hEL (fun s β => ha i s β)
      (fun β m => hX β m)
    unfold Sys.fe
    refine (IsSmallAlgebraicInteger.sum _ (H := fun _ => 1 * ((Fintype.card (Mat (ZMod (p ^ ν)) (g + g)) : ℝ) *
      (((Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * Real.exp L)) ^
        Fintype.card (Fin ν × Fin (g + g) × Fin 5)) ^ S.D)) fun i _ => ?_).mono ?_
    · refine IsSmallAlgebraicInteger.mul ⟨aut_int _, fun σ => ?_⟩ (hv i)
      rw [map_intCast, Complex.norm_intCast]; exact_mod_cast he i
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]; exact hfe
theorem Sys.auxiliaryFunction_conj (hS : S.IsAdmissibleSystem₂ p Q) {σ : ℂ ≃+* ℂ} (hσ : σ I = I) (hX : AuxiliaryFunctionProperty X') {U : Mat ℤ (g + g)}
    (h : ∀ β m, σ (X β (rr (p ^ ν) m)) = X' β (rr (p ^ ν) (U *ᵥ m)))
    (hU : Carries j ψ ψ' (U.map (↑))) : σ (S.fe j ψ₀ e X ψ) = S.fe j ψ₀ e X' ψ' := by
  classical
  obtain ⟨-, ⟨t, ht⟩, -⟩ := hS
  obtain ⟨V, hVU, hUV⟩ := exists_inverse_of_carries hU
  have hV := carries_inv hU hUV
  have hga : ∀ z : GaussianInt, σ (z : ℂ) = z := fun z => by
    rw [GaussianInt.toComplex_def, map_add, map_mul, map_intCast, map_intCast, hσ]
  unfold Sys.fe
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_intCast]
  congr 1
  unfold Sys.fv
  rw [map_sum]
  refine Finset.sum_nbij' (fun α => U.map (↑) * α) (fun β => V * β) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    exact carries_mul₂ hα hU
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    exact carries_mul₂ hβ hV
  · intro α _; rw [← Matrix.mul_assoc, hVU, Matrix.one_mul]
  · intro β _; rw [← Matrix.mul_assoc, hUV, Matrix.one_mul]
  · intro α _
    simp only [map_pow, map_prod, map_sum, map_mul, hga, h]
    congr 1
    exact prod_sum_ratVector_mulVec_eq_mul_of_quasiPeriodic S i hX ht U α
theorem Sys.holomorphic_auxiliaryFunction : Hol fun M => S.fe j ψ₀ e (X0 (per M)) ψ := by
  refine ⟨fun T hT => ?_, fun T T' _ hs => by simp only [hs.per_eq]⟩
  have hb : ∀ β x, DifferentiableAt ℂ
      (fun M : Fin (g + g) → Fin (g + g) → ℂ => X0 (per (of M)) β x) (of.symm T) := by
    intro β x
    simp only [X0, tr]
    exact ((holomorphic_thetaSeries_period _).1 T hT).const_mul _
  unfold Sys.fe Sys.fv
  exact DifferentiableAt.fun_sum fun i _ => ((DifferentiableAt.fun_sum fun α _ =>
    (differentiableAt_finset_prod_complex _ _ _ fun s _ => DifferentiableAt.fun_sum fun β _ =>
      (hb β _).const_mul _).pow _).const_mul _)
theorem Sys.auxiliaryCoordinate_differentiableAt {H : ℝ} (hH : 0 ≤ H) {Ω : Mat ℂ g} (h : Reg H Ω) (τ i) :
    DifferentiableAt ℂ (fun M : Fin g → Fin g → ℂ => S.fv j ψ₀ i (tw τ (of M)) ψ) (of.symm Ω) := by
  have hb : ∀ β x, DifferentiableAt ℂ
      (fun M : Fin g → Fin g → ℂ => tw τ (of M) β x) (of.symm Ω) := by
    intro β x
    simp only [tw, X0, tr, Pi.smul_apply, smul_eq_mul]
    exact ((thetaSeries_differentiableAt hH h _).const_mul _).const_mul _
  unfold Sys.fv
  exact DifferentiableAt.fun_sum fun α _ =>
    (differentiableAt_finset_prod_complex _ _ _ fun s _ => DifferentiableAt.fun_sum fun β _ =>
      (hb β _).const_mul _).pow _

end MumfordTateTateForms
