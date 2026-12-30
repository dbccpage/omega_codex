import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.UnipotentComparison

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingRationalInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.PieriColumnSwap GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.KirillovFinitePlaces GeneralLinearForms.Proofs₂.GluingUnipotentInvariance

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem column_mul_last_column_castSucc_eq_zero {R : Type} [Field R] (γ : GL (Fin (m + 1)) R) (hd : γ.val (Fin.last m) (Fin.last m) ≠ 0) (i : Fin m) :
    ((col m (-fun i : Fin m => γ.val i.castSucc (Fin.last m) / γ.val (Fin.last m) (Fin.last m)) : GL (Fin (m + 1)) R) * γ).val i.castSucc (Fin.last m) = 0 := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, col_cl]
  simp only [col_cc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.neg_apply]
  field_simp
  ring

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → St_inv → St_dec → SeriesGluingCompatibility → St_glue := by
  intro _ cmp inv _ glU k _ _ m X hB hc AB γ g₁ g₂ κ o₁ o₂ n e
  have C := cmp k (m + 1)
  have I := inv k m X hB
  have k1 : ∀ u ∈ X.S, gv u κ = gv u (rat γ) := fun u hu => by
    have := congrArg (gv u) e
    rw [map_mul, map_mul, o₁ u hu, o₂ u hu, mul_one, one_mul] at this; exact this.symm
  set d := γ.val (Fin.last m) (Fin.last m) with hd
  have dn : ∀ u ∈ X.S, ‖pv u (algebraMap k (Ad k) d)‖ = 1 := fun u hu => by
    have h1 := (n.2.2 u).2 (Fin.last m) (Fin.last m)
    rw [k1 u hu, Matrix.sub_apply, localComponent_rational_entry, Matrix.one_apply_eq] at h1
    have h2 : ‖pv u (algebraMap k (Ad k) d) - 1‖ < 1 := h1.trans_lt (hB.deep u hu)
    have := one_add_norm h2
    rwa [add_sub_cancel] at this
  have d0 : d ≠ 0 := fun h0 => by
    have := dn _ hB.mem
    rw [h0, map_zero, map_zero, norm_zero] at this; exact zero_ne_one this
  set b : Fin m → k := fun i => γ.val i.castSucc (Fin.last m) / d with hb
  have bb : ∀ u ∈ X.S, ∀ i, ‖pv u (algebraMap k (Ad k) (b i))‖ ≤ ‖pv u X.M.val‖ := fun u hu i => by
    have h1 := (n.2.2 u).2 i.castSucc (Fin.last m)
    rw [k1 u hu, Matrix.sub_apply, localComponent_rational_entry, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne, sub_zero] at h1
    have e2 : γ.val i.castSucc (Fin.last m) = b i * d := by rw [hb]; field_simp
    rw [e2, map_mul, map_mul, norm_mul, dn u hu, mul_one] at h1; exact h1
  obtain ⟨κ₃, i3, f3⟩ := C.ex 1 (fun u => if u ∈ X.S then gv u (rat (col m b)) else 1) (by
    filter_upwards [X.S.finite_toSet.compl_mem_cofinite] with u hu
    rw [if_neg (by simpa using hu)]; exact one_mem _)
  have n3 : Near X.S 0 X.M κ₃ := near_of C hB.md.2.1 i3 (fun u hu => by rw [f3, if_neg (by simpa using hu)]) fun u => by
    by_cases hu : u ∈ X.S
    · rw [map_inv, f3, if_pos hu, ← map_inv, ← map_inv, col_inv]
      exact ⟨column_sub_one_entry_bound u _ (norm_nonneg _) (bb u hu), column_sub_one_entry_bound u _ (norm_nonneg _) fun i => by
        rw [Pi.neg_apply, map_neg, map_neg, norm_neg]; exact bb u hu i⟩
    · rw [map_inv, f3, if_neg hu]
      exact ⟨fun a c => by simp, fun a c => by simp⟩
  have n' : Near X.S 0 X.M (κ₃⁻¹ * κ) := near_mul C (near_inv C n3) n
  set γ₁ : GL (Fin (m + 1)) k := (col m b)⁻¹ * γ with h1
  have g1 : ∀ u ∈ X.S, gv u (κ₃⁻¹ * κ) = gv u (rat γ₁) := fun u hu => by
    rw [map_mul, map_inv, f3, if_pos hu, k1 u hu, h1, map_mul, map_mul, map_inv, map_inv]
  have o' : Ofs X.S (rat γ₁ * g₁ * (κ₃⁻¹ * κ)⁻¹) := fun u hu => by
    rw [map_mul, map_mul, map_inv, g1 u hu, o₁ u hu, mul_one, mul_inv_cancel]
  have c1 : X.B g₁ = X.B (rat γ₁ * g₁ * (κ₃⁻¹ * κ)⁻¹) := by
    rw [← ((I.2 (rat γ₁ * g₁ * (κ₃⁻¹ * κ)⁻¹) _ n').2 fun i => by
      rw [g1 _ hB.mem, localComponent_rational_entry, h1, col_inv, column_mul_last_column_castSucc_eq_zero γ d0 i, map_zero, map_zero]), inv_mul_cancel_right, (I.1 _ _).2]
  rw [c1]
  refine glU k m X hB hc AB b _ g₂ κ₃ o' o₂ n3 ?_
  rw [← mul_assoc, ← mul_assoc, ← map_mul, h1, mul_inv_cancel_left, e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

end GeneralLinearForms.Proofs₂.GluingRationalInvariance
