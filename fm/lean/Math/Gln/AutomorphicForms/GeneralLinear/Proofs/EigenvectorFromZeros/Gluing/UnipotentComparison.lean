import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.ColumnLemmas

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingUnipotentInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.PieriColumnSwap GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.KirillovFinitePlaces

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem core (C : AdelicGLComponentProperties k (m + 1)) (sw : St_swap) (X : Dat k m) (hB : X.Bas)
    (I : (∀ γ g, X.A (rat γ * g) = X.A g ∧ X.B (rat γ * g) = X.B g) ∧ ∀ g κ, Near X.S 0 X.M κ →
      (HasLastRowZeroOffDiagonal (gv X.v κ) → X.A (g * κ) = X.A g) ∧ ((∀ i : Fin m, (gv X.v κ).val i.castSucc (Fin.last m) = 0) → X.B (g * κ) = X.B g))
    (AB : ∀ g ∈ Y1 X.S, X.A g = X.B g) {b r : Fin m → k} {y g' g'' κ κ' : G k (m + 1)} (hy : y ∈ Y1 X.S)
    (o' : Ofs X.S g') (o'' : Ofs X.S g'') (n : Near X.S 0 X.M κ) (n' : Near X.S 0 X.M κ')
    (e' : rat (row r) * y = g' * κ') (e : rat (col m b) * g' = g'' * κ) : X.B g' = X.B g'' := by
  have k1 : ∀ u ∈ X.S, gv u κ = gv u (rat (col m b)) := fun u hu => by
    have := congrArg (gv u) e
    rw [map_mul, map_mul, o' u hu, o'' u hu, mul_one, one_mul] at this; exact this.symm
  have k2 : ∀ u ∈ X.S, gv u κ' = gv u (rat (row r)) := fun u hu => by
    have := congrArg (gv u) e'
    rw [map_mul, map_mul, o' u hu, hy.2 u hu, mul_one, one_mul] at this; exact this.symm
  have bb : ∀ u ∈ X.S, ∀ i, ‖pv u (algebraMap k (Ad k) (b i))‖ ≤ ‖pv u X.M.val‖ := fun u hu i => by
    have := (n.2.2 u).2 i.castSucc (Fin.last m)
    rw [k1 u hu, Matrix.sub_apply, localComponent_rational_entry, col_cl, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne, sub_zero] at this
    exact this
  have rb : ∀ u ∈ X.S, ∀ i, ‖pv u (algebraMap k (Ad k) (r i))‖ ≤ ‖pv u X.M.val‖ := fun u hu i => by
    have := (n'.2.2 u).2 (Fin.last m) i.castSucc
    rw [k2 u hu, Matrix.sub_apply, localComponent_rational_entry, row_val, col_cl, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne', sub_zero] at this
    exact this
  set s := ∑ i, r i * b i with hs
  have sn : ∀ u ∈ X.S, ‖pv u (algebraMap k (Ad k) s)‖ < 1 := fun u hu => by
    have t0 := norm_nonneg (pv u X.M.val)
    have t1 := hB.deep u hu
    rw [hs, map_sum, map_sum]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg t0 t0) fun i _ => ?_).trans_lt
      (by nlinarith : ‖pv u X.M.val‖ * ‖pv u X.M.val‖ < 1)
    rw [map_mul, map_mul]; exact norm_mul_le_of_le (rb u hu i) (bb u hu i)
  have s1 : ∀ u ∈ X.S, ‖pv u (algebraMap k (Ad k) (1 + s))‖ = 1 := fun u hu => by
    rw [map_add, map_add, map_one, map_one]; exact one_add_norm (sn u hu)
  have ne : 1 + s ≠ 0 := fun h0 => by
    have := s1 _ hB.mem
    rw [h0, map_zero, map_zero, norm_zero] at this; exact zero_ne_one this
  obtain ⟨d, hd⟩ : ∃ d : kˣ, (d : k) * (1 + s) = 1 := ⟨Units.mk0 (1 + s)⁻¹ (inv_ne_zero ne), inv_mul_cancel₀ ne⟩
  have dn : ∀ u ∈ X.S, ‖pv u (algebraMap k (Ad k) (d : k))‖ = 1 := fun u hu => by
    have := congrArg (fun x => ‖pv u (algebraMap k (Ad k) x)‖) hd
    simp only [map_mul, norm_mul, s1 u hu, mul_one, map_one, norm_one] at this; exact this
  obtain ⟨h, -, E⟩ := sw k m b r d hd
  set γ₁ : GL (Fin (m + 1)) k := row (fun j => d * r j) * (blockScalarDiagonal (m + 1) d * up m.le_succ h) with h1
  have db : ∀ u ∈ X.S, ∀ i, ‖pv u (algebraMap k (Ad k) ((d : k) * b i))‖ ≤ ‖pv u X.M.val‖ := fun u hu i => by
    rw [map_mul, map_mul, norm_mul, dn u hu, one_mul]; exact bb u hu i
  obtain ⟨κ₃, i3, f3⟩ := C.ex 1 (fun u => if u ∈ X.S then gv u (rat (col m fun i => (d : k) * b i)) else 1) (by
    filter_upwards [X.S.finite_toSet.compl_mem_cofinite] with u hu
    rw [if_neg (by simpa using hu)]; exact one_mem _)
  have n3 : Near X.S 0 X.M κ₃ := near_of C hB.md.2.1 i3 (fun u hu => by rw [f3, if_neg (by simpa using hu)]) fun u => by
    by_cases hu : u ∈ X.S
    · rw [map_inv, f3, if_pos hu, ← map_inv, ← map_inv, col_inv]
      exact ⟨column_sub_one_entry_bound u _ (norm_nonneg _) (db u hu), column_sub_one_entry_bound u _ (norm_nonneg _) fun i => by
        rw [Pi.neg_apply, map_neg, map_neg, norm_neg]; exact db u hu i⟩
    · rw [map_inv, f3, if_neg hu]
      exact ⟨fun a c => by simp, fun a c => by simp⟩
  have n1 : Near X.S 0 X.M (κ * κ' * κ₃⁻¹) := near_mul C (near_mul C n n') (near_inv C n3)
  have g1 : gv X.v (κ * κ' * κ₃⁻¹) = gv X.v (rat γ₁) := by
    rw [map_mul, map_mul, map_inv, k1 _ hB.mem, k2 _ hB.mem, f3, if_pos hB.mem, ← map_mul, ← map_mul, E, map_mul, map_mul,
      mul_inv_cancel_right]
  have y3 : rat (col m fun i => (d : k) * b i) * y * κ₃⁻¹ ∈ Y1 X.S := by
    refine ⟨?_, fun u hu => ?_⟩
    · rw [map_mul, map_mul, map_inv, i3, inv_one, mul_one]; exact centreMirabolic_mul₂ (centreMirabolic_inf _) hy.1
    · rw [map_mul, map_mul, map_inv, f3, if_pos hu, hy.2 u hu, mul_one, mul_inv_cancel]
  have e6 : g'' * (κ * κ' * κ₃⁻¹) = rat γ₁ * (rat (col m fun i => (d : k) * b i) * y * κ₃⁻¹) := by
    rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc (rat _) g' κ', ← e', ← mul_assoc, ← map_mul, E, map_mul]
    simp only [mul_assoc]
  have c1 : X.B g' = X.B y := by
    rw [← ((I.2 g' κ' n').2 fun i => by rw [k2 _ hB.mem, localComponent_rational_entry, row_val, col_lc, map_zero, map_zero]), ← e', (I.1 _ _).2]
  have c2 : X.B g'' = X.B (rat (col m fun i => (d : k) * b i) * y * κ₃⁻¹) := by
    rw [← ((I.2 g'' _ n1).2 fun i => by rw [g1, localComponent_rational_entry, h1, row_mul_scalar_mul_last_column_eq_zero, map_zero, map_zero]), e6, (I.1 _ _).2]
  have c3 : X.A (rat (col m fun i => (d : k) * b i) * y * κ₃⁻¹) = X.A y := by
    rw [← ((I.2 _ κ₃ n3).1 (by rw [f3, if_pos hB.mem]; exact zp_localComponent_rat_col _ _)), inv_mul_cancel_right, (I.1 _ _).1]
  rw [c1, c2, ← AB _ y3, c3, AB _ hy]

end GeneralLinearForms.Proofs₂.GluingUnipotentInvariance
