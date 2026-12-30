import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.IntertwiningOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis

section
variable {R : Type} [CommRing R] {n : ℕ}

theorem simpleRootElement_val (i : ℕ) (y : R) : (uI i y : GL (Fin n) R).val = of fun a b : Fin n => if a = b then 1 else if a.val = i ∧ b.val = i + 1 then y else 0 := by
  have hu : IsUnit (of fun a b : Fin n => if a = b then (1 : R) else if a.val = i ∧ b.val = i + 1 then y else 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp
    · intro a b (hab : b < a)
      have : b.val < a.val := hab
      simp only [of_apply]
      rw [if_neg (by rintro rfl; omega), if_neg (by omega)]
  unfold uI mkG
  rw [dif_pos hu]; rfl

theorem simpleRootElement_unipotent (i : ℕ) (y : R) : Uni (uI i y : GL (Fin n) R) := by
  intro a b hab
  have : b.val ≤ a.val := hab
  rw [simpleRootElement_val, of_apply]
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

theorem simpleRootElement_mul (i : ℕ) (y z : R) : (uI i y * uI i z : GL (Fin n) R) = uI i (y + z) := by
  set N : R → Matrix (Fin n) (Fin n) R := fun w => of fun a b : Fin n => if a.val = i ∧ b.val = i + 1 then w else 0 with hN
  have hv : ∀ w, (uI i w : GL (Fin n) R).val = 1 + N w := by
    intro w
    ext a b
    rw [simpleRootElement_val, Matrix.add_apply, one_apply]
    simp only [hN, of_apply]
    split_ifs with h1 h2
    · subst h1; omega
    all_goals simp
  have h0 : N y * N z = 0 := by
    ext a b
    rw [mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [hN, of_apply]
    split_ifs with h1 h2
    · omega
    all_goals simp
  have ha : N (y + z) = N y + N z := by
    ext a b
    simp only [hN, of_apply, Matrix.add_apply]
    split_ifs <;> simp
  apply Units.ext
  rw [Units.val_mul, hv, hv, hv, ha]
  calc (1 + N y) * (1 + N z) = 1 + (N y + N z) + N y * N z := by noncomm_ring
    _ = _ := by rw [h0, add_zero]

theorem simpleRootElement_inv (i : ℕ) (y : R) : (uI i y : GL (Fin n) R)⁻¹ = uI i (-y) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [simpleRootElement_mul, add_neg_cancel]
  ext a b
  rw [simpleRootElement_val]; simp [one_apply]

theorem continuous_simpleRootElement [TopologicalSpace R] [IsTopologicalRing R] (i : ℕ) : Continuous fun y : R => (uI i y : GL (Fin n) R) := by
  have h : Continuous fun y : R => (uI i y : GL (Fin n) R).val := by
    simp only [simpleRootElement_val]
    refine continuous_matrix fun a b => ?_
    simp only [of_apply]
    split_ifs
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  have : (fun y : R => ((uI i y : GL (Fin n) R)⁻¹).val) = fun y => (uI i (-y) : GL (Fin n) R).val := by
    funext y; rw [simpleRootElement_inv]
  show Continuous fun y : R => ((uI i y : GL (Fin n) R)⁻¹).val
  rw [this]
  exact h.comp continuous_neg

theorem uI_val_eq_one_add_single {i : ℕ} (hi : i + 1 < n) (y : R) : (uI i y : GL (Fin n) R).val = 1 + Matrix.single (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ y := by
  ext a b
  rw [simpleRootElement_val, Matrix.add_apply, one_apply, Matrix.single_apply, of_apply]
  by_cases h1 : a = b
  · subst h1
    rw [if_pos rfl, if_pos rfl, if_neg, add_zero]
    rintro ⟨e1, e2⟩
    have := congrArg Fin.val e1; have := congrArg Fin.val e2; simp at *; omega
  · rw [if_neg h1, if_neg h1, zero_add]
    refine if_congr ?_ rfl rfl
    simp only [Fin.ext_iff]
    constructor <;> rintro ⟨e1, e2⟩ <;> exact ⟨e1.symm, e2.symm⟩

theorem perm_toMatrix_apply_eq_ite (σ : Equiv.Perm (Fin n)) (a b : Fin n) : (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) a b = if σ a = b then 1 else 0 := by
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

theorem simpleReflection_val_eq_swap {i : ℕ} (hi : i + 1 < n) : (sI i : GL (Fin n) R).val = (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩).toPEquiv.toMatrix := by
  have he : (of fun a b : Fin n => if (a.val = i ∧ b.val = i + 1) ∨ (a.val = i + 1 ∧ b.val = i) ∨ (a = b ∧ a.val ≠ i ∧ a.val ≠ i + 1) then (1 : R) else 0)
      = (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩).toPEquiv.toMatrix := by
    ext a b
    rw [perm_toMatrix_apply_eq_ite, of_apply]
    refine if_congr ?_ rfl rfl
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp only [Fin.ext_iff] at * <;> omega
  have hu : IsUnit (of fun a b : Fin n => if (a.val = i ∧ b.val = i + 1) ∨ (a.val = i + 1 ∧ b.val = i) ∨ (a = b ∧ a.val ≠ i ∧ a.val ≠ i + 1) then (1 : R) else 0) := by
    rw [he]
    refine IsUnit.of_mul_eq_one (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩).toPEquiv.toMatrix ?_
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext a b
    rw [submatrix_apply, perm_toMatrix_apply_eq_ite, Equiv.swap_apply_self, one_apply]; rfl
  unfold sI mkG
  rw [dif_pos hu]; exact he

theorem sI_val_mul_apply_eq_swap {i : ℕ} (hi : i + 1 < n) (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    ((sI i : GL (Fin n) R).val * M) a b = M (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ a) b := by
  rw [simpleReflection_val_eq_swap hi, PEquiv.toMatrix_toPEquiv_mul]; rfl

theorem mul_simpleReflection_apply {i : ℕ} (hi : i + 1 < n) (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (M * (sI i : GL (Fin n) R).val) a b = M a (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ b) := by
  rw [simpleReflection_val_eq_swap hi, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_swap]; rfl

theorem simpleReflection_mul_self₂ {i : ℕ} (hi : i + 1 < n) : (sI i * sI i : GL (Fin n) R) = 1 := by
  ext a b
  rw [Units.val_mul, sI_val_mul_apply_eq_swap hi, simpleReflection_val_eq_swap hi, perm_toMatrix_apply_eq_ite, Equiv.swap_apply_self, Units.val_one, one_apply]

theorem sI_inv_eq_self {i : ℕ} (hi : i + 1 < n) : (sI i : GL (Fin n) R)⁻¹ = sI i := inv_eq_of_mul_eq_one_right (simpleReflection_mul_self₂ hi)

theorem conj_uni {i : ℕ} (hi : i + 1 < n) (z : GL (Fin n) R) (hz : Uni z) (h0 : z.val ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 0) : Uni (sI i * z * sI i) := by
  intro a b hab
  have hab' : b.val ≤ a.val := hab
  rw [Units.val_mul, Units.val_mul, mul_simpleReflection_apply hi, sI_val_mul_apply_eq_swap hi]
  by_cases e : a = b
  · subst e; rw [if_pos rfl, hz _ _ le_rfl, if_pos rfl]
  rw [if_neg e]
  have e' : a.val ≠ b.val := fun h => e (Fin.ext h)
  by_cases h1 : a.val = i + 1 ∧ b.val = i
  · have ea : a = ⟨i + 1, hi⟩ := Fin.ext h1.1
    have eb : b = ⟨i, by omega⟩ := Fin.ext h1.2
    rw [ea, eb, Equiv.swap_apply_right, Equiv.swap_apply_left, h0]
  · have hne : Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ a ≠ Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ b := fun h => e ((Equiv.swap _ _).injective h)
    rw [hz _ _ ?_, if_neg hne]
    rw [Fin.le_def, Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

theorem ent {i : ℕ} (hi : i + 1 < n) (y : GL (Fin n) R) (hy : Uni y) (w c : R) :
    (uI i w * y * uI i c : GL (Fin n) R).val ⟨i, by omega⟩ ⟨i + 1, hi⟩ = y.val ⟨i, by omega⟩ ⟨i + 1, hi⟩ + w + c := by
  have h1 : y.val ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ = 1 := by rw [hy _ _ le_rfl, if_pos rfl]
  have h2 : y.val ⟨i, by omega⟩ ⟨i, by omega⟩ = 1 := by rw [hy _ _ le_rfl, if_pos rfl]
  have h3 : y.val ⟨i + 1, hi⟩ ⟨i, by omega⟩ = 0 := by
    rw [hy _ _ (by rw [Fin.le_def]; simp), if_neg (by simp [Fin.ext_iff])]
  rw [Units.val_mul, Units.val_mul, uI_val_eq_one_add_single hi, uI_val_eq_one_add_single hi, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.add_apply,
    Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, Matrix.add_apply, Matrix.single_mul_apply_same, h1, h2, h3]
  ring

theorem m1 (M : ReductionTheory.MatApi R n) {i : ℕ} (hi : i + 1 < n) (y : GL (Fin n) R) (hy : Uni y) (w : R) :
    ∃ y' : GL (Fin n) R, Uni y' ∧ sI i * uI i w * y = y' * (sI i * uI i (w + y.val ⟨i, by omega⟩ ⟨i + 1, hi⟩)) := by
  have um : ∀ g h : GL (Fin n) R, Uni g → Uni h → Uni (g * h) := fun g h hg hh => ((M.z0 _).1).2 ((M.qs 0).2.1 g h ((M.z0 g).1.1 hg) ((M.z0 h).1.1 hh))
  refine ⟨sI i * uI i w * y * (sI i * uI i (w + y.val ⟨i, by omega⟩ ⟨i + 1, hi⟩))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩
  have : sI i * uI i w * y * (sI i * uI i (w + y.val ⟨i, by omega⟩ ⟨i + 1, hi⟩))⁻¹ = sI i * (uI i w * y * uI i (-(w + y.val ⟨i, by omega⟩ ⟨i + 1, hi⟩))) * sI i := by
    rw [_root_.mul_inv_rev, simpleRootElement_inv, sI_inv_eq_self hi]; simp only [mul_assoc]
  rw [this]
  refine conj_uni hi _ (um _ _ (um _ _ (simpleRootElement_unipotent _ _) hy) (simpleRootElement_unipotent _ _)) ?_
  rw [ent hi y hy]; ring

theorem m2 {i : ℕ} (hi : i + 1 < n) (τ : Fin n → Rˣ) (w : R) :
    (sI i * uI i w * dg τ : GL (Fin n) R) = dg (τ ∘ Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩) * (sI i * uI i (w * τ ⟨i + 1, hi⟩ * ((τ ⟨i, by omega⟩)⁻¹ : Rˣ))) := by
  have h1 : (uI i w * dg τ : GL (Fin n) R) = dg τ * uI i (w * τ ⟨i + 1, hi⟩ * ((τ ⟨i, by omega⟩)⁻¹ : Rˣ)) := by
    ext a b
    rw [Units.val_mul, Units.val_mul]
    show ((uI i w : GL (Fin n) R).val * diagonal fun i => (τ i : R)) a b = ((diagonal fun i => (τ i : R)) * (uI i _ : GL (Fin n) R).val) a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, simpleRootElement_val, simpleRootElement_val, of_apply, of_apply]
    by_cases e : a = b
    · subst e; simp [mul_comm]
    rw [if_neg e, if_neg e]
    by_cases e2 : a.val = i ∧ b.val = i + 1
    · have ea : a = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext e2.1
      have eb : b = ⟨i + 1, hi⟩ := Fin.ext e2.2
      rw [if_pos e2, if_pos e2, ea, eb]
      calc w * (τ ⟨i + 1, hi⟩ : R) = ((τ ⟨i, by omega⟩ : R) * ((τ ⟨i, by omega⟩)⁻¹ : Rˣ)) * (w * τ ⟨i + 1, hi⟩) := by rw [Units.mul_inv, one_mul]
        _ = _ := by ring
    · rw [if_neg e2, if_neg e2]; simp
  have h2 : (sI i * dg τ : GL (Fin n) R) = dg (τ ∘ Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩) * sI i := by
    ext a b
    rw [Units.val_mul, Units.val_mul, sI_val_mul_apply_eq_swap hi]
    show (diagonal fun i => (τ i : R)) _ b = ((diagonal fun l => ((τ ∘ Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩) l : R)) * (sI i : GL (Fin n) R).val) a b
    rw [Matrix.diagonal_mul, simpleReflection_val_eq_swap hi, perm_toMatrix_apply_eq_ite, diagonal_apply]
    simp only [Function.comp]
    split_ifs <;> simp
  rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
end

end GeneralLinearForms.Proofs₂.LocalIntertwiningEquivariance
