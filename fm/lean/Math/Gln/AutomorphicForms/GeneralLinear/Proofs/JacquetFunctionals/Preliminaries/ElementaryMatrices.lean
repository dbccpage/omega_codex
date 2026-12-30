import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.NilpotentTaylor

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ElementaryMatrixExponentials
open GeneralLinearForms.Proofs₂.NilpotentTaylorExpansion GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem ex_single (a b : Fin n) (z : 𝕜) (h : a ≠ b) : (ex (single a b z)).val = 1 + single a b z := by
  have : (ex (single a b z)).val = NormedSpace.exp (single a b z) := IsUnit.unit_spec _
  rw [this, exp_sq_zero _ (Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h) _)]

theorem mul_ex (y : GL (Fin n) 𝕜) (a b : Fin n) (z : 𝕜) (h : a ≠ b) (i j : Fin n) : (y * ex (single a b z)).val i j = y.val i j + if j = b then y.val i a * z else 0 := by
  rw [Units.val_mul, ex_single a b z h, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hj : j = b
  · subst hj
    rw [if_pos rfl, Finset.sum_eq_single a]
    · simp
    · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
    · simp
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun c _ => by simp [Matrix.single_apply, Ne.symm hj]

theorem ex_cancel (a b : Fin n) (z : 𝕜) (h : a ≠ b) : ex (single a b (-z)) * ex (single a b z) = 1 := by
  apply Units.ext
  rw [Units.val_mul, ex_single _ _ _ h, ex_single _ _ _ h, add_mul, mul_add, mul_add, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h)]
  ext i j
  simp only [Matrix.add_apply, Matrix.single_apply, mul_one, one_mul, Matrix.zero_apply, add_zero]
  split_ifs <;> simp

def rk (a b : Fin n) : ℕ := (finProdFinEquiv (b, a)).val

theorem gen (P : GL (Fin n) 𝕜 → Prop) (h1 : P 1) (hs : ∀ y (a b : Fin n) (z : 𝕜), a < b → P y → P (y * ex (single a b z))) :
    ∀ m : ℕ, ∀ y : GL (Fin n) 𝕜, Uni y → (∀ a b : Fin n, a < b → m ≤ rk a b → y.val a b = 0) → P y := by
  intro m
  induction m with
  | zero =>
    intro y hy h0
    have : y = 1 := by
      apply Units.ext
      ext a b
      rcases lt_or_ge a b with h | h
      · rw [h0 a b h (Nat.zero_le _)]; simp [Matrix.one_apply, h.ne]
      · rw [hy a b h]; simp [Matrix.one_apply]
    rw [this]; exact h1
  | succ m ih =>
    intro y hy h0
    by_cases hex : ∃ a b : Fin n, a < b ∧ rk a b = m
    · obtain ⟨a, b, hab, hr⟩ := hex
      set z := y.val a b with hz
      set y' := y * ex (single a b (-z)) with hy'
      have hU : Uni y' := by
        intro i j hji
        rw [hy', mul_ex _ _ _ _ hab.ne, hy i j hji]
        by_cases hj : j = b
        · subst hj
          have : a < i := lt_of_lt_of_le hab hji
          rw [if_pos rfl, hy i a this.le, if_neg this.ne']; simp
        · rw [if_neg hj, add_zero]
      have hz' : ∀ i j : Fin n, i < j → m ≤ rk i j → y'.val i j = 0 := by
        intro i j hij hm
        rw [hy', mul_ex _ _ _ _ hab.ne]
        rcases Nat.lt_or_ge m (rk i j) with h | h
        · rw [h0 i j hij h]
          by_cases hj : j = b
          · subst hj
            have hia : a < i := by
              have e1 : rk i j = i.val + n * j.val := by simp [rk, finProdFinEquiv]
              have e2 : rk a j = a.val + n * j.val := by simp [rk, finProdFinEquiv]
              rw [← hr, e1, e2] at h
              exact Fin.lt_def.mpr (by linarith)
            rw [if_pos rfl, hy i a hia.le, if_neg hia.ne']; simp
          · rw [if_neg hj, add_zero]
        · have he : rk i j = rk a b := by rw [hr]; exact le_antisymm h hm
          have hp : (j, i) = (b, a) := finProdFinEquiv.injective (Fin.ext he)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rw [if_pos rfl, hy i i le_rfl, if_pos rfl, one_mul, ← hz]; ring
      have hP := hs y' a b z hab (ih y' hU hz')
      have : y' * ex (single a b z) = y := by rw [hy', mul_assoc, ex_cancel _ _ _ hab.ne, mul_one]
      rwa [this] at hP
    · refine ih y hy fun a b hab hm => h0 a b hab ?_
      rcases Nat.lt_or_ge m (rk a b) with h | h
      · exact h
      · exact absurd ⟨a, b, hab, le_antisymm h hm⟩ hex

theorem main : ElementaryMatricesGenerateUnipotent := by
  intro 𝕜 _ n
  refine ⟨fun a b z h => ex_single a b z h, fun P h1 hs y hy => ?_⟩
  refine gen P h1 hs (n * n) y hy fun a b _ hm => ?_
  exact absurd hm (not_le.mpr (finProdFinEquiv (b, a)).2)

end GeneralLinearForms.Proofs₂.ElementaryMatrixExponentials
