import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthThreeStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.SenOperatorDepthTwo Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Magnus

variable {V : Type} [Group V] [TopologicalSpace V] {g : ℕ} {gen : Fin g × Fin 2 → V}
  {μ : V → List (Fin (g * 2)) → ℤ_[p]} (hM : isMagnusSeries p gen μ)
include hM

theorem magnus_singleton_mul (u v : V) (k : Fin (g * 2)) : μ (u * v) [k] = μ u [k] + μ v [k] := by
  have hu := hM.2.1 u
  have hv := hM.2.1 v
  rw [hM.2.2.1]
  simp [wordSeriesMul, Finset.sum_range_succ, hu, hv]
  ring

theorem magnus_pair_mul (u v : V) (k l : Fin (g * 2)) :
    μ (u * v) [k, l] = μ u [k, l] + μ u [k] * μ v [l] + μ v [k, l] := by
  have hu := hM.2.1 u
  have hv := hM.2.1 v
  rw [hM.2.2.1]
  simp [wordSeriesMul, Finset.sum_range_succ, hu, hv]
  ring

theorem magnus_one_letter_eq_zero (k : Fin (g * 2)) : μ 1 [k] = 0 := by
  have := magnus_singleton_mul hM 1 1 k
  rw [mul_one] at this
  linear_combination -this

theorem magnus_one_pair_eq_zero (k l : Fin (g * 2)) : μ 1 [k, l] = 0 := by
  have := magnus_pair_mul hM 1 1 k l
  rw [mul_one, magnus_one_letter_eq_zero hM, zero_mul] at this
  linear_combination -this

theorem magnus_singleton_inv (v : V) (k : Fin (g * 2)) : μ v⁻¹ [k] = -μ v [k] := by
  have := magnus_singleton_mul hM v v⁻¹ k
  rw [mul_inv_cancel, magnus_one_letter_eq_zero hM] at this
  linear_combination -this

theorem magnus_pair_inv (v : V) (k l : Fin (g * 2)) :
    μ v⁻¹ [k, l] = -μ v [k, l] + μ v [k] * μ v [l] := by
  have := magnus_pair_mul hM v v⁻¹ k l
  rw [mul_inv_cancel, magnus_one_pair_eq_zero hM, magnus_singleton_inv hM] at this
  linear_combination -this

theorem magnus_singleton_commutator (a b : V) (k : Fin (g * 2)) : μ (a * b * a⁻¹ * b⁻¹) [k] = 0 := by
  simp only [magnus_singleton_mul hM, magnus_singleton_inv hM]
  ring

theorem magnus_pair_commutator (a b : V) (k l : Fin (g * 2)) :
    μ (a * b * a⁻¹ * b⁻¹) [k, l] = μ a [k] * μ b [l] - μ b [k] * μ a [l] := by
  simp only [magnus_pair_mul hM, magnus_singleton_mul hM, magnus_singleton_inv hM, magnus_pair_inv hM]
  ring

theorem magnus_list_prod (f : Fin g → V) (hf : ∀ i k, μ (f i) [k] = 0) (L : List (Fin g)) :
    (∀ k, μ (L.map f).prod [k] = 0) ∧
      ∀ k l, μ (L.map f).prod [k, l] = (L.map fun i => μ (f i) [k, l]).sum := by
  induction L with
  | nil => exact ⟨fun k => by simpa using magnus_one_letter_eq_zero hM k, fun k l => by simpa using magnus_one_pair_eq_zero hM k l⟩
  | cons i L ih =>
    refine ⟨fun k => ?_, fun k l => ?_⟩
    · rw [List.map_cons, List.prod_cons, magnus_singleton_mul hM, hf, ih.1, add_zero]
    · rw [List.map_cons, List.prod_cons, magnus_pair_mul hM, hf, ih.1, ih.2, List.map_cons,
        List.sum_cons, zero_mul, add_zero]

theorem magnus_singleton_generator (q : Fin g × Fin 2) (k : Fin (g * 2)) :
    μ (gen q) [k] = if k = finProdFinEquiv q then 1 else 0 := by
  have h := hM.2.2.2 (finProdFinEquiv q)
  have e : (surfaceBasisTop gen (finProdFinEquiv q) : V) = gen q := by
    simp [surfaceBasisTop]
  rw [e] at h
  rw [h]
  simp [wordSeriesOnePlusX]

end Magnus

def symplecticMatrixTwo : Matrix (Fin 2) (Fin 2) ℂ_[p] := !![0, 1; -1, 0]

theorem symplecticMatrixTwo_identity : (symplecticMatrixTwo (p := p)) * (-symplecticMatrixTwo (p := p)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplecticMatrixTwo, Matrix.mul_apply, Fin.sum_univ_two]

theorem isUnit_kronecker_symplecticMatrixTwo (g : ℕ) :
    IsUnit (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin g) (Fin g) ℂ_[p]) (symplecticMatrixTwo (p := p))).det := by
  refine Matrix.isUnit_det_of_right_inverse
    (B := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin g) (Fin g) ℂ_[p]) (-symplecticMatrixTwo (p := p))) ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, symplecticMatrixTwo_identity, Matrix.one_kronecker_one]

variable (p)

theorem relator_magnus_degreeTwo_isUnit : relatorMagnusDegreeTwoUnit p := by
  intro V _ _ g gen μ hM
  classical
  set f : Fin g → V := fun i => gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ * (gen (i, 1))⁻¹ with hfdef
  have hf : ∀ i k, μ (f i) [k] = 0 := fun i k => magnus_singleton_commutator hM _ _ k
  have hx : w21_x gen = ((List.finRange g).map f).prod := rfl
  have hL := magnus_list_prod hM f hf (List.finRange g)
  refine ⟨fun j => by rw [hx]; exact hL.1 j, ?_⟩
  set e := (finProdFinEquiv : Fin g × Fin 2 ≃ Fin (g * 2)) with hedef
  have hentry : ∀ k l : Fin (g * 2), padicIntToComplexPadic p (μ (w21_x gen) [k, l]) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin g) (Fin g) ℂ_[p]) (symplecticMatrixTwo (p := p))
        (e.symm k) (e.symm l) := by
    intro k l
    rw [hx, hL.2, ← Fin.sum_univ_def]
    simp only [hfdef, magnus_pair_commutator hM, magnus_singleton_generator hM]
    obtain ⟨⟨i, s⟩, rfl⟩ := e.surjective k
    obtain ⟨⟨j, t⟩, rfl⟩ := e.surjective l
    simp only [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, hedef,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      fin_cases s <;> fin_cases t <;> simp [symplecticMatrixTwo]
    · rw [Finset.sum_eq_zero (fun b _ => by
        by_cases hb : i = b
        · subst hb; simp [Ne.symm hij]
        · simp [hb])]
      simp [hij]
  have hM' : (fun k l => padicIntToComplexPadic p (μ (w21_x gen) [k, l]) : Matrix (Fin (g * 2)) (Fin (g * 2)) ℂ_[p]) =
      Matrix.reindex e e (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin g) (Fin g) ℂ_[p])
        (symplecticMatrixTwo (p := p))) := by
    ext k l
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hentry k l
  rw [hM', Matrix.det_reindex_self]
  exact isUnit_kronecker_symplecticMatrixTwo g

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
