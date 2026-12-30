import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.IntertwiningOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis

theorem shell_sum_telescope (χ Q E : ℂ) (hχ : χ ≠ 0) (hQ : Q ≠ 0) (d m : ℤ) (I : ℤ → ℂ) (hm : m + 1 < d) (h0 : I m = 0)
    (hs : ∀ j ≥ m, I (j + 1) = I j + χ ^ (j + 1) * (if d ≤ j + 1 then 1 - 1 / Q else if j + 1 + 1 = d then -1 / Q else 0) * E) :
    ∀ j ≥ d, (1 - χ) * I j + χ ^ (j + 1) * (1 - 1 / Q) * E = χ ^ d * (1 - 1 / (Q * χ)) * E := by
  have s1 : ∀ j ≥ m, j + 1 < d → I j = 0 := by
    intro j hj
    induction j, hj using Int.leInduction with
    | base => exact fun _ => h0
    | succ j hj ih =>
      intro h
      rw [hs j hj, ih (by omega), if_neg (by omega), if_neg (by omega)]; simp
  have s2 : I (d - 1) = χ ^ (d - 1) * (-1 / Q) * E := by
    have := hs (d - 2) (by omega)
    rw [show d - 2 + 1 = d - 1 by ring, s1 (d - 2) (by omega) (by omega), if_neg (by omega), if_pos (by omega), zero_add] at this
    exact this
  intro j hj
  induction j, hj using Int.leInduction with
  | base =>
    have := hs (d - 1) (by omega)
    rw [show d - 1 + 1 = d by ring, if_pos le_rfl, s2] at this
    rw [this, zpow_sub_one₀ hχ, zpow_add_one₀ hχ]
    field_simp
    ring
  | succ j hj ih =>
    rw [hs j (by omega), if_pos (by omega), zpow_add_one₀ hχ (j + 1), ← ih]
    ring

section
variable {R : Type} [CommRing R] {n : ℕ}

theorem val_simpleRootElement (i : ℕ) (y : R) : (uI i y : GL (Fin n) R).val = of fun a b : Fin n => if a = b then 1 else if a.val = i ∧ b.val = i + 1 then y else 0 := by
  have hu : IsUnit (of fun a b : Fin n => if a = b then (1 : R) else if a.val = i ∧ b.val = i + 1 then y else 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp
    · intro a b (hab : b < a)
      have : b.val < a.val := hab
      simp only [of_apply]
      rw [if_neg (by rintro rfl; omega), if_neg (by omega)]
  unfold uI mkG
  rw [dif_pos hu]; rfl

theorem unipotent_simpleRootElement (i : ℕ) (y : R) : Uni (uI i y : GL (Fin n) R) := by
  intro a b hab
  have : b.val ≤ a.val := hab
  rw [val_simpleRootElement, of_apply]
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

theorem sup_zero_uI {i : ℕ} (h : i + 1 < n) (y : R) : sup 0 (uI i y : GL (Fin n) R) = y := by
  unfold sup
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin n), Finset.sum_eq_single (⟨i + 1, h⟩ : Fin n)]
  · rw [val_simpleRootElement]; simp [Fin.ext_iff]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨-, e⟩; exact hb (Fin.ext e.symm)
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with e
    · rw [val_simpleRootElement, of_apply, if_neg (by rintro rfl; omega), if_neg]
      rintro ⟨e1, -⟩; exact ha (Fin.ext e1)
    · rfl
  · simp

theorem simpleRootElement_mul_simpleRootElement (i : ℕ) (y z : R) : (uI i y * uI i z : GL (Fin n) R) = uI i (y + z) := by
  set N : R → Matrix (Fin n) (Fin n) R := fun w => of fun a b : Fin n => if a.val = i ∧ b.val = i + 1 then w else 0 with hN
  have hv : ∀ w, (uI i w : GL (Fin n) R).val = 1 + N w := by
    intro w
    ext a b
    rw [val_simpleRootElement, Matrix.add_apply, one_apply]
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

theorem inv_simpleRootElement (i : ℕ) (y : R) : (uI i y : GL (Fin n) R)⁻¹ = uI i (-y) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [simpleRootElement_mul_simpleRootElement, add_neg_cancel]
  ext a b
  rw [val_simpleRootElement]; simp [one_apply]

theorem simpleRootElement_continuous [TopologicalSpace R] [IsTopologicalRing R] (i : ℕ) : Continuous fun y : R => (uI i y : GL (Fin n) R) := by
  have h : Continuous fun y : R => (uI i y : GL (Fin n) R).val := by
    simp only [val_simpleRootElement]
    refine continuous_matrix fun a b => ?_
    simp only [of_apply]
    split_ifs
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  have : (fun y : R => ((uI i y : GL (Fin n) R)⁻¹).val) = fun y => (uI i (-y) : GL (Fin n) R).val := by
    funext y; rw [inv_simpleRootElement]
  show Continuous fun y : R => ((uI i y : GL (Fin n) R)⁻¹).val
  rw [this]
  exact h.comp continuous_neg
end

end GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue
