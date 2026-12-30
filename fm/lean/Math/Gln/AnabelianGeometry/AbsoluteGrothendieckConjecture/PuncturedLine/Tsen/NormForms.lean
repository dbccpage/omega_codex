import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

namespace AbsoluteGrothendieck.PuncturedLineInertia.TsenTheorem₂
open MvPolynomial
noncomputable section

theorem isHomogeneous_det_of_linear_entries {M σ n : Type} [Field M] [Fintype n] [DecidableEq n] (B : Matrix n n (MvPolynomial σ M))
    (hB : ∀ i j : n, (B i j).IsHomogeneous 1) : B.det.IsHomogeneous (Fintype.card n) := by
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  have h := IsHomogeneous.prod Finset.univ (fun i : n => B (s i) i) (fun _ => 1) fun i _ => hB _ _
  have h1 : (∑ _i : n, 1) = Fintype.card n := by simp
  rw [h1] at h
  have h2 := h.C_mul ((Equiv.Perm.sign s : ℤ) : M)
  rwa [map_intCast] at h2

theorem exists_isHomogeneous_eval_eq_norm {M E n : Type} [Field M] [Field E] [Algebra M E] [Fintype n] [DecidableEq n]
    (b : Module.Basis n M E) : ∃ N : MvPolynomial (Option n) M, N.IsHomogeneous (Fintype.card n) ∧
      ∀ x : Option n → M, eval x N = Algebra.norm M (∑ l : n, x (some l) • b l) := by
  refine ⟨Matrix.det (Matrix.of fun i j : n => ∑ l : n, C (Algebra.leftMulMatrix b (b l) i j) * X (some l)),
    isHomogeneous_det_of_linear_entries _ fun i j => IsHomogeneous.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  rw [RingHom.map_det, Algebra.norm_eq_matrix_det b]
  congr 1
  ext i j
  simp [Matrix.sum_apply, mul_comm]

theorem cuspidalStabilizerNormalizes_of_tsenTheorem (h : TsenTheorem) : NormStatement := by
  intro k _ _ _ M _ _ _ E _ _ _ a
  let b := Module.finBasis M E
  obtain ⟨N, hN, hx⟩ := exists_isHomogeneous_eval_eq_norm b
  have he : 0 < Module.finrank M E := Module.finrank_pos
  rw [Fintype.card_fin] at hN
  obtain ⟨x, hx0, hx1⟩ := h k M Unit (Option (Fin (Module.finrank M E))) (Module.finrank M E)
    (fun _ => N - C a * X none ^ Module.finrank M E) he (by simp)
    fun _ => hN.sub (isHomogeneous_C_mul_X_pow _ _ _)
  have h1 := hx1 ()
  simp only [map_sub, map_mul, map_pow, eval_C, eval_X, hx] at h1
  have h2 := sub_eq_zero.1 h1
  have hz : x none ≠ 0 := by
    intro hz
    rw [hz, zero_pow he.ne', mul_zero, Algebra.norm_eq_zero_iff] at h2
    apply hx0
    funext j
    cases j with
    | none => exact hz
    | some l => exact Fintype.linearIndependent_iff.1 b.linearIndependent (fun l => x (some l)) h2 l
  refine ⟨algebraMap M E (x none)⁻¹ * ∑ l, x (some l) • b l, ?_⟩
  rw [map_mul, h2, Algebra.norm_algebraMap, inv_pow]
  field_simp

end
end AbsoluteGrothendieck.PuncturedLineInertia.TsenTheorem₂
