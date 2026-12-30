import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement

open Polynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

def momentCurvePoly {HH : Type} [Field HH] {n : ℕ} (a : HH) (v : Fin n → HH) : HH[X] :=
  C a + ∑ l : Fin n, C (v l) * X ^ ((l : ℕ) + 1)

theorem momentCurvePoly_coeff_succ {HH : Type} [Field HH] {n : ℕ} (a : HH) (v : Fin n → HH) (l : Fin n) :
    (momentCurvePoly a v).coeff ((l : ℕ) + 1) = v l := by
  unfold momentCurvePoly
  rw [coeff_add, coeff_C, if_neg (Nat.succ_ne_zero _), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext (by omega))
  · intro h; exact absurd (Finset.mem_univ l) h

theorem momentCurvePoly_ne_zero {HH : Type} [Field HH] {n : ℕ} (a : HH) (v : Fin n → HH) (hv : v ≠ 0) :
    momentCurvePoly a v ≠ 0 := by
  intro h
  apply hv
  funext l
  have := momentCurvePoly_coeff_succ a v l
  rw [h, coeff_zero] at this
  exact this.symm

theorem momentCurvePoly_eval {HH : Type} [Field HH] {n : ℕ} (a : HH) (v : Fin n → HH) (t : HH) :
    (momentCurvePoly a v).eval t = a + ∑ l : Fin n, v l * t ^ ((l : ℕ) + 1) := by
  unfold momentCurvePoly
  rw [eval_add, eval_C, eval_finsetSum]
  simp

theorem exists_matrix_near_one_coords_ne_zero (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (HH : Type) [Field HH] [Algebra K HH] (n : ℕ) (I : Type) [Fintype I]
    (v : I → Fin n → HH) (hv : ∀ i, v i ≠ 0) :
    ∃ g : Matrix (Fin n) (Fin n) K, (∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) ∧
      ∀ i j, ∑ l, algebraMap K HH (g j l) * v i l ≠ 0 := by
  classical
  obtain ⟨ϖ, h0, h1⟩ := NormedField.exists_norm_lt_one K
  set P : HH[X] := ∏ p : I × Fin n, momentCurvePoly (v p.1 p.2) (v p.1) with hP
  have hPne : P ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    intro p _
    exact momentCurvePoly_ne_zero _ _ (hv p.1)
  have hinj : Function.Injective (fun k : ℕ => algebraMap K HH (ϖ ^ (k + 1))) := by
    intro a b hab
    have h2 : ϖ ^ (a + 1) = ϖ ^ (b + 1) := (algebraMap K HH).injective hab
    have h3 : ‖ϖ‖ ^ (a + 1) = ‖ϖ‖ ^ (b + 1) := by rw [← norm_pow, ← norm_pow, h2]
    have := (pow_right_injective₀ h0 (ne_of_lt h1)) h3
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, algebraMap K HH (ϖ ^ (k + 1)) ∉ P.roots.toFinset := by
    by_contra hc
    push Not at hc
    have : Set.Infinite (Set.range (fun k : ℕ => algebraMap K HH (ϖ ^ (k + 1)))) :=
      Set.infinite_range_of_injective hinj
    exact this ((P.roots.toFinset.finite_toSet).subset (by rintro _ ⟨k, rfl⟩; exact hc k))
  set t : K := ϖ ^ (k + 1) with ht
  have htn : ‖t‖ < 1 := by
    rw [ht, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (Nat.succ_ne_zero _)
  refine ⟨fun j l => (if j = l then 1 else 0) + t ^ ((l : ℕ) + 1), ?_, ?_⟩
  · intro j l
    simp only [add_sub_cancel_left, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) htn (Nat.succ_ne_zero _)
  · intro i j
    have hev : P.eval (algebraMap K HH t) ≠ 0 := by
      intro h
      apply hk
      rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
      exact h
    rw [hP, eval_prod, Finset.prod_ne_zero_iff] at hev
    have := hev (i, j) (Finset.mem_univ _)
    rw [momentCurvePoly_eval] at this
    convert this using 1
    simp only [map_add, map_pow, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
      · intro h; exact absurd (Finset.mem_univ j) h
    · exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)

theorem nonzeroCoordinateBasisChange_check : nonzeroCoordinateBasisChange = type_of% @exists_matrix_near_one_coords_ne_zero := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
