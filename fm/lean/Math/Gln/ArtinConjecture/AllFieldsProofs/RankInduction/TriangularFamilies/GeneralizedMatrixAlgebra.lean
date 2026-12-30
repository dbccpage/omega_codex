import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.TriangularFamilyTrace
open Matrix Polynomial IsLocalRing

section tri
variable {Q : Type} [CommRing Q] {m : ℕ}

theorem diag_mul {M N : Matrix (Fin m) (Fin m) Q} (hM : M.BlockTriangular id) (hN : N.BlockTriangular id)
    (i : Fin m) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · rw [hM h, zero_mul]
    · rw [hN h, mul_zero]
  · simp

theorem diag_pow {M : Matrix (Fin m) (Fin m) Q} (hM : M.BlockTriangular id) (n : ℕ) (i : Fin m) :
    (M ^ n) i i = M i i ^ n := by
  induction n with
  | zero => simp [one_apply]
  | succ n ih => rw [pow_succ, diag_mul (hM.pow n) hM, ih, pow_succ]

theorem tri_aeval {M : Matrix (Fin m) (Fin m) Q} (hM : M.BlockTriangular id) (P : Q[X]) :
    (aeval M P).BlockTriangular id := by
  intro i j h
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun n _ => by rw [Matrix.smul_apply, (hM.pow n) h, smul_zero]

theorem diag_aeval {M : Matrix (Fin m) (Fin m) Q} (hM : M.BlockTriangular id) (P : Q[X]) (i : Fin m) :
    (aeval M P) i i = eval (M i i) P := by
  rw [aeval_eq_sum_range, Matrix.sum_apply, eval_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ => by rw [Matrix.smul_apply, diag_pow hM, smul_eq_mul]

theorem aeval_diagonal (e : Fin m → Q) (P : Q[X]) : aeval (diagonal e) P = diagonal fun l => eval (e l) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, eval_add, diagonal_add]
  | monomial n a =>
    rw [aeval_monomial, diagonal_pow, algebraMap_eq_diagonal, diagonal_mul_diagonal]
    congr 1; funext l; simp [eval_monomial]

theorem mem_max_of_entries {I : Ideal Q} {A Z B : Matrix (Fin m) (Fin m) Q} (hZ : ∀ a b, Z a b ∈ I) (i k : Fin m) :
    (A * Z * B) i k ∈ I := by
  rw [Matrix.mul_apply]
  refine Ideal.sum_mem _ fun b _ => Ideal.mul_mem_right _ _ ?_
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ (hZ a b)

end tri

section loc
variable {Q : Type} [CommRing Q] [IsLocalRing Q]

theorem isUnit_add_max {a b : Q} (ha : IsUnit a) (hb : b ∈ maximalIdeal Q) : IsUnit (a + b) := by
  by_contra h
  have : a + b ∈ maximalIdeal Q := h
  have := (maximalIdeal Q).sub_mem this hb
  rw [add_sub_cancel_right] at this
  exact this ha

end loc

section sys
variable {Q : Type} [CommRing Q] {G : Type} [Monoid G] {m : ℕ}
  (C : G → Matrix (Fin m) (Fin m) Q) (Δ : Fin m → G → Q)

theorem mul_pow_eq (hmul : ∀ g h, C (g * h) = C g * C h) (g γ : G) (n : ℕ) : C g * C γ ^ n = C (g * γ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, ← hmul, pow_succ, mul_assoc]

theorem Δ_pow_eq (hΔ : ∀ i g h, Δ i (g * h) = Δ i g * Δ i h) (i : Fin m) (g γ : G) (n : ℕ) :
    Δ i (g * γ ^ n) = Δ i g * Δ i γ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, hΔ, ih, pow_succ, mul_assoc]

theorem trace_aeval (hmul : ∀ g h, C (g * h) = C g * C h) (hΔ : ∀ i g h, Δ i (g * h) = Δ i g * Δ i h)
    (htr : ∀ g, (C g).trace = ∑ i, Δ i g) (g γ : G) (P : Q[X]) :
    (C g * aeval (C γ) P).trace = ∑ i, Δ i g * eval (Δ i γ) P := by
  rw [aeval_eq_sum_range, Finset.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, mul_pow_eq C hmul, htr, Δ_pow_eq Δ hΔ, eval_eq_sum_range,
    Finset.mul_sum, Finset.smul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => by ring

theorem aeval_mem (hmul : ∀ g h, C (g * h) = C g * C h) (γ : G) (P : Q[X]) :
    aeval (C γ) (X * P) ∈ Submodule.span Q (Set.range C) := by
  rw [map_mul, aeval_X, aeval_eq_sum_range, Finset.mul_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [Matrix.mul_smul, mul_pow_eq C hmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem mul_mem (hmul : ∀ g h, C (g * h) = C g * C h) {A B : Matrix (Fin m) (Fin m) Q}
    (hA : A ∈ Submodule.span Q (Set.range C)) (hB : B ∈ Submodule.span Q (Set.range C)) :
    A * B ∈ Submodule.span Q (Set.range C) := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction hB using Submodule.span_induction with
    | mem y hy => obtain ⟨h, rfl⟩ := hy; exact Submodule.subset_span ⟨g * h, hmul g h⟩
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

end sys

section lag
variable {Q : Type} [CommRing Q] {m : ℕ}

theorem prod_isUnit {s : Finset (Fin m)} {f : Fin m → Q} (h : ∀ j ∈ s, IsUnit (f j)) : IsUnit (∏ j ∈ s, f j) :=
  Finset.prod_induction f IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one h

noncomputable def scaledLagrangeBasis (e : Fin m → Q) (k : Fin m) : Q[X] :=
  C (Ring.inverse (e k * ∏ j ∈ Finset.univ.erase k, (e k - e j))) * ∏ j ∈ Finset.univ.erase k, (X - C (e j))

theorem eval_X_mul_lagrangeNoConstTerm (e : Fin m → Q) (hu : ∀ k, IsUnit (e k)) (hd : ∀ i k, i ≠ k → IsUnit (e i - e k)) (k l : Fin m) :
    eval (e l) (X * scaledLagrangeBasis e k) = if l = k then 1 else 0 := by
  simp only [scaledLagrangeBasis, eval_mul, eval_X, eval_C, eval_prod, eval_sub]
  split_ifs with h
  · subst h
    have hcu : IsUnit (e l * ∏ j ∈ Finset.univ.erase l, (e l - e j)) :=
      (hu l).mul (prod_isUnit fun j hj => hd l j (Finset.ne_of_mem_erase hj).symm)
    calc _ = Ring.inverse (e l * ∏ j ∈ Finset.univ.erase l, (e l - e j)) * (e l * ∏ j ∈ Finset.univ.erase l, (e l - e j)) := by ring
      _ = 1 := Ring.inverse_mul_cancel _ hcu
  · rw [Finset.prod_eq_zero (f := fun j => e l - e j) (Finset.mem_erase.2 ⟨h, Finset.mem_univ l⟩) (sub_self _), mul_zero, mul_zero]

theorem aeval_diagonal_lagrange_eq_single (e : Fin m → Q) (hu : ∀ k, IsUnit (e k)) (hd : ∀ i k, i ≠ k → IsUnit (e i - e k)) (k : Fin m) :
    aeval (diagonal e) (X * scaledLagrangeBasis e k) = single k k 1 := by
  rw [aeval_diagonal, ← diagonal_single]
  congr 1; funext l
  rw [eval_X_mul_lagrangeNoConstTerm e hu hd, Pi.single_apply]

theorem trace_mul_single_same (A : Matrix (Fin m) (Fin m) Q) (l : Fin m) : (A * single l l 1).trace = A l l := by
  rw [trace_mul_single]; simp

end lag

section main
variable {Q : Type} [CommRing Q] [IsLocalRing Q] {G : Type} [Monoid G] {m : ℕ}
  (ρ : G → Matrix (Fin m) (Fin m) Q) (Δ : Fin m → G → Q) (γ : G)

theorem diag_eq (hmul : ∀ g h, ρ (g * h) = ρ g * ρ h) (hΔ : ∀ i g h, Δ i (g * h) = Δ i g * Δ i h)
    (htr : ∀ g, (ρ g).trace = ∑ i, Δ i g) (hγ : (ρ γ).BlockTriangular id)
    (hmod : ∀ i, ρ γ i i - Δ i γ ∈ maximalIdeal Q) (hunit : ∀ i, IsUnit (Δ i γ))
    (hdist : ∀ i k, i ≠ k → IsUnit (Δ i γ - Δ k γ)) (i : Fin m) : ρ γ i i = Δ i γ := by
  classical
  have hu1 : ∀ k ∈ Finset.univ.erase i, IsUnit (ρ γ i i - Δ k γ) := fun k hk => by
    have := isUnit_add_max (hdist i k (Finset.ne_of_mem_erase hk).symm) (hmod i)
    convert this using 1; ring
  have hu2 : ∀ k ∈ Finset.univ.erase i, IsUnit (ρ γ i i - ρ γ k k) := fun k hk => by
    have := isUnit_add_max (hdist i k (Finset.ne_of_mem_erase hk).symm) ((maximalIdeal Q).sub_mem (hmod i) (hmod k))
    convert this using 1; ring
  have hdu : IsUnit (ρ γ i i) := by
    have := isUnit_add_max (hunit i) (hmod i); convert this using 1; ring
  let P : Q[X] := (∏ k, (X - C (Δ k γ))) * ∏ k ∈ Finset.univ.erase i, (X - C (ρ γ k k))
  have key := trace_aeval ρ Δ hmul hΔ htr γ γ P
  have lhs : (ρ γ * aeval (ρ γ) P).trace = ∑ j, ρ γ j j * eval (ρ γ j j) P := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun j _ => by rw [diag_mul hγ (tri_aeval hγ P), diag_aeval hγ]
  have rhs0 : ∀ j, eval (Δ j γ) P = 0 := fun j => by
    simp only [P, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), zero_mul]
  have lhs0 : ∀ j, j ≠ i → eval (ρ γ j j) P = 0 := fun j hj => by
    simp only [P, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_eq_zero (s := Finset.univ.erase i) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) (sub_self _),
      mul_zero]
  have h0 : ρ γ i i * eval (ρ γ i i) P = 0 := by
    rw [lhs] at key
    simp only [rhs0, mul_zero, Finset.sum_const_zero] at key
    rwa [Finset.sum_eq_single i (fun j _ hj => by rw [lhs0 j hj, mul_zero]) (by simp)] at key
  simp only [P, eval_mul, eval_prod, eval_sub, eval_X, eval_C] at h0
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ρ γ i i - Δ k γ) (Finset.mem_univ i)] at h0
  have hw : IsUnit (ρ γ i i * (∏ k ∈ Finset.univ.erase i, (ρ γ i i - Δ k γ)) *
      ∏ k ∈ Finset.univ.erase i, (ρ γ i i - ρ γ k k)) := (hdu.mul (prod_isUnit hu1)).mul (prod_isUnit hu2)
  have h1 : (ρ γ i i - Δ i γ) * (ρ γ i i * (∏ k ∈ Finset.univ.erase i, (ρ γ i i - Δ k γ)) *
      ∏ k ∈ Finset.univ.erase i, (ρ γ i i - ρ γ k k)) = 0 := by linear_combination h0
  exact sub_eq_zero.1 (hw.mul_left_eq_zero.1 h1)

theorem main (hmul : ∀ g h, ρ (g * h) = ρ g * ρ h) (hΔ : ∀ i g h, Δ i (g * h) = Δ i g * Δ i h)
    (htr : ∀ g, (ρ g).trace = ∑ i, Δ i g) (hγ : (ρ γ).BlockTriangular id)
    (hmod : ∀ i, ρ γ i i - Δ i γ ∈ maximalIdeal Q) (hunit : ∀ i, IsUnit (Δ i γ))
    (hdist : ∀ i k, i ≠ k → IsUnit (Δ i γ - Δ k γ))
    (hspan : ∀ j j' : Fin m, j'.1 = j.1 + 1 → ∃ S ∈ Submodule.span Q (Set.range ρ), ∃ u : Q, IsUnit u ∧
      ∀ a b, S a b - u * single j j' (1 : Q) a b ∈ maximalIdeal Q) (g : G) :
    (ρ g).BlockTriangular id ∧ ∀ i, ρ g i i = Δ i g := by
  classical
  have hd := diag_eq ρ Δ γ hmul hΔ htr hγ hmod hunit hdist
  let e : Fin m → Q := fun k => Δ k γ
  let E : Fin m → Matrix (Fin m) (Fin m) Q := fun k => aeval (ρ γ) (X * scaledLagrangeBasis e k)
  have hCH : aeval (ρ γ) (∏ j, (X - C (Δ j γ))) = 0 := by
    have := Matrix.aeval_self_charpoly (ρ γ)
    rw [Matrix.charpoly_of_isUpperTriangular _ hγ] at this
    simpa only [hd] using this
  have hEtri : ∀ k, (E k).BlockTriangular id := fun k => tri_aeval hγ _
  have hEdiag : ∀ k l, E k l l = if l = k then 1 else 0 := fun k l => by
    simp only [E]; rw [diag_aeval hγ, hd, eval_X_mul_lagrangeNoConstTerm e hunit hdist]
  have hEeig : ∀ k, ρ γ * E k = Δ k γ • E k := by
    intro k
    have h1 : (X - C (Δ k γ)) * (X * scaledLagrangeBasis e k) =
        X * C (Ring.inverse (e k * ∏ j ∈ Finset.univ.erase k, (e k - e j))) * ∏ j, (X - C (Δ j γ)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (Δ j γ)) (Finset.mem_univ k)]
      simp only [scaledLagrangeBasis, e]; ring
    have h2 := congrArg (aeval (ρ γ)) h1
    simp only [map_mul, map_sub, aeval_X, aeval_C, hCH, mul_zero] at h2
    rw [sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul] at h2
    simpa only [E, map_mul, aeval_X] using h2
  let U : Matrix (Fin m) (Fin m) Q := Matrix.of fun a k => E k a k
  have hUtri : U.BlockTriangular id := fun a k h => hEtri k h
  have hUdiag : ∀ k, U k k = 1 := fun k => by simp only [U, Matrix.of_apply]; rw [hEdiag]; simp
  have hUeig : ρ γ * U = U * diagonal e := by
    ext a k
    rw [Matrix.mul_diagonal]
    have := congrFun (congrFun (hEeig k) a) k
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, U, Matrix.of_apply, e]
    rw [this, mul_comm]
  have hdet : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular hUtri]; simp [hUdiag]
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hdet
  have hUU' : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hdet
  letI : Invertible U := Matrix.invertibleOfIsUnitDet U hdet
  have hVtri : U⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hUtri
  have hVdiag : ∀ k, U⁻¹ k k = 1 := fun k => by
    have := diag_mul hUtri hVtri k
    rw [hUU, hUdiag, one_mul, Matrix.one_apply_eq] at this; exact this.symm
  let ρ' : G → Matrix (Fin m) (Fin m) Q := fun g => U⁻¹ * ρ g * U
  have hmul' : ∀ g h, ρ' (g * h) = ρ' g * ρ' h := fun g h => by
    simp only [ρ', hmul]
    calc U⁻¹ * (ρ g * ρ h) * U = U⁻¹ * ρ g * (U * U⁻¹) * ρ h * U := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have htr' : ∀ g, (ρ' g).trace = ∑ i, Δ i g := fun g => by
    simp only [ρ']
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one, htr]
  have hργ : ρ' γ = diagonal e := by
    simp only [ρ']; rw [Matrix.mul_assoc, hUeig, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hsd : ∀ k, single k k (1 : Q) ∈ Submodule.span Q (Set.range ρ') := fun k => by
    have h := aeval_mem ρ' hmul' γ (scaledLagrangeBasis e k)
    rwa [hργ, aeval_diagonal_lagrange_eq_single e hunit hdist] at h
  have hdiag' : ∀ g l, ρ' g l l = Δ l g := fun g l => by
    have h1 := trace_aeval ρ' Δ hmul' hΔ htr' g γ (X * scaledLagrangeBasis e l)
    rw [hργ, aeval_diagonal_lagrange_eq_single e hunit hdist, trace_mul_single_same] at h1
    rw [h1]
    simp only [show ∀ i, eval (Δ i γ) (X * scaledLagrangeBasis e l) = eval (e i) (X * scaledLagrangeBasis e l) from fun _ => rfl,
      eval_X_mul_lagrangeNoConstTerm e hunit hdist, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hmd : ∀ A ∈ Submodule.span Q (Set.range ρ'), ∀ B ∈ Submodule.span Q (Set.range ρ'), ∀ l,
      (A * B) l l = A l l * B l l := by
    intro A hA B hB l
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      induction hB using Submodule.span_induction with
      | mem y hy => obtain ⟨h, rfl⟩ := hy; rw [← hmul', hdiag', hdiag', hdiag', hΔ]
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_apply, Matrix.add_apply, hx, hy, mul_add]
      | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, hx, smul_eq_mul, smul_eq_mul]; ring
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.add_apply, Matrix.add_apply, hx, hy, add_mul]
    | smul a x _ hx => rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, hx, smul_eq_mul, smul_eq_mul]; ring
  have hcyc : ∀ A ∈ Submodule.span Q (Set.range ρ'), ∀ B ∈ Submodule.span Q (Set.range ρ'), ∀ i k, i ≠ k →
      A i k * B k i = 0 := by
    intro A hA B hB i k hik
    have hZ := mul_mem ρ' hmul' (mul_mem ρ' hmul' (hsd i) hA) (hsd k)
    have := hmd _ hZ B hB i
    rw [single_mul_mul_single, one_mul, mul_one] at this
    rw [single_mul_apply_same] at this
    simpa [single_apply, hik, Ne.symm hik] using this
  have hadj : ∀ j j' : Fin m, j'.1 = j.1 + 1 → single j j' (1 : Q) ∈ Submodule.span Q (Set.range ρ') := by
    intro j j' hjj
    obtain ⟨S, hS, u, hu, hSu⟩ := hspan j j' hjj
    have hconj : ∀ T ∈ Submodule.span Q (Set.range ρ), U⁻¹ * T * U ∈ Submodule.span Q (Set.range ρ') := by
      intro T hT
      induction hT using Submodule.span_induction with
      | mem x hx => obtain ⟨g, rfl⟩ := hx; exact Submodule.subset_span ⟨g, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
    have hS' := hconj S hS
    have hent : (U⁻¹ * S * U) j j' - u ∈ maximalIdeal Q := by
      have hsplit : U⁻¹ * S * U = u • (U⁻¹ * single j j' 1 * U) + U⁻¹ * (S - u • single j j' 1) * U := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; abel
      have h1 : (U⁻¹ * single j j' (1 : Q) * U) j j' = 1 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j']
        · rw [mul_single_apply_same, hVdiag, hUdiag]; ring
        · intro b _ hb
          have : (U⁻¹ * single j j' (1 : Q)) j b = 0 := by simp [Matrix.mul_apply, Ne.symm hb]
          rw [this, zero_mul]
        · simp
      rw [hsplit, Matrix.add_apply, Matrix.smul_apply, h1, smul_eq_mul, mul_one, add_sub_cancel_left]
      exact mem_max_of_entries (fun a b => by rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; exact hSu a b) j j'
    have hunit' : IsUnit ((U⁻¹ * S * U) j j') := by
      have := isUnit_add_max hu hent; rwa [add_sub_cancel] at this
    have hT := mul_mem ρ' hmul' (mul_mem ρ' hmul' (hsd j) hS') (hsd j')
    rw [single_mul_mul_single, one_mul, mul_one] at hT
    have := Submodule.smul_mem _ (Ring.inverse ((U⁻¹ * S * U) j j')) hT
    rwa [Matrix.smul_single, smul_eq_mul, Ring.inverse_mul_cancel _ hunit'] at this
  have hfar : ∀ d : ℕ, ∀ k i : Fin m, i.1 = k.1 + d + 1 → single k i (1 : Q) ∈ Submodule.span Q (Set.range ρ') := by
    intro d
    induction d with
    | zero => intro k i h; exact hadj k i h
    | succ d ih =>
      intro k i h
      have hj : k.1 + d + 1 < m := by omega
      have h1 := ih k ⟨k.1 + d + 1, hj⟩ rfl
      have h2 := hadj ⟨k.1 + d + 1, hj⟩ i (by show i.1 = k.1 + d + 1 + 1; omega)
      have := mul_mem ρ' hmul' h1 h2
      rwa [single_mul_single_same, one_mul] at this
  have hlow : ∀ A ∈ Submodule.span Q (Set.range ρ'), A.BlockTriangular id := by
    intro A hA i k hki
    have h := hcyc A hA _ (hfar (i.1 - k.1 - 1) k i (by have : k.1 < i.1 := hki; omega)) i k (ne_of_gt hki)
    simpa [single_apply] using h
  have hg : ρ g = U * ρ' g * U⁻¹ := by
    simp only [ρ']; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have htg := hlow _ (Submodule.subset_span ⟨g, rfl⟩)
  refine ⟨by rw [hg]; exact (hUtri.mul htg).mul hVtri, fun i => ?_⟩
  rw [hg, diag_mul (hUtri.mul htg) hVtri, diag_mul hUtri htg, hUdiag, hVdiag, hdiag']
  ring

end main

section mainB
variable {Q : Type} [CommRing Q] [IsLocalRing Q] {G : Type} [Monoid G] {m : ℕ}

theorem triangular_and_diagonal_eq (up : Bool) (ρ : G → Matrix (Fin m) (Fin m) Q) (Δ : Fin m → G → Q) (γ : G)
    (hmul : ∀ g h, ρ (g * h) = ρ g * ρ h) (hΔ : ∀ i g h, Δ i (g * h) = Δ i g * Δ i h)
    (htr : ∀ g, (ρ g).trace = ∑ i, Δ i g)
    (hγ : ∀ i k, (if up = true then k < i else i < k) → ρ γ i k = 0)
    (hmod : ∀ i, ρ γ i i - Δ i γ ∈ maximalIdeal Q) (hunit : ∀ i, IsUnit (Δ i γ))
    (hdist : ∀ i k, i ≠ k → IsUnit (Δ i γ - Δ k γ))
    (hspan : ∀ j j' : Fin m, j'.1 = j.1 + 1 → ∃ S ∈ Submodule.span Q (Set.range ρ), ∃ u : Q, IsUnit u ∧
      ∀ a b, S a b - u * (if up = true then single j j' (1 : Q) else single j' j 1) a b ∈ maximalIdeal Q) (g : G) :
    (∀ i k, (if up = true then k < i else i < k) → ρ g i k = 0) ∧ ∀ i, ρ g i i = Δ i g := by
  classical
  cases up with
  | true =>
    simp only [if_true] at hγ hspan ⊢
    obtain ⟨h1, h2⟩ := main ρ Δ γ hmul hΔ htr (fun i k hik => hγ i k hik) hmod hunit hdist hspan g
    exact ⟨fun i k hik => h1 hik, h2⟩
  | false =>
    simp only [Bool.false_eq_true, if_false] at hγ hspan ⊢
    let ρ' : G → Matrix (Fin m) (Fin m) Q := fun g => (ρ g).submatrix Fin.rev Fin.rev
    let Δ' : Fin m → G → Q := fun i g => Δ (Fin.rev i) g
    have hmul' : ∀ g h, ρ' (g * h) = ρ' g * ρ' h := fun g h => by
      simp only [ρ', hmul]; exact (Matrix.submatrix_mul_equiv (ρ g) (ρ h) Fin.rev Fin.revPerm Fin.rev).symm
    have hΔ' : ∀ i g h, Δ' i (g * h) = Δ' i g * Δ' i h := fun i g h => hΔ _ g h
    have htr' : ∀ g, (ρ' g).trace = ∑ i, Δ' i g := fun g => by
      simp only [ρ', Δ', Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      rw [Fintype.sum_bijective Fin.rev Fin.rev_bijective (fun i => ρ g i.rev i.rev) (fun i => ρ g i i) (fun _ => rfl),
        Fintype.sum_bijective Fin.rev Fin.rev_bijective (fun i => Δ i.rev g) (fun i => Δ i g) (fun _ => rfl)]
      simpa [Matrix.trace] using htr g
    have hγ' : (ρ' γ).BlockTriangular id := fun i k hki => hγ _ _ (Fin.rev_lt_rev.2 hki)
    have hspan' : ∀ j j' : Fin m, j'.1 = j.1 + 1 → ∃ S ∈ Submodule.span Q (Set.range ρ'), ∃ u : Q, IsUnit u ∧
        ∀ a b, S a b - u * single j j' (1 : Q) a b ∈ maximalIdeal Q := by
      intro j j' hjj
      have hsub : ∀ T ∈ Submodule.span Q (Set.range ρ), T.submatrix Fin.rev Fin.rev ∈ Submodule.span Q (Set.range ρ') := by
        intro T hT
        induction hT using Submodule.span_induction with
        | mem x hx => obtain ⟨g, rfl⟩ := hx; exact Submodule.subset_span ⟨g, rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [Matrix.submatrix_add]; exact Submodule.add_mem _ hx hy
        | smul a x _ hx => rw [Matrix.submatrix_smul]; exact Submodule.smul_mem _ _ hx
      obtain ⟨S, hS, u, hu, hSu⟩ := hspan (Fin.rev j') (Fin.rev j) (by simp only [Fin.val_rev]; omega)
      refine ⟨S.submatrix Fin.rev Fin.rev, hsub S hS, u, hu, fun a b => ?_⟩
      · have := hSu (Fin.rev a) (Fin.rev b)
        have e : single (Fin.rev j) (Fin.rev j') (1 : Q) (Fin.rev a) (Fin.rev b) = single j j' (1 : Q) a b := by
          simp only [single_apply, Fin.rev_inj]
        rw [e] at this
        simpa only [Matrix.submatrix_apply] using this
    obtain ⟨h1, h2⟩ := main ρ' Δ' γ hmul' hΔ' htr' hγ' (fun i => hmod _) (fun i => hunit _)
      (fun i k hik => hdist _ _ (Fin.rev_injective.ne hik)) hspan' g
    refine ⟨fun i k hik => ?_, fun i => ?_⟩
    · have hlt : Fin.rev k < Fin.rev i := Fin.rev_lt_rev.2 hik
      have : ρ' g (Fin.rev i) (Fin.rev k) = 0 := h1 hlt
      simp only [ρ'] at this
      rwa [Matrix.submatrix_apply, Fin.rev_rev, Fin.rev_rev] at this
    · have := h2 (Fin.rev i)
      simp only [ρ', Δ'] at this
      rwa [Matrix.submatrix_apply, Fin.rev_rev] at this

end mainB
end ArtinAllFieldsProofs.TriangularFamilyTrace
