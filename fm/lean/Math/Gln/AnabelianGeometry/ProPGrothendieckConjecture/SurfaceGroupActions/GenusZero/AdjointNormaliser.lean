import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {C n : Type} [Field C] [Fintype n] [DecidableEq n]
attribute [-simp] CompatibilityTheory.Module.Basis.repr_reindex in
theorem trace_mulLeft_mul_mulRight (P Q : Matrix n n C) : LinearMap.trace C _ (LinearMap.mulLeft C P * LinearMap.mulRight C Q) = P.trace * Q.trace := by
  rw [LinearMap.trace_eq_matrix_trace C (stdBasis C n n)]
  simp [trace, LinearMap.toMatrix_apply, Fintype.sum_prod_type, stdBasis_eq_single, Finset.sum_mul_sum, ← mul_assoc]
  simp [stdBasis, mul_apply, single_apply, ite_and]
theorem trace_ad_mul_ad_matrix (A B : Matrix n n C) : LinearMap.trace C _ (LieAlgebra.ad C _ A * LieAlgebra.ad C _ B) = (((2 * Fintype.card n : C) • A - (2 * A.trace) • (1 : Matrix n n C)) * B).trace := by
  have : LieAlgebra.ad C _ A * LieAlgebra.ad C _ B = LinearMap.mulLeft C (A * B) * LinearMap.mulRight C 1 - LinearMap.mulLeft C A * LinearMap.mulRight C B -
      LinearMap.mulLeft C B * LinearMap.mulRight C A + LinearMap.mulLeft C 1 * LinearMap.mulRight C (B * A) := by
    ext1 X
    simp [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
    abel
  simp only [this, map_add, map_sub, trace_mulLeft_mul_mulRight, trace_mul_comm B, sub_mul]
  simp
  ring
theorem trace_lie_mul_eq_trace_mul_lie (A B D : Matrix n n C) : (⁅A, B⁆ * D).trace = (A * ⁅B, D⁆).trace := by
  simp [Ring.lie_def, sub_mul, mul_sub, mul_assoc, trace_mul_comm B (A * D)]
theorem eq_lie_add_scalar_of_normalises_ad (h : (2 * Fintype.card n : C) ≠ 0) (δ : Module.End C (Matrix n n C)) :
    ∃ Z : Matrix n n C, ∀ Y D : Matrix n n C, (∀ A, δ ⁅Y, A⁆ = ⁅D, A⁆ + ⁅Y, δ A⁆) → D = ⁅Z, Y⁆ + scalar n (2 * D.trace / (2 * Fintype.card n)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix n n C, ∀ A, LinearMap.trace C _ (δ * LieAlgebra.ad C _ A) = (Z * A).trace := by
    refine ⟨of fun i j => LinearMap.trace C _ (δ * LieAlgebra.ad C _ (single j i 1)), fun A => ?_⟩
    induction A using Matrix.induction_on' with
    | h_zero => simp
    | h_add a b x y => simp only [map_add, mul_add, trace_add, x, y]
    | h_std_basis i j c =>
      rw [show single i j c = c • single i j (1 : C) by simp, map_smul, mul_smul_comm, map_smul, mul_smul_comm, trace_smul, trace_mul_single]
      simp
  refine ⟨(2 * Fintype.card n : C)⁻¹ • Z, fun Y D e => ?_⟩
  have e' : LieAlgebra.ad C _ D = δ * LieAlgebra.ad C _ Y - LieAlgebra.ad C _ Y * δ := by
    ext1 A
    simp [e]
  have : (2 * Fintype.card n : C) • D - (2 * D.trace) • (1 : Matrix n n C) = ⁅Z, Y⁆ := ext_iff_trace_mul_right.2 fun B => by
    rw [← trace_ad_mul_ad_matrix, trace_lie_mul_eq_trace_mul_lie, ← hZ, e', LieHom.map_lie, Ring.lie_def, sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc, LinearMap.trace_mul_comm C (LieAlgebra.ad C _ Y), mul_assoc]
  rw [smul_lie, ← this, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h, one_smul, scalar_apply, ← smul_one_eq_diagonal, div_eq_inv_mul, sub_add_cancel]
theorem eq_zero_of_lie_lie_nonscalar_eq_zero (h : (2 * Fintype.card n : C) ≠ 0) {ξ B : Matrix n n C} (hξ : ¬ ∃ s, ξ = scalar n s) (t : B.trace = 0) (e : ∀ A : Matrix n n C, ⁅⁅A, B⁆, ξ⁆ = 0) : B = 0 := by
  obtain ⟨l, l1, l2⟩ := Submodule.exists_le_ker_of_notMem (p := C ∙ (1 : Matrix n n C)) (v := ξ) fun c => by
    obtain ⟨s, c⟩ := Submodule.mem_span_singleton.1 c
    exact hξ ⟨s, by rw [← c, scalar_apply, smul_one_eq_diagonal]⟩
  replace l2 : l 1 = 0 := l2 (Submodule.mem_span_singleton_self _)
  have a : l B • ξ + l ξ • B = l (ξ * B) • (1 : Matrix n n C) := by
    ext k j
    have : ξ k j • B + B k j • ξ = (1 : Matrix n n C) k j • (ξ * B) + (B * ξ) k j • (1 : Matrix n n C) := by
      ext i m
      have := congrFun₂ (e (single m k 1)) i j
      have u : ∀ P Q : Matrix n n C, (P * single m k (1 : C) * Q) i j = P i m * Q k j := fun P Q => by simp [mul_apply, single_apply, ite_and]
      rw [show ⁅⁅single m k (1 : C), B⁆, ξ⁆ = 1 * single m k 1 * (B * ξ) - B * single m k 1 * ξ - ξ * single m k 1 * B + ξ * B * single m k 1 * 1 by
        simp only [Ring.lie_def]; noncomm_ring] at this
      simp only [Matrix.add_apply, Matrix.sub_apply, u, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
      linear_combination -this
    simpa [l2, mul_comm] using congrArg l this
  have b : l B = 0 := by
    have := congrArg l a
    simp only [map_add, map_smul, l2, smul_eq_mul] at this
    exact mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul h) l1) (by linear_combination this)
  have c := congrArg trace a
  simp [b, t, right_ne_zero_of_mul h] at c
  simpa [b, c, l1] using a
theorem exists_sum_lie_of_trace_eq_zero [Nonempty n] {A : Matrix n n C} (t : A.trace = 0) : ∃ P Q : n → Matrix n n C, A = ∑ i, ⁅P i, Q i⁆ := by
  obtain ⟨o⟩ := ‹Nonempty n›
  refine ⟨fun i => single i o 1, fun i => single o i 1 * A, ?_⟩
  ext a b
  simp [Ring.lie_def, ← mul_assoc, Matrix.sum_apply, mul_apply, single_apply, ite_and]
  simp [show ∑ x, A x x = 0 from t]
theorem lie_mem_of_mem_span {R : Type} [Ring R] [Algebra C R] {s t : Set R} (T : Submodule C R) (h : ∀ a ∈ s, ∀ b ∈ t, ⁅a, b⁆ ∈ T) :
    ∀ a ∈ Submodule.span C s, ∀ b ∈ Submodule.span C t, ⁅a, b⁆ ∈ T := fun a ha b hb => by
  refine Submodule.span_induction₂ (p := fun a b _ _ => ⁅a, b⁆ ∈ T) (fun a b x y => h a x b y) (by simp) (by simp) (fun _ _ _ _ _ _ x y => ?_) (fun _ _ _ _ _ _ x y => ?_)
    (fun _ _ _ _ _ x => ?_) (fun _ _ _ _ _ x => ?_) ha hb
  exacts [by rw [add_lie]; exact T.add_mem x y, by rw [lie_add]; exact T.add_mem x y, by rw [smul_lie]; exact T.smul_mem _ x, by rw [lie_smul]; exact T.smul_mem _ x]
theorem lie_add_smul_one_eq_lie (A B : Matrix n n C) (c : C) : ⁅A, B + c • (1 : Matrix n n C)⁆ = ⁅A, B⁆ ∧ ⁅A + c • (1 : Matrix n n C), B⁆ = ⁅A, B⁆ := by
  simp [Ring.lie_def, mul_add, add_mul]
theorem exists_inner_mod_scalar_of_trace_eq_zero (h : (2 * Fintype.card n : C) ≠ 0) {R J : Type} [Ring R] [Algebra C R] (f s : R →ₗ[C] Matrix n n C) (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆)
    (hs : ∀ x y, s ⁅x, y⁆ = ⁅s x, f y⁆ + ⁅f x, s y⁆) (ξ dξ : Matrix n n C) (i : ℕ) (L : FreeMagma J → R) (hL : ∀ v w, L (v * w) = ⁅L v, L w⁆) (hξ : ¬ ∃ s, ξ = scalar n s)
    (hg : ∀ A : Matrix n n C, A.trace = 0 → A ∈ LieSubalgebra.lieSpan C _ (insert 1 (Set.range fun a => f (L (.of a)))))
    (ht : ∀ v w, i < v.length → i < w.length → (dξ * f (L (v * w))).trace + (s (L (v * w)) * ξ).trace = 0) :
    ∃ Z : Matrix n n C, (∃ c, dξ = ⁅Z, ξ⁆ + scalar n c) ∧ ∀ a, ∃ c, s (L (.of a)) = ⁅Z, f (L (.of a))⁆ + scalar n c := by
  have hn := right_ne_zero_of_mul h
  have : Nonempty n := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun e => hn (by simp [e]))
  have pj : ∀ A : Matrix n n C, (A + (-(A.trace / Fintype.card n)) • (1 : Matrix n n C)).trace = 0 := fun A => by simp [hn]
  let S := fun j => Submodule.span C {x | ∃ v, j < v.length ∧ x = L v}
  let W := Submodule.span C {x | ∃ v w, i < v.length ∧ i < w.length ∧ x = L (v * w)}
  let On := fun P : Submodule C R => ∀ A, ∃ y ∈ P, ∃ c : C, f y = A + c • 1
  have o1 : ∀ P Q T : Submodule C R, On P → On Q → (∀ a ∈ P, ∀ b ∈ Q, ⁅a, b⁆ ∈ T) → ∀ A : Matrix n n C, ∃ y ∈ T, f y = A + (-(A.trace / Fintype.card n)) • 1 := fun P Q T a b e A => by
    obtain ⟨U, V, x⟩ := exists_sum_lie_of_trace_eq_zero (pj A)
    choose y y1 c y2 using a
    choose z z1 d z2 using b
    exact ⟨_, T.sum_mem fun k (_ : k ∈ Finset.univ) => e _ (y1 (U k)) _ (z1 (V k)), by simp only [x, map_sum, hf, y2, z2, lie_add_smul_one_eq_lie]⟩
  have b1 : ∀ j k m, m ≤ j + k + 1 → ∀ a ∈ S j, ∀ b ∈ S k, ⁅a, b⁆ ∈ S m := fun j k m e => lie_mem_of_mem_span _ (by
    rintro _ ⟨v, a, rfl⟩ _ ⟨w, b, rfl⟩
    exact Submodule.subset_span ⟨v * w, show m < v.length + w.length by omega, (hL v w).symm⟩)
  have o0 : On (S 0) := fun A => by
    have : ∀ A ∈ LieSubalgebra.lieSpan C _ (insert 1 (Set.range fun a => f (L (.of a)))), ∃ y ∈ S 0, ∃ c : C, f y = A + c • 1 := fun A hA => by
      induction hA using LieSubalgebra.lieSpan_induction with
      | mem z hz =>
        rcases hz with rfl | ⟨a, rfl⟩
        exacts [⟨0, zero_mem _, -1, by simp⟩, ⟨_, Submodule.subset_span ⟨.of a, Nat.one_pos, rfl⟩, 0, by simp⟩]
      | zero => exact ⟨0, zero_mem _, 0, by simp⟩
      | add u w _ _ a b => exact match a, b with | ⟨y, y1, c, y2⟩, ⟨z, z1, d, z2⟩ => ⟨_, add_mem y1 z1, c + d, by rw [map_add, y2, z2]; module⟩
      | smul e u _ a => exact match a with | ⟨y, y1, c, y2⟩ => ⟨_, Submodule.smul_mem _ e y1, e * c, by rw [map_smul, y2]; module⟩
      | lie u w _ _ a b => exact match a, b with | ⟨y, y1, c, y2⟩, ⟨z, z1, d, z2⟩ => ⟨_, b1 0 0 0 (by omega) _ y1 _ z1, 0, by simp only [hf, y2, z2, lie_add_smul_one_eq_lie]; simp⟩
    obtain ⟨y, y1, c, y2⟩ := this _ (hg _ (pj A))
    exact ⟨y, y1, _, by rw [y2, add_assoc, ← add_smul]⟩
  have oj : ∀ j, On (S j) := fun j => by
    induction j with
    | zero => exact o0
    | succ j ih => exact fun A => (o1 _ _ _ o0 ih (b1 0 j _ (by omega)) A).imp fun y a => ⟨a.1, _, a.2⟩
  choose x x1 x2 using o1 _ _ W (oj i) (oj i) (lie_mem_of_mem_span _ (by
    rintro _ ⟨v, a, rfl⟩ _ ⟨w, b, rfl⟩
    exact Submodule.subset_span ⟨v, w, a, b, (hL v w).symm⟩))
  have w1 : ∀ a ∈ S 0, ∀ b ∈ W, ⁅a, b⁆ ∈ W := lie_mem_of_mem_span _ (by
    rintro _ ⟨u, -, rfl⟩ _ ⟨v, w, a, b, rfl⟩
    rw [hL, leibniz_lie, ← hL, ← hL, ← hL, ← hL]
    exact add_mem (Submodule.subset_span ⟨u * v, w, show i < u.length + v.length by omega, b, rfl⟩) (Submodule.subset_span ⟨v, u * w, a, show i < u.length + w.length by omega, rfl⟩))
  have w2 : ∀ y ∈ W, y ∈ S 0 ∧ (f y).trace = 0 ∧ (s y).trace = 0 ∧ (dξ * f y).trace + (s y * ξ).trace = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, w, a, b, rfl⟩ := hz
      refine ⟨Submodule.subset_span ⟨v * w, show 0 < v.length + w.length by omega, rfl⟩, ?_, ?_, ht v w a b⟩ <;> simp [hL, hf, hs, LieAlgebra.matrix_trace_commutator_zero]
    | zero => simp
    | add u w _ _ a b => exact ⟨add_mem a.1 b.1, by simp [a, b], by simp [a, b], by simp only [map_add, mul_add, add_mul, trace_add]; linear_combination a.2.2.2 + b.2.2.2⟩
    | smul e u _ a => exact ⟨Submodule.smul_mem _ e a.1, by simp [a], by simp [a], by simp [← mul_add, a]⟩
  have w3 : ∀ y ∈ W, f y = 0 → ∀ A : Matrix n n C, ∃ z ∈ W, f z = 0 ∧ s z = ⁅A, s y⁆ := fun y a b A => by
    obtain ⟨z, z1, c, z2⟩ := o0 A
    exact ⟨_, w1 _ z1 _ a, by simp [hf, b], by rw [hs, b, z2, (lie_add_smul_one_eq_lie _ _ _).2]; simp⟩
  have w4 : ∀ y ∈ W, f y = 0 → s y = 0 := fun y a b => eq_zero_of_lie_lie_nonscalar_eq_zero h hξ (w2 y a).2.2.1 fun A => ext_iff_trace_mul_left.2 fun B => by
    obtain ⟨z, z1, z2, z3⟩ := w3 y a b A
    obtain ⟨u, u1, u2, u3⟩ := w3 z z1 z2 B
    simpa [u2, u3, z3, -lie_lie, trace_lie_mul_eq_trace_mul_lie B] using (w2 u u1).2.2.2
  have w5 : ∀ y ∈ W, ∀ A : Matrix n n C, f y = A + (-(A.trace / Fintype.card n)) • 1 → s (x A) = s y := fun y a A e => by
    have := w4 _ (sub_mem (x1 A) a) (by rw [map_sub, x2, e, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  let δ : Module.End C (Matrix n n C) := ⟨⟨fun A => s (x A), fun A B => by
    rw [← map_add]; exact w5 _ (add_mem (x1 A) (x1 B)) _ (by rw [map_add, x2, x2, trace_add]; module)⟩, fun c A => by
    rw [← map_smul]; exact w5 _ (W.smul_mem c (x1 A)) _ (by rw [map_smul, x2, trace_smul, smul_eq_mul]; module)⟩
  obtain ⟨Z, hZ⟩ := eq_lie_add_scalar_of_normalises_ad h δ
  replace hZ := fun y (a : y ∈ S 0) => hZ (f y) (s y) fun A => (w5 _ (w1 _ a _ (x1 A)) _ (by
    rw [hf, x2, (lie_add_smul_one_eq_lie _ _ _).1]; simp [LieAlgebra.matrix_trace_commutator_zero])).trans (by rw [hs, x2, (lie_add_smul_one_eq_lie _ _ _).1]; rfl)
  refine ⟨Z, ⟨dξ.trace / Fintype.card n, ext_iff_trace_mul_right.2 fun A => ?_⟩, fun a => ⟨_, hZ _ (Submodule.subset_span ⟨.of a, Nat.one_pos, rfl⟩)⟩⟩
  obtain ⟨a, -, b, c⟩ := w2 _ (x1 A)
  rw [hZ _ a, b, x2, (lie_add_smul_one_eq_lie _ _ _).1, mul_zero, zero_div, map_zero, add_zero, trace_lie_mul_eq_trace_mul_lie, ← lie_skew, mul_neg, trace_neg, ← trace_lie_mul_eq_trace_mul_lie] at c
  rw [scalar_apply, ← smul_one_eq_diagonal]
  simp only [add_mul, mul_add, trace_add, smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_one, smul_eq_mul] at c ⊢
  linear_combination c
end
theorem genusZero_LP_holds : LieWordsAgainstMatrix := by
  intro C n J _ _ _ _ Y dY ξ dξ i L h0 hL hξ hg ht
  have : Nonempty n := not_isEmpty_iff.1 fun _ => hξ ⟨0, Subsingleton.elim _ _⟩
  let f : Matrix n n (DualNumber C) →ₗ[C] Matrix n n C := (TrivSqZeroExt.fstHom C C C).toLinearMap.mapMatrix
  let s : Matrix n n (DualNumber C) →ₗ[C] Matrix n n C := (TrivSqZeroExt.sndHom C C).mapMatrix
  have hf : ∀ x y, f (x * y) = f x * f y := fun x y => by ext; simp [f, mul_apply]
  have hs : ∀ x y, s (x * y) = f x * s y + s x * f y := fun x y => by ext; simp [f, s, mul_apply, Finset.sum_add_distrib]
  have e : ∀ a, f (L (.of a)) = Y a ∧ s (L (.of a)) = dY a := fun a => by rw [h0]; exact ⟨rfl, rfl⟩
  simpa only [e] using exists_inner_mod_scalar_of_trace_eq_zero (by simp) f s (fun x y => by simp only [Ring.lie_def, map_sub, hf]) (fun x y => by simp only [Ring.lie_def, map_sub, hs]; abel) ξ dξ i L hL hξ
    (by simpa only [e] using hg) fun v w a b => by
      rw [trace_mul_comm, ← trace_add, ← ht v w a b]
      exact (congrArg trace (hs _ (du (fun _ => ξ) (fun _ => dξ) ()))).symm.trans (by simp [s, trace, TrivSqZeroExt.snd_sum])
end ProPGrothendieck.SurfaceGroupOuterActions.K
