import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open Polynomial ProPGrothendieck.SenTheoryCharts
variable {K B ι : Type*} [NontriviallyNormedField K] [NormedCommRing B] [NormedAlgebra K B]
structure IsCircleFunctionRing (e : ι → B →ₐ[K] K) (T : B) : Prop where
  nm : ∀ a M, ‖a‖ ≤ M ↔ ∀ V, ‖e V a‖ ≤ M
  one : ∀ V, ‖e V T‖ = 1
  den : ∀ z : K, ‖z‖ = 1 → ∀ ε > 0, ∃ V, ‖e V T - z‖ < ε
  rat : ∀ a : B, ∀ ε > 0, ∃ (f : B) (P Q : K[X]), (∀ y, ‖y‖ = 1 → Q.eval y ≠ 0) ∧ aeval T Q * f = aeval T P ∧ ‖a - f‖ ≤ ε
  un : IsUnit T
variable {e : ι → B →ₐ[K] K} {T : B}
theorem algHom_aeval_eq_eval_apply (f : B →ₐ[K] K) (P : K[X]) : f (aeval T P) = P.eval (f T) := by rw [← aeval_algHom_apply, coe_aeval_eq_eval]
theorem IsCircleFunctionRing.le (h : IsCircleFunctionRing e T) (V : ι) (a : B) : ‖e V a‖ ≤ ‖a‖ := (h.nm a _).1 le_rfl V
theorem IsCircleFunctionRing.norm_le_norm_algebraMap_add_sub_mul (h : IsCircleFunctionRing e T) {z : K} (hz : ‖z‖ = 1) (w : K) (a : B) : ‖w‖ ≤ ‖algebraMap K B w + (T - algebraMap K B z) * a‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨V, hV⟩ := h.den z hz (ε / (‖a‖ + 1)) (by positivity)
  have h1 := h.le V (algebraMap K B w + (T - algebraMap K B z) * a)
  simp only [map_add, map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
  have h2 : ‖(e V T - z) * e V a‖ ≤ ε := by
    rw [norm_mul]
    rw [lt_div_iff₀ (by positivity)] at hV
    have := h.le V a
    nlinarith [norm_nonneg (e V T - z)]
  have h3 := norm_sub_le (w + (e V T - z) * e V a) ((e V T - z) * e V a)
  rw [add_sub_cancel_right] at h3
  linarith
variable [IsUltrametricDist K] [IsAlgClosed K] [IsUltrametricDist B]
theorem norm_eval_le_of_far_from_roots (P : K[X]) {t s : K} (ht : ‖t‖ = 1) (hs : ‖s‖ = 1) (g : ∀ a ∈ P.roots, 1 ≤ ‖s - a‖) : ‖P.eval t‖ ≤ ‖P.eval s‖ :=
  norm_eval_le_of_coeff_mul_pow_le P t fun i => by simpa [ht, hs] using gauss_norm_coeff_mul_pow_le_norm_eval_of_generic P s (by simpa only [hs] using g) i
omit [IsUltrametricDist B] in
theorem IsCircleFunctionRing.pt (h : IsCircleFunctionRing e T) {S : Set K} (hS : S.Finite) : ∃ V, ∀ s ∈ S, 1 ≤ ‖e V T - s‖ := by
  obtain ⟨z, h1, h2⟩ := exists_generic_point_on_circle hS 0 (one_ne_zero (α := K))
  obtain ⟨V, hV⟩ := h.den z (by simpa using h1) 1 one_pos
  refine ⟨V, fun s hs => not_lt.1 fun l => ?_⟩
  have h3 : 1 ≤ ‖z - s‖ := by rw [h2 s hs, norm_one]; exact le_max_left _ _
  have h4 := IsUltrametricDist.norm_add_le_max (e V T - s) (-(e V T - z))
  rw [norm_neg, show e V T - s + -(e V T - z) = z - s by ring] at h4
  exact absurd (h3.trans h4) (not_le.2 (max_lt l hV))
theorem IsCircleFunctionRing.gen (h : IsCircleFunctionRing e T) (a : B) : ∃ S : Set K, S.Finite ∧ ∀ V, (∀ s ∈ S, 1 ≤ ‖e V T - s‖) → ‖e V a‖ = ‖a‖ := by
  classical
  rcases eq_or_ne a 0 with rfl | n
  · exact ⟨∅, Set.finite_empty, fun _ _ => by simp⟩
  have n := norm_pos_iff.2 n
  obtain ⟨f, P, Q, q, r, l⟩ := h.rat a (‖a‖ / 2) (by positivity)
  have l : ‖a - f‖ < ‖a‖ := by linarith
  refine ⟨P.roots.toFinset, Finset.finite_toSet _, fun V g => (h.le V a).antisymm (not_lt.1 fun m => ?_)⟩
  have r' : ∀ W, ‖Q.eval (e W T)‖ * ‖e W f‖ = ‖P.eval (e W T)‖ := fun W => by rw [← norm_mul, ← algHom_aeval_eq_eval_apply, ← algHom_aeval_eq_eval_apply, ← map_mul, r]
  have h1 : ‖f‖ ≤ ‖e V f‖ := (h.nm _ _).2 fun W => by
    have a1 := norm_eval_le_of_far_from_roots P (h.one W) (h.one V) (by simpa only [Finset.mem_coe, Multiset.mem_toFinset] using g)
    have a2 := norm_eval_le_of_far_from_roots Q (h.one V) (h.one W) fun y hy => by
      rw [norm_sub_eq_max_of_norm_ne_norm (by rw [h.one]; exact fun k => q y k.symm (isRoot_of_mem_roots hy)), h.one]; exact le_max_left _ _
    rw [← r', ← r'] at a1
    exact le_of_mul_le_mul_left (a1.trans (mul_le_mul_of_nonneg_right a2 (norm_nonneg _))) (norm_pos_iff.2 (q _ (h.one W)))
  have h2 := IsUltrametricDist.norm_add_le_max (e V a) (-e V (a - f))
  rw [norm_neg, map_sub, neg_sub, add_sub_cancel, ← map_sub] at h2
  have h3 := IsUltrametricDist.norm_add_le_max (a - f) f
  rw [sub_add_cancel] at h3
  exact absurd h3 (not_le.2 (max_lt l (h1.trans_lt (h2.trans_lt (max_lt m ((h.le V _).trans_lt l))))))
theorem IsCircleFunctionRing.mul (h : IsCircleFunctionRing e T) (a b : B) : ‖a * b‖ = ‖a‖ * ‖b‖ := by
  obtain ⟨S, s, k⟩ := h.gen a
  obtain ⟨S', s', k'⟩ := h.gen b
  obtain ⟨V, g⟩ := h.pt (s.union s')
  refine (norm_mul_le a b).antisymm ?_
  rw [← k V fun x m => g x (.inl m), ← k' V fun x m => g x (.inr m), ← norm_mul, ← map_mul]
  exact h.le V _
omit [IsUltrametricDist B] in
theorem IsCircleFunctionRing.cst (h : IsCircleFunctionRing e T) {a : B} {r : ℝ} (k : ∀ V, ‖e V a‖ = r) : ‖a‖ = r := by
  obtain ⟨V, -⟩ := h.pt Set.finite_empty
  exact ((h.nm _ _).2 fun W => (k W).le).antisymm (k V ▸ h.le V a)
omit [IsUltrametricDist B] in
theorem IsCircleFunctionRing.k (h : IsCircleFunctionRing e T) (w : K) : ‖algebraMap K B w‖ = ‖w‖ := h.cst fun V => by simp
omit [IsUltrametricDist B] in
theorem IsCircleFunctionRing.lin (h : IsCircleFunctionRing e T) {z : K} (hz : ‖z‖ = 1) : ‖T - algebraMap K B z‖ = 1 := by
  obtain ⟨V, g⟩ := h.pt (Set.finite_singleton z)
  refine ((h.nm _ _).2 fun W => ?_).antisymm ((g z rfl).trans (by simpa using h.le V (T - algebraMap K B z)))
  have := IsUltrametricDist.norm_add_le_max (e W T) (-z)
  simpa [h.one, hz, sub_eq_add_neg] using this
theorem IsCircleFunctionRing.unit (h : IsCircleFunctionRing e T) (u : Bˣ) (V : ι) : ‖e V u‖ = ‖u.1‖ := by
  have h1 : ‖u.1‖ * ‖u⁻¹.1‖ = 1 := by rw [← h.mul, u.mul_inv]; simpa using h.k 1
  have h2 : ‖e V u‖ * ‖e V u⁻¹.1‖ = 1 := by rw [← norm_mul, ← map_mul, u.mul_inv, map_one, norm_one]
  have h3 := h.le V u⁻¹.1
  have h4 : 0 < ‖u⁻¹.1‖ := (norm_nonneg _).lt_of_ne fun k => by simp [← k] at h1
  refine (h.le V _).antisymm (le_of_mul_le_mul_right ?_ h4)
  rw [h1, ← h2]; gcongr
theorem IsCircleFunctionRing.iso (h : IsCircleFunctionRing e T) {z : K} (hz : ‖z‖ = 1) (w : K) (a : B) : ‖algebraMap K B w + (T - algebraMap K B z) * a‖ = max ‖w‖ ‖a‖ := by
  have h1 : ‖(T - algebraMap K B z) * a‖ = ‖a‖ := by rw [h.mul, h.lin hz, one_mul]
  refine le_antisymm (by simpa only [h1, h.k] using IsUltrametricDist.norm_add_le_max (algebraMap K B w) ((T - algebraMap K B z) * a)) (max_le (h.norm_le_norm_algebraMap_add_sub_mul hz w a) ?_)
  have := IsUltrametricDist.norm_add_le_max (algebraMap K B w + (T - algebraMap K B z) * a) (-algebraMap K B w)
  rw [norm_neg, h.k, max_eq_left (h.norm_le_norm_algebraMap_add_sub_mul hz w a), add_neg_cancel_comm, h1] at this
  exact this
variable [CompleteSpace K] [CompleteSpace B]
theorem IsCircleFunctionRing.div (h : IsCircleFunctionRing e T) {z : K} (hz : ‖z‖ = 1) (a : B) : ∃ w a', ‖a'‖ ≤ ‖a‖ ∧ a = algebraMap K B w + (T - algebraMap K B z) * a' := by
  let φ : K × B →+ B := (algebraMap K B).toAddMonoidHom.coprod (AddMonoidHom.mulLeft (T - algebraMap K B z))
  have c : IsClosed (Set.range φ) := (AddMonoidHomClass.isometry_of_norm φ fun x => h.iso hz x.1 x.2).isClosedEmbedding.isClosed_range
  obtain ⟨x, rfl⟩ : a ∈ Set.range φ := by
    rw [← c.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f, P, Q, q, r, l⟩ := h.rat a (ε / 2) (by positivity)
    refine ⟨f, ?_, by rw [dist_eq_norm]; linarith⟩
    obtain ⟨P', hP⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := z)
    obtain ⟨Q', hQ⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := z)
    have hP := congrArg (aeval T) hP
    have hQ := congrArg (aeval T) hQ
    simp only [map_sub, map_mul, aeval_C, aeval_X] at hP hQ
    have i : algebraMap K B (Q.eval z)⁻¹ * algebraMap K B (Q.eval z) = 1 := by rw [← map_mul, inv_mul_cancel₀ (q z hz), map_one]
    refine ⟨((Q.eval z)⁻¹ * P.eval z, algebraMap K B (Q.eval z)⁻¹ * (aeval T P' - aeval T Q' * f)), ?_⟩
    show algebraMap K B (_ * _) + (T - algebraMap K B z) * (_ * (_ - _ * f)) = f
    rw [map_mul]
    linear_combination f * i - algebraMap K B (Q.eval z)⁻¹ * (r + hP - f * hQ)
  exact ⟨x.1, x.2, (le_max_right _ _).trans (h.iso hz x.1 x.2).ge, rfl⟩
omit [CompleteSpace K] in
theorem IsCircleFunctionRing.add (h : IsCircleFunctionRing e T) {u t : B} (hu : IsUnit u) (l : ‖t‖ < ‖u‖) : IsUnit (u - t) := by
  obtain ⟨u, rfl⟩ := hu
  have : u.1 - t = u * (1 - u⁻¹.1 * t) := by simp [mul_sub]
  rw [this]
  refine u.isUnit.mul (isUnit_one_sub_of_norm_lt_one (lt_of_mul_lt_mul_left ?_ (norm_nonneg u.1)))
  rwa [← h.mul, mul_one, u.mul_inv_cancel_left]
omit [CompleteSpace K] in
theorem IsCircleFunctionRing.off (h : IsCircleFunctionRing e T) {z : K} (hz : ‖z‖ ≠ 1) : IsUnit (T - algebraMap K B z) := by
  rcases hz.lt_or_gt with l | l
  · exact h.add h.un (by rwa [h.k, h.cst h.one])
  · rw [← neg_sub, IsUnit.neg_iff]
    exact h.add ((Ne.isUnit (norm_pos_iff.1 (one_pos.trans l))).map _) (by rwa [h.k, h.cst h.one])
omit [IsUltrametricDist K] [CompleteSpace K] in
theorem polynomial_induction_linear_factors {Φ : K[X] → Prop} (h0 : ∀ a, a ≠ 0 → Φ (C a)) (h1 : ∀ y P, P ≠ 0 → Φ P → Φ ((X - C y) * P)) (P : K[X]) (n : P ≠ 0) : Φ P := by
  induction d : P.natDegree generalizing P with
  | zero => rw [eq_C_of_natDegree_eq_zero d] at n ⊢; exact h0 _ (by simpa using n)
  | succ d ih =>
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hy
    have q := right_ne_zero_of_mul n
    rw [natDegree_mul (X_sub_C_ne_zero y) q, natDegree_X_sub_C] at d
    exact h1 y Q q (ih Q q (by omega))
theorem IsCircleFunctionRing.rem (h : IsCircleFunctionRing e T) (P : K[X]) (n : P ≠ 0) : ∀ x : B, ∃ (r : K[X]) (v : B), r.natDegree ≤ P.natDegree ∧ x = aeval T r + aeval T P * v ∧ ‖aeval T P * v‖ ≤ ‖x‖ := by
  refine polynomial_induction_linear_factors (Φ := fun P => ∀ x : B, ∃ (r : K[X]) (v : B), r.natDegree ≤ P.natDegree ∧ x = aeval T r + aeval T P * v ∧ ‖aeval T P * v‖ ≤ ‖x‖) (fun a n x => ?_) (fun y P n ih x => ?_) P n
  · have : aeval T (C a) * (algebraMap K B a⁻¹ * x) = x := by rw [aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ n, map_one, one_mul]
    exact ⟨0, _, by simp, by rw [this]; simp, (congrArg norm this).le⟩
  · obtain ⟨w, x', l, k⟩ : ∃ w x', ‖T - algebraMap K B y‖ * ‖x'‖ ≤ ‖x‖ ∧ x = algebraMap K B w + (T - algebraMap K B y) * x' := by
      by_cases hy : ‖y‖ = 1
      · simpa only [h.lin hy, one_mul] using h.div hy x
      · obtain ⟨u, hu⟩ := h.off hy
        exact ⟨0, u⁻¹.1 * x, by rw [← hu, ← h.mul, u.mul_inv_cancel_left], by simp [← hu]⟩
    obtain ⟨r, v, d, k', l'⟩ := ih x'
    refine ⟨C w + (X - C y) * r, v, ?_, ?_, ?_⟩
    · rw [natDegree_C_add, natDegree_mul (X_sub_C_ne_zero y) n]
      exact natDegree_mul_le.trans (by omega)
    · rw [k, k']; simp only [map_add, map_mul, map_sub, aeval_C, aeval_X]; ring
    · simp only [map_mul, map_sub, aeval_C, aeval_X]
      rw [mul_assoc, h.mul]
      exact (mul_le_mul_of_nonneg_left l' (norm_nonneg _)).trans l
theorem IsCircleFunctionRing.dvd (h : IsCircleFunctionRing e T) {a : B} (n : a ≠ 0) : ∃ R : K[X], R ≠ 0 ∧ ∃ v, a * v = aeval T R := by
  have n := norm_pos_iff.2 n
  obtain ⟨f, P, Q, q, r, l⟩ := h.rat a (‖a‖ / 3) (by positivity)
  have l1 := norm_add_le (a - f) f
  rw [sub_add_cancel] at l1
  have p0 : P ≠ 0 := by
    rintro rfl
    obtain ⟨V, -⟩ := h.pt Set.finite_empty
    have := h.mul (aeval T Q) f
    rw [r, map_zero, norm_zero, zero_eq_mul] at this
    rcases this with k | k
    · exact q _ (h.one V) (by rw [← algHom_aeval_eq_eval_apply, norm_eq_zero.1 k, map_zero])
    · linarith
  let F : Submodule K B := LinearMap.range (LinearMap.mulLeft K a) ⊔ (degreeLT K (P.natDegree + 1)).map (aeval T).toLinearMap
  have c : IsClosed (F : Set B) := by
    refine Submodule.isClosed_sup_finiteDimensional _ _ (AntilipschitzWith.isClosed_range (K := ‖a‖₊⁻¹) (AddMonoidHomClass.antilipschitz_of_bound (LinearMap.mulLeft K a) fun x => ?_)
      (AddMonoidHomClass.uniformContinuous_of_bound (LinearMap.mulLeft K a) ‖a‖ (norm_mul_le a)))
    simp [h.mul, n.ne']
  have m : T ^ (P.natDegree + 1) ∈ F := by
    by_contra m
    obtain ⟨x, m, k⟩ := riesz_lemma c ⟨_, m⟩ (show (3 / 4 : ℝ) < 1 by norm_num)
    obtain ⟨s, v, d, k1, k2⟩ := h.rem P p0 x
    have k3 := k (a * (aeval T Q * v) + aeval T s) (Submodule.add_mem_sup ⟨_, rfl⟩ ⟨s, mem_degreeLT.2 (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le d)), rfl⟩)
    rw [show x - (a * (aeval T Q * v) + aeval T s) = -(a - f) * (aeval T Q * v) by linear_combination k1 - v * r, h.mul, norm_neg] at k3
    rw [show aeval T P * v = f * (aeval T Q * v) by linear_combination -v * r, h.mul] at k2
    have k4 := mul_le_mul_of_nonneg_right (show ‖a - f‖ ≤ ‖f‖ / 2 by linarith) (norm_nonneg (aeval T Q * v))
    exact m ((norm_le_zero_iff.1 (show ‖x‖ ≤ 0 by linarith)).symm ▸ F.zero_mem)
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨s, d, rfl⟩, k⟩ := Submodule.mem_sup.1 m
  exact ⟨_, (monic_X_pow_sub (mem_degreeLT.1 d)).ne_zero, v, by simp [← k]⟩
theorem IsCircleFunctionRing.exists_weierstrass_factorisation_circle_function (h : IsCircleFunctionRing e T) {a : B} (n : a ≠ 0) :
    ∃ (l : List K) (u : Bˣ), (∀ z ∈ l, ‖z‖ = 1) ∧ a = (l.map fun z => T - algebraMap K B z).prod * u ∧ ∀ W, ‖e W u‖ = ‖a‖ := by
  obtain ⟨R, n, v, k⟩ := h.dvd n
  refine polynomial_induction_linear_factors (Φ := fun R => ∀ a v : B, a * v = aeval T R → ∃ (l : List K) (u : Bˣ), (∀ z ∈ l, ‖z‖ = 1) ∧ a = (l.map fun z => T - algebraMap K B z).prod * u ∧ ∀ W, ‖e W u‖ = ‖a‖)
    (fun w n a v k => ?_) (fun y P _ ih a v k => ?_) R n a v k
  · obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_left (show IsUnit (a * v) by rw [k, aeval_C]; exact n.isUnit.map _)
    exact ⟨[], u, by simp, by simp, h.unit u⟩
  simp only [map_mul, map_sub, aeval_C, aeval_X] at k
  by_cases hy : ‖y‖ = 1
  swap
  · obtain ⟨u, hu⟩ := h.off hy
    exact ih a (u⁻¹.1 * v) (by rw [mul_left_comm, k, ← hu, u.inv_mul_cancel_left])
  have cn : ∀ b b' : B, (T - algebraMap K B y) * b = (T - algebraMap K B y) * b' → b = b' := fun b b' k => by
    rwa [← sub_eq_zero, ← mul_sub, ← norm_eq_zero, h.mul, h.lin hy, one_mul, norm_eq_zero, sub_eq_zero] at k
  obtain ⟨w, a', -, rfl⟩ := h.div hy a
  obtain ⟨w', v', -, rfl⟩ := h.div hy v
  have z := h.norm_le_norm_algebraMap_add_sub_mul hy (w * w') (a' * (algebraMap K B w' + (T - algebraMap K B y) * v') + algebraMap K B w * v' - aeval T P)
  rw [show algebraMap K B (w * w') + _ = 0 by rw [map_mul]; linear_combination k, norm_zero, norm_le_zero_iff, mul_eq_zero] at z
  rcases z with rfl | rfl
  · rw [map_zero, zero_add] at k ⊢
    obtain ⟨l, u, h1, h2, h3⟩ := ih a' _ (cn _ _ ((mul_assoc _ _ _).symm.trans k))
    exact ⟨y :: l, u, List.forall_mem_cons.2 ⟨hy, h1⟩, by rw [List.map_cons, List.prod_cons, mul_assoc, ← h2], by simpa only [h.mul, h.lin hy, one_mul] using h3⟩
  · rw [map_zero, zero_add] at k
    exact ih _ v' (cn _ _ ((mul_left_comm _ _ _).trans k))
end ProPGrothendieck.PadicSimpsonCocycles
