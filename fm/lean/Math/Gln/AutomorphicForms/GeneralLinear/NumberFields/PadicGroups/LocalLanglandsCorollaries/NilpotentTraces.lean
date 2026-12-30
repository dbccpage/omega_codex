import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.IsomorphismClasses

open Module LinearMap Submodule Polynomial TensorProduct
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection.OperationsLc
open ClassesLc
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {N F H T A : End ℂ V} {N' F' H' T' : End ℂ V'} {y c : ℂ}

variable (N F H T y) in
structure Tri : Prop where
  nf x : N (F x) = F (N x) + H x
  hn x : H (N x) = N (H x) + (2 : ℂ) • N x
  span : ⊤ ≤ span ℂ {x | ∃ j : ℤ, H x = (j : ℂ) • x ∧ T x = y ^ j • x}

theorem Tri.prod (h : Tri N F H T y) (h' : Tri N' F' H' T' y) : Tri (N.prodMap N') (F.prodMap F') (H.prodMap H') (T.prodMap T') y := by
  refine ⟨fun x => Prod.ext (h.nf _) (h'.nf _), fun x => Prod.ext (h.hn _) (h'.hn _), ?_⟩
  rw [← sup_range_inl_inr, range_eq_map, range_eq_map, ← top_unique h.span, ← top_unique h'.span, Submodule.map_span, Submodule.map_span]
  refine sup_le (span_mono ?_) (span_mono ?_) <;> rintro _ ⟨x, ⟨j, a, b⟩, rfl⟩ <;> exact ⟨j, by simp [a], by simp [b]⟩
theorem Tri.tensor (y0 : y ≠ 0) (h : Tri N F H T y) (h' : Tri N' F' H' T' y) :
    Tri (TensorProduct.map N 1 + TensorProduct.map 1 N') (TensorProduct.map F 1 + TensorProduct.map 1 F') (TensorProduct.map H 1 + TensorProduct.map 1 H') (TensorProduct.map T T') y := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · induction x with
    | tmul a b => simp [h.nf, h'.nf, add_tmul, tmul_add]; abel
    | add a b p q => simp only [map_add _ a b, map_add, p, q]; abel
  · induction x with
    | tmul a b => simp [h.hn, h'.hn, add_tmul, tmul_add, smul_tmul']; abel
    | add a b p q => simp only [map_add _ a b, map_add, p, q, smul_add]; abel
  · rw [← map₂_mk_top_top_eq_top, ← top_unique h.span, ← top_unique h'.span, map₂_span_span]
    refine span_mono ?_
    rintro _ ⟨x, ⟨i, a, b⟩, z, ⟨j, d, e⟩, rfl⟩
    exact ⟨i + j, by simp [a, d, add_smul, smul_tmul'], by simp [b, e, zpow_add₀ y0, ← smul_tmul', smul_smul, mul_comm]⟩
theorem Tri.pow (h : Tri N F H T y) (k : ℕ) (x) : H ((N ^ k) x) = (N ^ k) (H x) + (2 * k : ℂ) • (N ^ k) x ∧
    (N ^ (k + 1)) (F x) = F ((N ^ (k + 1)) x) + (k + 1 : ℂ) • (H ((N ^ k) x) - (k : ℂ) • (N ^ k) x) := by
  induction k with
  | zero => simp [h.nf]
  | succ k ih =>
    rw [pow_succ' N (k + 1), End.mul_apply, ih.2]
    simp only [pow_succ', End.mul_apply, h.hn, h.nf, ih.1, map_add, map_sub, map_smul, Nat.cast_succ]
    constructor <;> module
theorem Tri.inv (h : Tri N F H T y) (k : ℕ) : lay N k ≤ (lay N k).comap H := by
  rintro _ ⟨a, x, rfl⟩
  refine ⟨?_, H x + (2 * k : ℂ) • x, by simp [(h.pow k x).1]⟩
  simpa [mem_ker.1 a] using (h.hn ((N ^ k) x)).symm
theorem Tri.down (h : Tri N F H T y) (k : ℕ) (x) (m : x ∈ lay N k) : H x - (k : ℂ) • x ∈ lay N (k + 1) := by
  refine ⟨sub_mem (h.inv k m).1 (smul_mem _ _ m.1), ?_⟩
  obtain ⟨a, x, rfl⟩ := m
  refine (smul_mem_iff _ (Nat.cast_add_one_ne_zero (R := ℂ) k)).1 ⟨F x, ?_⟩
  rw [(h.pow k x).2, pow_succ', End.mul_apply, mem_ker.1 a]; simp

variable [FiniteDimensional ℂ V]
theorem Tri.dual (h : Tri N F H T y⁻¹) : Tri (-N.dualMap) (-F.dualMap) (-H.dualMap) T.dualMap y := by
  refine ⟨fun l => LinearMap.ext fun x => by simp [h.nf], fun l => LinearMap.ext fun x => by simp [h.hn], ?_⟩
  let b := Basis.ofSpan h.span
  have := Module.Finite.finite_basis b
  choose j p q using fun i => Basis.ofSpan_subset h.span ⟨i, rfl⟩
  rw [← b.dualBasis.span_eq]
  refine span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨-j i, b.ext fun k => ?_, b.ext fun k => ?_⟩ <;> simp only [b, LinearMap.neg_apply, dualMap_apply, p, q, map_smul, LinearMap.smul_apply, Basis.dualBasis_apply_self] <;> split_ifs <;> simp [*]
theorem poly (H : End ℂ V) (y : ℂ) (k : ℤ) : ∃ f : ℂ[X], f.eval (k : ℂ) = y ^ k ∧ ∀ (j : ℤ) x, H x = (j : ℂ) • x → aeval H f x = y ^ j • x := by
  have fin := (End.finite_hasEigenvalue H).preimage (f := Int.cast) Int.cast_injective.injOn
  refine ⟨Lagrange.interpolate (insert k fin.toFinset) Int.cast (y ^ ·), Lagrange.eval_interpolate_at_node _ Int.cast_injective.injOn (by simp), fun j x e => ?_⟩
  rcases eq_or_ne x 0 with rfl | n
  · simp
  rw [End.aeval_apply_of_mem_apply_eq_smul e, Lagrange.eval_interpolate_at_node _ Int.cast_injective.injOn
    (Finset.mem_insert_of_mem (fin.mem_toFinset.2 (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 e, n⟩)))]
theorem Tri.link (h : Tri N F H T y) {U : Submodule ℂ V} (i : U ≤ U.comap H) (k : ℤ) (x) (m : H x - (k : ℂ) • x ∈ U) : T x - y ^ k • x ∈ U := by
  obtain ⟨f, a, b⟩ := poly H y k
  obtain rfl : T = aeval H f := ext_on (top_unique h.span) fun x ⟨j, d, e⟩ => e.trans (b j x d).symm
  obtain ⟨q, e⟩ := X_sub_C_dvd_sub_C_eval (a := (k : ℂ)) (p := f)
  have := congrArg (aeval H · x) (e.trans (mul_comm ..))
  simp only [map_sub, map_mul, aeval_C, aeval_X, a, LinearMap.sub_apply, End.mul_apply, algebraMap_end_apply] at this
  rw [this, ← map_sub]
  exact aeval_apply_smul_mem_of_le_comap m q H i
theorem Tri.tn (y0 : y ≠ 0) (h : Tri N F H T y) (x) : T (N x) = y ^ 2 • N (T x) := by
  refine LinearMap.congr_fun (ext_on (f := T ∘ₗ N) (g := y ^ 2 • N ∘ₗ T) (top_unique h.span) fun x ⟨j, d, e⟩ => ?_) x
  have := h.link bot_le (j + 2) (N x) (by simp [h.hn, d, add_smul])
  simpa [e, sub_eq_zero, zpow_add₀ y0, smul_smul, mul_comm] using this
theorem tr_step {U W : Submodule ℂ V} {B : End ℂ V} (le : W ≤ U) (a : ∀ x ∈ U, A x ∈ U) (a' : ∀ x ∈ W, A x ∈ W) (b : ∀ x ∈ U, B x ∈ U) (b' : ∀ x ∈ W, B x ∈ W) (h : ∀ x ∈ U, B x - c • A x ∈ W) :
    tr B U - tr B W = (tr A U - tr A W) * c := by
  have e (A : End ℂ V) (a : ∀ x ∈ U, A x ∈ U) (a' : ∀ x ∈ W, A x ∈ W) := tr_map (A' := W.mapQ W A a') W.mkQ one_ne_zero (by simp) a
  have i (A : End ℂ V) (a : ∀ x ∈ U, A x ∈ U) (a' : ∀ x ∈ W, A x ∈ W) : ∀ x ∈ U.map W.mkQ, W.mapQ W A a' x ∈ U.map W.mkQ := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨_, a x m, rfl⟩
  rw [e A a a', e B b b', ker_mkQ, inf_eq_left.2 le, tr_eq (i A a a'), tr_eq (i B b b'), add_sub_cancel_left, add_sub_cancel_left, inv_one, one_mul, one_mul, mul_comm, ← smul_eq_mul, ← map_smul]
  congr 1
  ext ⟨_, x, m, rfl⟩
  exact (Submodule.Quotient.eq W).2 (h x m)
omit [FiniteDimensional ℂ V] in
theorem keeps (c0 : c ≠ 0) (a : ∀ x, A (N x) = c • N (A x)) (k : ℕ) : (∀ x ∈ range (N ^ k), A x ∈ range (N ^ k)) ∧ ∀ x ∈ lay N k, A x ∈ lay N k := by
  have : ∀ x ∈ range (N ^ k), A x ∈ range (N ^ k) := by
    induction k with
    | zero => simp [End.one_eq_id]
    | succ k ih =>
      rw [range_succ]
      rintro _ ⟨x, m, rfl⟩
      exact a x ▸ smul_mem _ _ ⟨_, ih x m, rfl⟩
  exact ⟨this, fun x m => ⟨by simpa [mem_ker.1 m.1, c0] using (a x).symm, this x m.2⟩⟩
theorem Tri.trace (y0 : y ≠ 0) (c0 : c ≠ 0) (h : Tri N F H T y) (a : ∀ x, A (N x) = c • N (A x)) {m : ℕ} (z : N ^ m = 0) :
    trace ℂ V (A * T) = ∑ k ∈ Finset.range m, (tr A (lay N k) - tr A (lay N (k + 1))) * y ^ k * ∑ j ∈ Finset.range (k + 1), (y ^ 2 * c)⁻¹ ^ j := by
  have b x : (A * T) (N x) = (y ^ 2 * c) • N ((A * T) x) := by simp [h.tn y0, a, mul_smul]
  have d : y ^ 2 * c ≠ 0 := by simp [y0, c0]
  have (k : ℕ) : LinearMap.trace ℂ V (A * T) = ∑ j ∈ Finset.range k, (y ^ 2 * c)⁻¹ ^ j * tr (A * T) (lay N j) + (y ^ 2 * c)⁻¹ ^ k * tr (A * T) (range (N ^ k)) := by
    induction k with
    | zero => simp [End.one_eq_id, tr_top]
    | succ k ih => rw [ih, tr_map N d b (keeps d b k).1, Finset.sum_range_succ, range_succ, lay]; ring
  rw [this m, telescope, lay_eq_bot_of_pow_eq_zero z le_rfl, z, range_zero, tr_bot, mul_zero, mul_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tr_step (c := y ^ k) (U := lay N k) (W := lay N (k + 1)) (inf_le_inf_left _ (range_le k)) (keeps c0 a k).2 (keeps c0 a _).2 (keeps d b k).2 (keeps d b _).2 fun x m => ?_]
  simpa using (keeps c0 a _).2 _ (h.link (h.inv _) k x (h.down k x m))
theorem jordan {m : ℕ} (z : N ^ m = 0) : ∃ (d : ℕ) (k : Fin d → ℕ) (f : (Fin d → ℂ[X]) →ₗ[ℂ] V), range f = ⊤ ∧ (∀ g, N (f g) = f ((X : ℂ[X]) • g)) ∧ ∀ g, f g = 0 ↔ ∀ i, X ^ k i ∣ g i := by
  obtain ⟨d, k, ⟨e⟩⟩ := torsion_by_prime_power_decomposition (M := AEval' N) (irreducible_X (R := ℂ)) fun x => ⟨⟨X ^ m, m, rfl⟩, (AEval'.X_pow_smul_of N x m).trans (z ▸ rfl)⟩
  let e' := e.trans (DirectSum.linearEquivFunOnFintype ..)
  let f : (Fin d → ℂ[X]) →ₗ[ℂ[X]] AEval' N := e'.symm.toLinearMap ∘ₗ pi fun i => mkQ _ ∘ₗ proj i
  refine ⟨d, k, (AEval'.of N).symm.toLinearMap ∘ₗ f.restrictScalars ℂ, range_eq_top.2 fun x => ?_, fun g => ?_, fun g => ?_⟩
  · choose g h using fun i => mkQ_surjective _ (e' (AEval'.of N x) i)
    exact ⟨g, (LinearEquiv.symm_apply_eq _).2 (e'.symm_apply_eq.2 (_root_.funext h))⟩
  · exact (AEval'.of_symm_X_smul ..).symm.trans (congrArg _ (f.map_smul ..).symm)
  · simp [f, funext_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
theorem exists_tri {m : ℕ} (z : N ^ m = 0) (y : ℂ) : ∃ F H T, Tri N F H T y := by
  obtain ⟨d, k, f, o, a, b⟩ := jordan z
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective o
  let F₀ : End ℂ (Fin d → ℂ[X]) := pi fun i => derivative ∘ₗ (mulLeft ℂ (k i : ℂ[X]) - mulLeft ℂ X ∘ₗ derivative) ∘ₗ proj i
  have e g i : F₀ g i = derivative ((k i : ℂ[X]) * g i - X * derivative (g i)) := rfl
  have p (j : ℕ) : X * derivative (X ^ j : ℂ[X]) = (j : ℂ[X]) * X ^ j := by cases j <;> simp [derivative_X_pow_succ]; ring
  obtain ⟨F, hF⟩ : ∃ F : End ℂ V, ∀ g, F (f g) = f (F₀ g) := ⟨f ∘ₗ F₀ ∘ₗ s, fun g => sub_eq_zero.1 <| by
    simp only [comp_apply, ← map_sub]
    refine (b _).2 fun i => ?_
    obtain ⟨q, h⟩ := (b (s (f g) - g)).1 (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hs _) i
    rw [e, h, show (k i : ℂ[X]) * (X ^ k i * q) - X * derivative (X ^ k i * q) = X ^ (k i + 1) * -derivative q by rw [derivative_mul]; linear_combination -q * p (k i), derivative_mul, derivative_X_pow_succ]
    exact ⟨_, by rw [pow_succ, mul_comm (C _), mul_assoc, mul_assoc, ← mul_add]⟩⟩
  have n i (j : ℕ) : N (f (Pi.single i (X ^ j))) = f (Pi.single i (X ^ (j + 1))) := by rw [a, ← Pi.single_smul, pow_succ', smul_eq_mul]
  have h i (j : ℕ) : (N * F - F * N) (f (Pi.single i (X ^ j))) = ((2 * j + 1 - k i : ℤ) : ℂ) • f (Pi.single i (X ^ j)) := by
    rw [LinearMap.sub_apply, End.mul_apply, End.mul_apply, n, hF, hF, a, ← map_sub, ← f.map_smul]
    congr 1; funext l
    rcases eq_or_ne l i with rfl | u
    · simp only [Pi.sub_apply, Pi.smul_apply, e, Pi.single_eq_same, p, smul_eq_mul, smul_eq_C_mul]
      simp [derivative_X_pow_succ, map_ofNat]
      linear_combination (k l - j : ℂ[X]) * p j
    · simp [e, u]
  have t : span ℂ (Set.range fun x : Fin d × ℕ => f (Pi.single x.1 (X ^ x.2))) = ⊤ := by
    rw [← o, range_eq_map, ← (Pi.basis fun _ => basisMonomials ℂ).span_eq, Submodule.map_span, ← Set.range_comp]
    congr 1; ext; simp [monomial_one_right_eq_X_pow]
  obtain ⟨q, -, r⟩ := poly (N * F - F * N) y 0
  refine ⟨F, N * F - F * N, aeval (N * F - F * N) q, by simp, LinearMap.congr_fun (ext_on_range (f := (N * F - F * N) ∘ₗ N) (g := N ∘ₗ (N * F - F * N) + (2 : ℂ) • N) t fun x => ?_), t.ge.trans (span_mono ?_)⟩
  · simp only [comp_apply, LinearMap.add_apply, LinearMap.smul_apply, n, h, map_smul, ← add_smul]
    congr 1; push_cast; ring
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, h .., r _ _ (h ..)⟩

end GeneralLinearForms.LocalBijection.OperationsLc
