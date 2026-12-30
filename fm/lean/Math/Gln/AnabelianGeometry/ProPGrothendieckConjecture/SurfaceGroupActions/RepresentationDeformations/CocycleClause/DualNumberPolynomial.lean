import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.GeneratorCentraliser

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] {g : ℕ}
def matrixActOnFamily (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) K) (y : Fin g ⊕ Fin g → A) (i : Fin g ⊕ Fin g) : A := ∑ k, S i k • y k
def symplecticContract (v : Fin g ⊕ Fin g → K) (y : Fin g ⊕ Fin g → A) : A := ∑ k, (J (Fin g) K *ᵥ v) k • y k
def c3H (a u : A) : ℕ → A → A
  | 0, _ => 0
  | N + 1, w => ⁅(fun t => ⁅a, t⁆)^[N] u, w⁆ - c3H a u N ⁅a, w⁆

theorem symplecticJ_mulVec_inl (v : Fin g ⊕ Fin g → K) (i) : (J (Fin g) K *ᵥ v) (.inl i) = - v (.inr i) := by
  simp [J, fromBlocks_mulVec, neg_mulVec]
theorem symplecticJ_mulVec_inr (v : Fin g ⊕ Fin g → K) (i) : (J (Fin g) K *ᵥ v) (.inr i) = v (.inl i) := by
  simp [J, fromBlocks_mulVec, neg_mulVec]
theorem symplecticContract_eq_sum (v : Fin g ⊕ Fin g → K) (y : Fin g ⊕ Fin g → A) :
    symplecticContract v y = ∑ i, (v (.inl i) • y (.inr i) - v (.inr i) • y (.inl i)) := by
  simp only [symplecticContract, Fintype.sum_sum_type, symplecticJ_mulVec_inl, symplecticJ_mulVec_inr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [neg_smul]; abel
theorem c3_mul (v : Fin g ⊕ Fin g → K) (t : A) (y : Fin g ⊕ Fin g → A) : mu (fun i => v i • t) y = t * symplecticContract v y := by
  simp [symplecticContract_eq_sum, mu, Finset.mul_sum, mul_sub]
theorem mu_smul_eq_neg_symplecticContract_mul (v : Fin g ⊕ Fin g → K) (t : A) (y : Fin g ⊕ Fin g → A) : mu y (fun i => v i • t) = -(symplecticContract v y * t) := by
  simp [symplecticContract_eq_sum, mu, Finset.sum_mul, sub_mul]
theorem symplecticContract_smul (v w : Fin g ⊕ Fin g → K) (t : A) : symplecticContract v (fun i => w i • t) = mu v w • t := by
  simp [symplecticContract_eq_sum, mu, Finset.sum_smul, sub_smul, smul_smul]
theorem symplecticContract_add_left (v w : Fin g ⊕ Fin g → K) (y : Fin g ⊕ Fin g → A) : symplecticContract (v + w) y = symplecticContract v y + symplecticContract w y := by
  simp [symplecticContract, mulVec_add, add_smul, Finset.sum_add_distrib]
theorem symplecticContract_add_right (v : Fin g ⊕ Fin g → K) (y z : Fin g ⊕ Fin g → A) : symplecticContract v (y + z) = symplecticContract v y + symplecticContract v z := by
  simp [symplecticContract, Finset.sum_add_distrib]
theorem symplecticContract_single_inr (v : Fin g ⊕ Fin g → K) (o) (D : A) : symplecticContract v (Pi.single (.inr o) D) = v (.inl o) • D := by
  simp [symplecticContract_eq_sum, Pi.single_apply]
theorem mu_add_left (x y z : Fin g ⊕ Fin g → A) : mu (x + y) z = mu x z + mu y z := by
  simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by noncomm_ring
theorem mu_add_right (x y z : Fin g ⊕ Fin g → A) : mu z (x + y) = mu z x + mu z y := by
  simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by noncomm_ring
theorem mu_single_inr_left (o) (D : A) (y : Fin g ⊕ Fin g → A) : mu (Pi.single (.inr o) D) y = -(D * y (.inl o)) := by
  simp [mu, Pi.single_apply]
theorem mu_single_inr_right (o) (D : A) (y : Fin g ⊕ Fin g → A) : mu y (Pi.single (.inr o) D) = y (.inl o) * D := by
  simp [mu, Pi.single_apply]
theorem matrixActOnFamily_mul (S T : Matrix _ _ K) (y : Fin g ⊕ Fin g → A) : matrixActOnFamily S (matrixActOnFamily T y) = matrixActOnFamily (S * T) y := by
  funext i
  simp only [matrixActOnFamily, mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm
theorem matrixActOnFamily_one (y : Fin g ⊕ Fin g → A) : matrixActOnFamily (1 : Matrix _ _ K) y = y := by
  funext i; simp [matrixActOnFamily, one_apply]
theorem c3_sum (S : Matrix _ _ K) (u : Fin g ⊕ Fin g → K) (y : Fin g ⊕ Fin g → A) : ∑ k, u k • matrixActOnFamily S y k = ∑ k, (Sᵀ *ᵥ u) k • y k := by
  simp only [matrixActOnFamily, mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul, transpose_apply]
  rw [Finset.sum_comm]; simp only [mul_comm]
theorem symplecticContract_symplectic_invariant {S : Matrix _ _ K} (h : S ∈ symplecticGroup (Fin g) K) (w : Fin g ⊕ Fin g → K) (y : Fin g ⊕ Fin g → A) :
    symplecticContract (S *ᵥ w) (matrixActOnFamily S y) = symplecticContract w y := by
  rw [symplecticContract, c3_sum, mulVec_mulVec, mulVec_mulVec, SymplecticGroup.mem_iff'.1 h, symplecticContract]
theorem mu_symplectic_invariant {S : Matrix _ _ K} (h : S ∈ symplecticGroup (Fin g) K) (y z : Fin g ⊕ Fin g → A) :
    mu (matrixActOnFamily S y) (matrixActOnFamily S z) = mu y z := by
  have e : ∀ (T : Matrix _ _ K) (z : Fin g ⊕ Fin g → A), mu (matrixActOnFamily T y) z = ∑ k, y k * symplecticContract (T *ᵥ Pi.single k 1) z := fun T z => by
    simp only [← c3_mul]
    simp only [mu, matrixActOnFamily, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]; simp
  rw [e]; conv_rhs => rw [← matrixActOnFamily_one (K := K) y, e]
  simp only [symplecticContract_symplectic_invariant h, one_mulVec]
theorem sum_tv_smul_eq_smul_symplecticContract (v : Fin g ⊕ Fin g → K) (y : Fin g ⊕ Fin g → A) (i) : ∑ k, tv v i k • y k = v i • symplecticContract v y := by
  simp [tv, vecMulVec_apply, symplecticContract, Finset.smul_sum, smul_smul]
theorem iterate_lie_smul (a u : A) (c : K) (N : ℕ) : (fun t => ⁅a, t⁆)^[N] (c • u) = c • (fun t => ⁅a, t⁆)^[N] u := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [Function.iterate_succ_apply', ih]; simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
theorem lie_alternatingAdSum_eq (a u : A) (N : ℕ) (w : A) :
    ⁅a, c3H a u N w⁆ = ⁅(fun t => ⁅a, t⁆)^[N] u, w⁆ - (-1 : ℤ) ^ N • ⁅u, (fun t => ⁅a, t⁆)^[N] w⁆ := by
  induction N generalizing w with
  | zero => simp [c3H]
  | succ N ih =>
    rw [c3H, lie_sub, ih, Function.iterate_succ_apply' _ N u, Function.iterate_succ_apply _ N w, leibniz_lie, pow_succ]
    simp only [mul_neg, mul_one, neg_smul]; abel
theorem map_iterate_lie {F : Type} [FunLike F A B] [RingHomClass F A B] (φ : F) (a u : A) (N : ℕ) :
    φ ((fun t => ⁅a, t⁆)^[N] u) = (fun t => ⁅φ a, t⁆)^[N] (φ u) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [Function.iterate_succ_apply', ← ih]; simp [Ring.lie_def]
theorem map_alternatingAdSum {F : Type} [FunLike F A B] [RingHomClass F A B] (φ : F) (a u : A) (N : ℕ) (w : A) :
    φ (c3H a u N w) = c3H (φ a) (φ u) N (φ w) := by
  induction N generalizing w with
  | zero => simp [c3H]
  | succ N ih => simp only [c3H, map_sub, ih, ← map_iterate_lie]; simp [Ring.lie_def]
theorem c3_H0 (a u : K) (N : ℕ) (w : K) : c3H a u N w = 0 := by
  induction N generalizing w with
  | zero => simp [c3H]
  | succ N ih => rw [c3H, ih, Ring.lie_def, mul_comm]; simp
theorem map_matrixActOnFamily (φ : A →ₐ[K] B) (S : Matrix _ _ K) (y : Fin g ⊕ Fin g → A) (i) : φ (matrixActOnFamily S y i) = matrixActOnFamily S (φ ∘ y) i := by
  simp [matrixActOnFamily]
theorem map_symplecticContract (φ : A →ₐ[K] B) (v : _ → K) (y : Fin g ⊕ Fin g → A) : φ (symplecticContract v y) = symplecticContract v (φ ∘ y) := by
  simp [symplecticContract]
theorem c3_bil {C : Type} [AddCommGroup C] (v : Fin g ⊕ Fin g → K) (f : (Fin g ⊕ Fin g → K) → C) (hf : ∀ x y, f (x + y) = f x + f y)
    (h : ∀ w, (∀ i, v i = 0 → v i.swap = 0 → w i = 0) → mu w v ≠ 0 → f w = 0) : f v = 0 := by
  by_cases hv : v = 0
  · have := hf 0 0
    rw [add_zero] at this
    subst hv; simpa using this
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have h0 : mu v v = 0 := Finset.sum_eq_zero fun i _ => by ring
  have h1 : mu (Pi.single j.swap (1 : K)) v ≠ 0 := by
    rcases j with j | j <;> simpa [mu, Pi.single_apply] using hj
  have h2 : ∀ i, v i = 0 → v i.swap = 0 → (Pi.single j.swap (1 : K) : _ → K) i = 0 := fun i _ hi => by
    rw [Pi.single_apply, if_neg]
    rintro rfl
    exact hj (by simpa using hi)
  have := h (v + Pi.single j.swap 1) (fun i a b => by rw [Pi.add_apply, a, h2 i a b, add_zero]) (by rwa [mu_add_left, h0, zero_add])
  rwa [hf, h _ h2 h1, add_zero] at this
theorem exists_J_mulVec_eq (u : Fin g ⊕ Fin g → K) : ∃ v, J (Fin g) K *ᵥ v = u ∧ ∀ i, u i.swap = 0 → v i = 0 := by
  refine ⟨Sum.elim (fun i => u (.inr i)) fun i => - u (.inl i), ?_, ?_⟩
  · funext i; rcases i with i | i <;> simp [symplecticJ_mulVec_inl, symplecticJ_mulVec_inr]
  · rintro (i | i) <;> simp
theorem c3_key [CharZero K] {S : Matrix _ _ K} (hS : S ∈ symplecticGroup (Fin g) K) (o : Fin g) (v : Fin g ⊕ Fin g → K)
    (hv : v (.inr o) = 0) {N : ℕ} (hN : Even N) (δ y : Fin g ⊕ Fin g → FreeAlgebra K (Fin g ⊕ Fin g)) (hy : y = matrixActOnFamily S (FreeAlgebra.ι K))
    (h1 : ∀ i ≠ .inr o, ∑ k, S i k • δ k = (fun t => ⁅y (.inl o), t⁆)^[N] (∑ k, tv v i k • y k))
    (h2 : mu δ (FreeAlgebra.ι K) + mu (FreeAlgebra.ι K) δ = 0) (h3 : ∀ (φ : FreeAlgebra K (Fin g ⊕ Fin g) →ₐ[K] K) i, φ (δ i) = 0)
    (Y : Fin g ⊕ Fin g → A) (a u : A) (ha : a = matrixActOnFamily S Y (.inl o)) (hu : u = symplecticContract v (matrixActOnFamily S Y)) :
    matrixActOnFamily S (FreeAlgebra.lift K Y ∘ δ) = (fun i => v i • (fun t => ⁅a, t⁆)^[N] u) + Pi.single (.inr o) (-(2⁻¹ : K) • c3H a u N u) := by
  set T := (fun t => ⁅y (.inl o), t⁆)^[N] (symplecticContract v y) with hT
  have e1 : matrixActOnFamily S δ = (fun i => v i • T) + Pi.single (.inr o) (matrixActOnFamily S δ (.inr o)) := by
    funext i
    by_cases hi : i = .inr o
    · subst hi; simp [hv]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, matrixActOnFamily, h1 i hi, sum_tv_smul_eq_smul_symplecticContract, iterate_lie_smul]
  rw [← mu_symplectic_invariant hS δ, ← mu_symplectic_invariant hS _ δ, ← hy, e1, mu_add_left, mu_add_right, c3_mul, mu_smul_eq_neg_symplecticContract_mul, mu_single_inr_left, mu_single_inr_right] at h2
  have e2 := lie_alternatingAdSum_eq (y (.inl o)) (symplecticContract v y) N (symplecticContract v y)
  rw [← hT, hN.neg_one_pow, one_smul] at e2
  set H := c3H (y (.inl o)) (symplecticContract v y) N (symplecticContract v y) with hH
  set D := matrixActOnFamily S δ (.inr o) with hD
  have hi : S⁻¹ * S = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det hS)
  have hi' : S * S⁻¹ = 1 := mul_nonsing_inv _ (SymplecticGroup.symplectic_det hS)
  have lc : ∀ {B : Type} [Ring B] [Algebra K B] (z : Fin g ⊕ Fin g → B), FreeAlgebra.lift K z ∘ FreeAlgebra.ι K = z := fun z => by
    funext i; simp
  let θ := FreeAlgebra.lift K (matrixActOnFamily S⁻¹ (FreeAlgebra.ι K : _ → FreeAlgebra K (Fin g ⊕ Fin g)))
  have t1 : θ (y (.inl o)) = FreeAlgebra.ι K (.inl o) := by rw [hy, map_matrixActOnFamily, lc, matrixActOnFamily_mul, hi', matrixActOnFamily_one]
  have t2 : (FreeAlgebra.lift K y).comp θ = AlgHom.id K _ := by
    ext i
    simp only [θ, Function.comp, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, AlgHom.id_apply]
    rw [map_matrixActOnFamily, lc, hy, matrixActOnFamily_mul, hi, matrixActOnFamily_one]
  have e3 : θ (D + D + H) = 0 := by
    refine eq_zero_of_commute_generator_of_forall_algHom (.inl o) _ ?_ fun φ => ?_
    · rw [← t1, ← map_mul, ← map_mul]
      congr 1
      simp only [Ring.lie_def] at e2
      linear_combination (norm := noncomm_ring) -h2 - h2 - e2
    · have : (φ.comp θ) D = 0 := by simp [hD, matrixActOnFamily, -AlgHom.coe_comp, h3]
      change (φ.comp θ) _ = 0
      rw [map_add, map_add, this, hH, map_alternatingAdSum, c3_H0]; simp
  have e4 : D + D + H = 0 := by simpa [-map_add, e3] using (DFunLike.congr_fun t2 (D + D + H)).symm
  have e5 : D = -(2⁻¹ : K) • H := by
    rw [eq_neg_of_add_eq_zero_right e4, ← two_smul K D, neg_smul_neg, smul_smul]; simp
  have ey : FreeAlgebra.lift K Y ∘ y = matrixActOnFamily S Y := by funext i; rw [hy, Function.comp, map_matrixActOnFamily, lc]
  have ea : FreeAlgebra.lift K Y (y (.inl o)) = a := by rw [ha, ← ey]; rfl
  have eu : FreeAlgebra.lift K Y (symplecticContract v y) = u := by rw [map_symplecticContract, ey, hu]
  funext i
  rw [← map_matrixActOnFamily, e1, e5, Pi.add_apply, Pi.add_apply, map_add, map_smul, hT, map_iterate_lie, ea, eu]
  congr 1
  by_cases hi : i = .inr o
  · subst hi; rw [Pi.single_eq_same, Pi.single_eq_same, map_smul, hH, map_alternatingAdSum, ea, eu]
  · simp [hi]
end
section
variable {C n : Type} [CommRing C] [Fintype n] [DecidableEq n]
def dualNumberMatrixOfPair (A B : Matrix n n C) : Matrix n n (DualNumber C) := .of fun k l => ⟨A k l, B k l⟩
omit [CommRing C] [Fintype n] [DecidableEq n] in
theorem dualNumberMatrixOfPair_fst (A B : Matrix n n C) (k l) : (dualNumberMatrixOfPair A B k l).fst = A k l := rfl
omit [CommRing C] [Fintype n] [DecidableEq n] in
theorem dualNumberMatrixOfPair_snd (A B : Matrix n n C) (k l) : (dualNumberMatrixOfPair A B k l).snd = B k l := rfl
omit [DecidableEq n] in
theorem dualNumberMatrixOfPair_mul (A B A' B' : Matrix n n C) : dualNumberMatrixOfPair A B * dualNumberMatrixOfPair A' B' = dualNumberMatrixOfPair (A * A') (A * B' + B * A') := by
  ext k l <;> simp [dualNumberMatrixOfPair_fst, dualNumberMatrixOfPair_snd, mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]
omit [DecidableEq n] in
theorem dualNumberMatrixOfPair_trace_snd (A B : Matrix n n C) : (dualNumberMatrixOfPair A B).trace.snd = B.trace := by
  simp [dualNumberMatrixOfPair_snd, trace, TrivSqZeroExt.snd_sum]
theorem dualNumberMatrixOfPair_lie (A B A' B' : Matrix n n C) : ⁅dualNumberMatrixOfPair A B, dualNumberMatrixOfPair A' B'⁆ = dualNumberMatrixOfPair ⁅A, A'⁆ (⁅A, B'⁆ + ⁅B, A'⁆) := by
  simp only [Ring.lie_def, dualNumberMatrixOfPair_mul]
  ext k l <;> simp [dualNumberMatrixOfPair_fst, dualNumberMatrixOfPair_snd]
  ring
omit [Fintype n] [DecidableEq n] in
theorem sum_smul_eq_dualNumberMatrixOfPair {K I : Type} [CommRing K] [Algebra K C] [Fintype I] (x : I → K) (Y ξ : I → Matrix n n C) :
    ∑ k, x k • du Y ξ k = dualNumberMatrixOfPair (∑ k, x k • Y k) (∑ k, x k • ξ k) := by
  ext k l <;> simp [dualNumberMatrixOfPair_fst, dualNumberMatrixOfPair_snd, show ∀ k, du Y ξ k = dualNumberMatrixOfPair (Y k) (ξ k) from fun _ => rfl, Matrix.sum_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
theorem trace_lie_mul (a t w : Matrix n n C) : (⁅a, t⁆ * w).trace = -(t * ⁅a, w⁆).trace := by
  simp only [Ring.lie_def, sub_mul, mul_sub, trace_sub, mul_assoc]
  rw [trace_mul_comm a, mul_assoc]; ring
theorem c3_der (a a' u u' : Matrix n n C) (N : ℕ) (w w' : Matrix n n C) :
    ((fun t => ⁅dualNumberMatrixOfPair a a', t⁆)^[N] (dualNumberMatrixOfPair u u') * dualNumberMatrixOfPair w w').trace.snd =
      ((fun t => ⁅a, t⁆)^[N] u * w').trace + (-1) ^ N * ((fun t => ⁅a, t⁆)^[N] w * u').trace + (c3H a u N w * a').trace := by
  induction N generalizing w w' with
  | zero => simp [dualNumberMatrixOfPair_mul, dualNumberMatrixOfPair_trace_snd, c3H, trace_mul_comm u']
  | succ N ih =>
    rw [Function.iterate_succ_apply', trace_lie_mul, dualNumberMatrixOfPair_lie, TrivSqZeroExt.snd_neg, ih, Function.iterate_succ_apply' _ N u,
      Function.iterate_succ_apply _ N w, trace_lie_mul, c3H, sub_mul, trace_sub, mul_add, trace_add, ← lie_skew ((fun t => ⁅a, t⁆)^[N] u) w, neg_mul, trace_neg, trace_lie_mul,
      ← lie_skew a' w, mul_neg, trace_neg]
    ring
theorem fq_add_of_lie_eq_zero (N : ℕ) (hN : N ≠ 0) (a u a' : Matrix n n C) (h : ⁅a, a'⁆ = 0) : fq N a (u + a') = fq N a u := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [fq, fq, Function.iterate_succ_apply, lie_add, h, add_zero, ← Function.iterate_succ_apply (fun t => ⁅a, t⁆), mul_add, trace_add,
    Function.iterate_succ_apply', trace_lie_mul _ _ a', h]
  simp
theorem c3_snd {σ : Type} (Q : MvPolynomial σ (DualNumber C)) :
    ∃ P : MvPolynomial σ C, ∀ x : σ → C, P.eval x = (Q.eval (algebraMap C _ ∘ x)).snd := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨.C c.snd, by simp⟩
  | add p q hp hq => obtain ⟨P, hP⟩ := hp; obtain ⟨Q, hQ⟩ := hq; exact ⟨P + Q, by simp [hP, hQ]⟩
  | mul_X p i hp => obtain ⟨P, hP⟩ := hp; exact ⟨P * .X i, by simp [hP, TrivSqZeroExt.algebraMap_eq_inl, mul_comm]⟩
theorem c3_pol {I : Type} [Fintype I] (N : ℕ) (Y : I → Matrix n n (DualNumber C)) :
    ∃ P : MvPolynomial (I ⊕ I) C, ∀ x u : I → C, P.eval (Sum.elim x u) = (fq N (∑ k, x k • Y k) (∑ k, u k • Y k)).snd := by
  obtain ⟨P, hP⟩ := c3_snd (σ := I ⊕ I) (C := C) (fq N (∑ k, (MvPolynomial.X (.inl k) : MvPolynomial (I ⊕ I) (DualNumber C)) • (Y k).map MvPolynomial.C)
    (∑ k, (MvPolynomial.X (.inr k) : MvPolynomial (I ⊕ I) (DualNumber C)) • (Y k).map MvPolynomial.C))
  refine ⟨P, fun x u => ?_⟩
  rw [hP, fq, fq, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_mul, map_iterate_lie]
  have e : ∀ j : I → I ⊕ I, (MvPolynomial.eval (algebraMap C (DualNumber C) ∘ Sum.elim x u)).mapMatrix
      (∑ k, (MvPolynomial.X (j k) : MvPolynomial (I ⊕ I) (DualNumber C)) • (Y k).map MvPolynomial.C) = ∑ k, Sum.elim x u (j k) • Y k := fun j => by
    ext1 k l
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sum_apply, Matrix.smul_apply]
    simp [Algebra.smul_def]
  rw [e, e]; rfl
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
