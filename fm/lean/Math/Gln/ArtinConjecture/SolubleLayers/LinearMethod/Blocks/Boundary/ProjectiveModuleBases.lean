import Mathlib
open Module Submodule
open scoped Matrix
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {R S M N ι : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Fintype ι] [DecidableEq ι]
  {j k : R} {x y : ι → M} {f : R →+* S}

def IsChart (j : R) (x : ι → M) : Prop :=
  ∃ φ : ι → M →ₗ[R] R, (∀ m, ∑ i, φ i m • x i = j • m) ∧ ∀ i l, φ i (x l) = if i = l then j else 0

theorem isChart_zero : IsChart (0 : R) x := ⟨0, by simp⟩

theorem IsChart.mul (h : IsChart j x) (a : R) : IsChart (a * j) x :=
  let ⟨φ, s, d⟩ := h; ⟨a • φ, by simp [mul_smul, ← Finset.smul_sum, s, d]⟩

theorem IsChart.equiv (h : IsChart j x) {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) : IsChart j (x ∘ e) :=
  let ⟨φ, s, d⟩ := h; ⟨φ ∘ e, fun m => (e.sum_comp _).trans (s m), by simp [d]⟩

theorem exists_chart (P : Ideal R) [hP : P.IsPrime] {n : ℕ} {x : Fin n → M} {φ : Fin n → M →ₗ[R] R} (hj : j ∉ P)
    (s : ∀ m, ∑ i, φ i m • x i = j • m) : ∃ j ∉ P, ∃ (r : ℕ) (x : Fin r → M), IsChart j x := by
  induction n generalizing j with
  | zero => exact ⟨j, hj, 0, x, φ, s, finZeroElim⟩
  | succ n ih =>
    let A : Matrix _ _ R := .of fun i l => φ i (x l)
    have rel : ∀ l, ∑ i, (A - Matrix.diagonal fun _ => j : Matrix _ _ R) i l • x i = 0 := by simp [A, sub_smul, s, Matrix.diagonal_apply]
    generalize hB : A - Matrix.diagonal (fun _ => j) = B at rel
    by_cases! h : ∃ i l, B i l ∉ P
    · obtain ⟨i, l, h⟩ := h
      let ψ k := B i l • φ k - B k l • φ i
      refine ih (x := x ∘ i.succAbove) (φ := ψ ∘ i.succAbove) (hP.mul_notMem h hj) fun m => ?_
      have := Fin.sum_univ_succAbove (fun k => ψ k m • x k) i
      rw [show ψ i = 0 from sub_self _, LinearMap.zero_apply, zero_smul, zero_add] at this
      exact this.symm.trans (by simp [ψ, sub_smul, mul_smul, smul_comm (B _ l) (φ i m), ← Finset.smul_sum, s, rel])
    have z : A * B = 0 := by ext i l; simpa [Matrix.mul_apply, A, mul_comm] using congrArg (φ i) (rel l)
    have z := congrArg (A.adjugate * ·) z
    rw [← mul_assoc, Matrix.adjugate_mul, smul_one_mul, mul_zero, ← hB, smul_sub, sub_eq_zero] at z
    refine ⟨A.det * j, hP.mul_notMem (fun d => hj ?_) hj, _, x, A.det • φ, by simp [mul_smul, ← Finset.smul_sum, s],
      fun i l => (congrFun₂ z i l).trans (by simp [Matrix.diagonal_apply])⟩
    subst hB
    rw [← Ideal.Quotient.eq_zero_iff_mem] at d ⊢
    rw [RingHom.map_det, show (Ideal.Quotient.mk P).mapMatrix A = (Ideal.Quotient.mk P).mapMatrix (.diagonal fun _ => j) from
      Matrix.ext fun i l => Ideal.Quotient.eq.2 (h i l)] at d
    simpa using d

open Polynomial in
theorem exists_glue {I : Ideal R} {t : R} {z : ℕ → R} {s : Finset ℕ} {F : R[X]} (hF : F = ∏ k ∈ s, (X - .C (z k))) (root : F.eval t = 0)
    (sep : IsUnit (F.derivative.eval t)) (h : ∀ k, ∃ (j : R) (x : ι → M), IsChart j x ∧ 1 - j ∈ Ideal.span {t - z k} ⊔ I) :
    ∃ (j : R) (x : ι → M), IsChart j x ∧ 1 - j ∈ I := by
  choose j x ch m using h
  choose φ sum dual using ch
  obtain ⟨u, hu⟩ := sep.exists_right_inv
  obtain ⟨e, one, kill, dvd⟩ : ∃ e : ℕ → R, ∑ k ∈ s, e k = 1 ∧ (∀ k ∈ s, e k * (t - z k) = 0) ∧ ∀ k ∈ s, ∀ l ≠ k, t - z k ∣ e l :=
    ⟨fun k => (∏ l ∈ s.erase k, (t - z l)) * u, by simpa [hF, derivative_prod_finset, eval_finsetSum, eval_prod, Finset.sum_mul] using hu,
      fun k hk => by rw [mul_right_comm, Finset.prod_erase_mul _ _ hk]; exact mul_eq_zero_of_left (by simpa [hF, eval_prod] using root) _,
      fun k hk l ne => (Finset.dvd_prod_of_mem (t - z ·) (Finset.mem_erase.2 ⟨ne.symm, hk⟩)).mul_right _⟩
  have orth : ∀ {V : Type} [AddCommGroup V] [Module R V] (v : ℕ → ℕ → V), ∑ k ∈ s, ∑ l ∈ s, (e k * e l) • v k l = ∑ k ∈ s, e k • v k k :=
    fun v => Finset.sum_congr rfl fun k hk => (Finset.sum_congr (g := fun l => (e k * e l) • v k k) rfl fun l _ => by
      obtain rfl | ne := eq_or_ne l k; · rfl
      obtain ⟨a, h⟩ := dvd k hk l ne; simp [h, ← mul_assoc, kill k hk]).trans (by rw [← Finset.sum_smul, ← Finset.mul_sum, one, mul_one])
  refine ⟨∑ k ∈ s, e k * j k, fun i => ∑ k ∈ s, e k • x k i, ⟨fun i => ∑ k ∈ s, e k • φ k i, fun m => ?_, fun i i' => ?_⟩, ?_⟩
  · refine (Finset.sum_congr rfl fun i _ => .trans ?_ (orth fun k l => φ k i m • x l i)).trans ?_
    · rw [LinearMap.sum_apply, Finset.sum_smul]; simp [Finset.smul_sum, smul_smul, mul_right_comm]
    · rw [Finset.sum_comm]; simp only [← Finset.smul_sum, sum, Finset.sum_smul, mul_smul]
  · simpa [dual, Finset.mul_sum, mul_assoc] using orth fun k l => φ l i (x k i')
  rw [← one, ← Finset.sum_sub_distrib]
  refine I.sum_mem fun k hk => ?_
  obtain ⟨a, b, hb, eq⟩ := Ideal.mem_span_singleton_sup.1 (m k)
  exact I.mem_of_dvd ⟨e k, by linear_combination a * kill k hk - e k * eq⟩ hb

structure IsBC (F : M →ₛₗ[f] N) : Prop where
  span : span S (.range F) = ⊤
  dual : ∀ φ : M →ₗ[R] R, ∃ ψ : N →ₗ[S] S, ∀ m, ψ (F m) = f (φ m)

theorem exists_dual {e : Matrix ι ι R} (h : span R (.range x) = ⊤ ∧ ∀ a : ι → R, ∑ i, a i • x i = 0 ↔ e *ᵥ a = 0) :
    ∃ φ : ι → M →ₗ[R] R, (∀ i l, φ i (x l) = e i l) ∧ (e * e = e → ∀ m, ∑ i, φ i m • x i = m) := by
  choose a ha using fun m => (mem_span_range_iff_exists_fun R).1 (eq_top_iff'.1 h.1 m)
  have k : ∀ a b : ι → R, ∑ i, a i • x i = ∑ i, b i • x i ↔ e *ᵥ a = e *ᵥ b := fun a b => by
    simpa [sub_smul, Matrix.mulVec_sub, sub_eq_zero] using h.2 (a - b)
  let ψ : M →ₗ[R] ι → R := ⟨⟨fun m => e *ᵥ a m, fun _ _ => by rw [← Matrix.mulVec_add, ← k]; simp [add_smul, Finset.sum_add_distrib, ha]⟩,
    fun _ _ => by dsimp; rw [← Matrix.mulVec_smul, ← k]; simp [mul_smul, ← Finset.smul_sum, ha]⟩
  exact ⟨fun i => .proj i ∘ₗ ψ, fun i l => (congrFun ((k (a (x l)) (Pi.single l 1)).1 (by simp [ha])) i).trans (by simp),
    fun ee m => ((k (e *ᵥ a m) (a m)).2 (by rw [Matrix.mulVec_mulVec, ee])).trans (ha m)⟩

theorem isBaseChange_of_presentation {e : Matrix ι ι R} (ee : e * e = e) {F : M →ₛₗ[f] N} (h : span R (.range x) = ⊤ ∧ ∀ a : ι → R, ∑ i, a i • x i = 0 ↔ e *ᵥ a = 0)
    (k : span S (.range (F ∘ x)) = ⊤ ∧ ∀ a : ι → S, ∑ i, a i • F (x i) = 0 ↔ e.map f *ᵥ a = 0) : IsBC F := by
  refine ⟨top_unique (k.1.ge.trans (span_mono (Set.range_comp_subset_range ..))), fun θ => ?_⟩
  obtain ⟨φ, a, s⟩ := exists_dual h; obtain ⟨ψ, b, -⟩ := exists_dual k
  refine ⟨_, LinearMap.congr_fun (LinearMap.ext_on_range (f := (∑ i, f (θ (x i)) • ψ i).comp F) (g := f.toSemilinearMap.comp θ) h.1 fun l => ?_)⟩
  dsimp at b
  simpa [a, b, mul_comm] using congrArg (f <| θ ·) (s ee (x l))

theorem eq_of_compl {X Q Q' : Submodule S N} (c : IsCompl Q Q') (le : X ≤ Q) (top : ⊤ ≤ X ⊔ Q') : X = Q :=
  eq_of_le_of_inf_le_of_sup_le le (c.disjoint.le_bot.trans bot_le) (le_top.trans top)

theorem IsChart.basis {F : M →ₛₗ[f] N} {P P' : Submodule R M} {Q Q' : Submodule S N} {x : ι → P} (h : IsChart j x) (bc : IsBC F) (u : IsUnit (f j))
    (c : IsCompl P P') (c' : IsCompl Q Q') (a : ∀ m ∈ P, F m ∈ Q) (b : ∀ m ∈ P', F m ∈ Q') :
    LinearIndependent S (fun i => F (x i)) ∧ span S (.range fun i => F (x i)) = Q := by
  obtain ⟨φ, s, d⟩ := h
  refine ⟨Fintype.linearIndependent_iff.2 fun v z i => ?_, eq_of_compl c' (span_le.2 (Set.range_subset_iff.2 fun i => a _ (x i).2))
    (bc.span.ge.trans (span_le.2 (Set.range_subset_iff.2 fun m => ?_)))⟩
  · obtain ⟨ψ, e⟩ := bc.dual (φ i ∘ₗ P.projectionOnto P' c)
    simpa [e, d, apply_ite f, u.mul_left_eq_zero] using congrArg ψ z
  obtain ⟨m, m', rfl, -⟩ := existsUnique_add_of_isCompl c m
  rw [map_add]
  refine add_mem_sup ((smul_mem_iff_of_isUnit _ u).1 ((mem_span_range_iff_exists_fun S).2 ⟨fun i => f (φ i m), ?_⟩)) (b _ m'.2)
  simpa using congrArg (F ·.1) (s m)

end ArtinSoluble.L.Blk.BlockBoundary
