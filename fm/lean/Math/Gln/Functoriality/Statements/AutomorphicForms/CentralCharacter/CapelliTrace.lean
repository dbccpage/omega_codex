import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
open Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Cen
section alg
variable {M : Type} [AddCommGroup M] [Module ℂ M]
theorem coef_mem (N : Submodule ℂ M) (k : ℕ) (m : ℕ → M) (h : ∀ u : ℂ, ∑ i ∈ Finset.range k, u ^ i • m i ∈ N)
    {i : ℕ} (hi : i < k) : m i ∈ N := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  let F : M →ₗ[ℂ] ℂ := f.comp N.mkQ
  have : (∑ i ∈ Finset.range k, monomial i (F (m i)) : ℂ[X]) = 0 := Polynomial.funext fun u => by
    have e : F (∑ i ∈ Finset.range k, u ^ i • m i) = 0 := by
      simp only [F, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 (h u), map_zero]
    rw [map_sum] at e
    rw [eval_finsetSum, eval_zero, ← e]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_monomial, map_smul, smul_eq_mul, mul_comm]
  have e := congrArg (fun p => coeff p i) this
  simp only [finsetSum_coeff, coeff_monomial, coeff_zero, Finset.sum_ite_eq', Finset.mem_range, hi, if_true] at e
  exact e
theorem eig_fin (T : M →ₗ[ℂ] M) (N : Submodule ℂ M) [FiniteDimensional ℂ N] (h0 : N ≠ ⊥) (h : ∀ x ∈ N, T x ∈ N) :
    ∃ x ∈ N, x ≠ 0 ∧ ∃ c : ℂ, T x = c • x := by
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict h)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  exact ⟨x.1, x.2, fun e => hx.2 (Subtype.ext e), c, congrArg Subtype.val hx.apply_eq_smul⟩
theorem eig_pow (T : Module.End ℂ M) (V : Submodule ℂ M) (h : ∀ x ∈ V, T x ∈ V) {x : M} (hx : x ∈ V) (h0 : x ≠ 0)
    {m : ℕ} (hm : m ≠ 0) {c : ℂ} (e : (T ^ m) x = c • x) : ∃ y ∈ V, y ≠ 0 ∧ ∃ c : ℂ, T y = c • y := by
  let N := Submodule.span ℂ (Set.range fun i : Fin m => (T ^ i.val) x)
  have : FiniteDimensional ℂ N := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have x0 : x ∈ N := Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hm⟩, rfl⟩
  have p : ∀ i, (T ^ i) x ∈ V := fun i => by
    induction i with
    | zero => exact hx
    | succ i ih => rw [pow_succ']; exact h _ ih
  have le : N ≤ V := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact p _)
  have st : N ≤ N.comap T := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    show T ((T ^ i.val) x) ∈ N
    rw [← Module.End.mul_apply, ← pow_succ']
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with l | l
    · exact Submodule.subset_span ⟨⟨_, l⟩, rfl⟩
    · rw [show i.val + 1 = m from l, e]; exact N.smul_mem _ x0)
  obtain ⟨y, a, b⟩ := eig_fin T N (fun e => h0 (by rwa [e] at x0)) st
  exact ⟨y, le a, b⟩
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
def fac (E : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) (b : Fin n) : A[X] :=
  C (E (σ b) b) + if σ b = b then X + C (algebraMap ℂ A (((n : ℂ) - 1) / 2 - b.val)) else 0
def capelliPolynomial (E : Fin n → Fin n → A) : A[X] :=
  ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map (fac E σ)).prod
theorem cdet_eq_eval_cpol (E : Fin n → Fin n → A) (u : ℂ) : RamanujanSelberg.capelliColumnDet E u = eval₂ (RingHom.id A) (algebraMap ℂ A u) (capelliPolynomial E) := by
  let F : A[X] →+* A := eval₂RingHom' (RingHom.id A) (algebraMap ℂ A u) fun a => (Algebra.commutes u a).symm
  have hF : ∀ p, F p = eval₂ (RingHom.id A) (algebraMap ℂ A u) p := fun _ => rfl
  rw [← hF, capelliPolynomial, map_sum, RamanujanSelberg.capelliColumnDet]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp, fac, map_add]
  split_ifs
  · simp only [map_add, hF, eval₂_add, eval₂_C, eval₂_X, RingHom.id_apply, add_sub_assoc]
  · simp only [hF, eval₂_C, eval₂_zero, RingHom.id_apply]
theorem lin_prod [Nontrivial A] (d : Fin n → A) (l : List (Fin n)) : ((l.map fun b => X + C (d b)).prod).Monic ∧
    ((l.map fun b => X + C (d b)).prod).natDegree = l.length ∧
    ((l.map fun b => X + C (d b)).prod).nextCoeff = (l.map d).sum := by
  induction l with
  | nil => exact ⟨monic_one, natDegree_one, nextCoeff_C_eq_zero (1 : A)⟩
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    exact ⟨(monic_X_add_C _).mul ih.1, by rw [(monic_X_add_C _).natDegree_mul ih.1, natDegree_X_add_C, ih.2.1, add_comm],
      by rw [(monic_X_add_C _).nextCoeff_mul ih.1, nextCoeff_X_add_C, ih.2.2]⟩
theorem fac_deg (E : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    (fac E σ b).natDegree ≤ if σ b = b then 1 else 0 := by
  unfold fac
  split_ifs
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_add_le _ _).trans (max_le natDegree_X_le (by rw [natDegree_C]; omega))))
  · simp
theorem low_deg (E : Fin n → Fin n → A) {σ : Equiv.Perm (Fin n)} (h : σ ≠ 1) :
    ((List.finRange n).map (fac E σ)).prod.natDegree + 2 ≤ n := by
  have a := natDegree_list_prod_le ((List.finRange n).map (fac E σ))
  rw [List.map_map, ← Fin.sum_univ_def] at a
  have b : ∑ i, (natDegree ∘ fac E σ) i ≤ ∑ i, if σ i = i then 1 else 0 := Finset.sum_le_sum fun i _ => fac_deg E σ i
  rw [← Finset.card_filter] at b
  have c := Equiv.Perm.two_le_card_support_of_ne_one h
  have d := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun i => σ i = i
  rw [Finset.card_univ, Fintype.card_fin] at d
  have e : σ.support = Finset.univ.filter fun i => ¬σ i = i := rfl
  rw [e] at c
  omega
theorem exists_cpol_coeff_pred_eq_trace_add (hn : 0 < n) (E : Fin n → Fin n → A) :
    ∃ c : ℂ, (capelliPolynomial E).coeff (n - 1) = ∑ a, E a a + c • (1 : A) := by
  nontriviality A
  refine ⟨∑ b : Fin n, (((n : ℂ) - 1) / 2 - b.val), ?_⟩
  rw [capelliPolynomial, finsetSum_coeff, Finset.sum_eq_single 1]
  · have e : fac E 1 = fun b => X + C (E b b + algebraMap ℂ A (((n : ℂ) - 1) / 2 - b.val)) := funext fun b => by
      simp only [fac, Equiv.Perm.one_apply, if_true, map_add]; abel
    obtain ⟨-, a, b⟩ := lin_prod (fun b => E b b + algebraMap ℂ A (((n : ℂ) - 1) / 2 - b.val)) (List.finRange n)
    rw [List.length_finRange] at a
    rw [nextCoeff_of_natDegree_pos (by omega), a, ← Fin.sum_univ_def] at b
    rw [e, Equiv.Perm.sign_one, Units.val_one, one_smul, b, Finset.sum_add_distrib, ← map_sum, Algebra.algebraMap_eq_smul_one]
  · intro σ _ h
    have := low_deg E h
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
  · simp
theorem trace_mem (hn : 0 < n) (E : Fin n → Fin n → A) (L : A →ₗ[ℂ] M) (N : Submodule ℂ M)
    (h : ∀ u, L (RamanujanSelberg.capelliColumnDet E u) ∈ N) (h1 : L 1 ∈ N) : L (∑ a, E a a) ∈ N := by
  obtain ⟨c, e⟩ := exists_cpol_coeff_pred_eq_trace_add hn E
  have : L ((capelliPolynomial E).coeff (n - 1)) ∈ N := by
    refine coef_mem N ((capelliPolynomial E).natDegree + n) (fun i => L ((capelliPolynomial E).coeff i)) (fun u => ?_) (by omega)
    have := h u
    rw [cdet_eq_eval_cpol, eval₂_eq_sum_range' _ (n := (capelliPolynomial E).natDegree + n) (by omega), map_sum] at this
    convert this using 2 with i
    rw [← map_smul, ← map_pow, RingHom.id_apply, ← Algebra.commutes, ← Algebra.smul_def]
  rw [e, map_add, map_smul] at this
  simpa using N.sub_mem this (N.smul_mem c h1)
end alg
end AutomorphicRepComparison.Cen
