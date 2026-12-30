import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.CapelliTrace
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Schur
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwist
section
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.CapelliCasimir₂
open AutomorphicRepComparison.Cen (fac capelliPolynomial cdet_eq_eval_cpol coef_mem fac_deg lin_prod)
section sums
variable {n : ℕ}
def rh (n : ℕ) (b : Fin n) : ℂ := ((n : ℂ) - 1) / 2 - b.val
theorem gauss (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℂ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
theorem sum_rh_eq_zero : ∑ b, rh n b = 0 := by
  simp only [rh, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ)) n, gauss]; ring
theorem sum_split {B : Type} [AddCommMonoid B] (F : Fin n → Fin n → B) :
    ∑ a, ∑ b, F a b = ∑ a, F a a + ∑ a, ∑ b, if a < b then F a b + F b a else 0 := by
  calc ∑ a, ∑ b, F a b = ∑ a, ∑ b, ((if a = b then F a b else 0) +
          ((if a < b then F a b else 0) + (if b < a then F a b else 0))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rcases lt_trichotomy a b with h | h | h
        · simp [h, h.ne, h.not_gt]
        · simp [h]
        · simp [h, h.ne', h.not_gt]
    _ = ∑ a, F a a + (∑ a, ∑ b, (if a < b then F a b else 0) + ∑ a, ∑ b, (if b < a then F a b else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = _ := by
        rw [Finset.sum_comm (f := fun a b => if b < a then F a b else 0)]
        congr 1
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
theorem f_zero (c : Fin n) : (∑ b, if c < b then 1 + 2 * rh n b else 0) + (∑ a, if a < c then -1 + 2 * rh n a else 0) = 0 := by
  have e : ∀ b : Fin n, (if c < b then 1 + 2 * rh n b else 0) + (if b < c then -1 + 2 * rh n b else 0) =
      (if c < b then (1 : ℂ) else 0) - (if b < c then (1 : ℂ) else 0) + 2 * rh n b - (if b = c then 2 * rh n c else 0) := fun b => by
    rcases lt_trichotomy b c with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [← Finset.sum_add_distrib]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, sum_rh_eq_zero,
    Finset.sum_boole]
  rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
  have : ((n - 1 - c.val : ℕ) : ℂ) + c.val + 1 = n := by
    have := c.2
    exact_mod_cast (by omega : n - 1 - c.val + c.val + 1 = n)
  simp only [rh]
  linear_combination this
end sums
section alg
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
theorem coeff_in (E : Fin n → Fin n → A) (L : A →ₗ[ℂ] M) (N : Submodule ℂ M) (h : ∀ u, L (RamanujanSelberg.capelliColumnDet E u) ∈ N) (i : ℕ) :
    L ((capelliPolynomial E).coeff i) ∈ N := by
  refine coef_mem N ((capelliPolynomial E).natDegree + i + 1) (fun i => L ((capelliPolynomial E).coeff i)) (fun u => ?_) (by omega)
  have := h u
  rw [cdet_eq_eval_cpol, eval₂_eq_sum_range' _ (n := (capelliPolynomial E).natDegree + i + 1) (by omega), map_sum] at this
  convert this using 2 with i
  rw [← map_smul, ← map_pow, RingHom.id_apply, ← Algebra.commutes, ← Algebra.smul_def]
def dg (E : Fin n → Fin n → A) (b : Fin n) : A := E b b + algebraMap ℂ A (rh n b)
def e2 (d : Fin n → A) : List (Fin n) → A
  | [] => 0
  | b :: l => d b * (l.map d).sum + e2 d l
theorem lin_e2 [Nontrivial A] (d : Fin n → A) (l : List (Fin n)) : ∀ k, l.length = k + 2 →
    ((l.map fun b => X + C (d b)).prod).coeff k = e2 d l := by
  induction l with
  | nil => intro k h; simp at h
  | cons b l ih =>
    intro k hk
    rw [List.map_cons, List.prod_cons, add_mul, coeff_add, coeff_C_mul]
    cases k with
    | zero =>
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hk : l.length = 1)
      simp [e2]
    | succ k =>
      obtain ⟨-, a, b'⟩ := lin_prod d l
      have hl : l.length = k + 2 := by simpa using hk
      rw [nextCoeff_of_natDegree_pos (by omega), a, hl] at b'
      rw [show k + 2 - 1 = k + 1 from rfl] at b'
      rw [coeff_X_mul, ih k hl, b', e2, add_comm]
theorem e2_eq (d : Fin n → A) (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    e2 d l = (l.map fun a => (l.map fun b => if a < b then d a * d b else 0).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hp := List.pairwise_cons.1 hl
    have h1 : (l.map fun b => if x < b then d x * d b else 0).sum = d x * (l.map d).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun b hb => if_pos (hp.1 b hb)
    have h2 : (l.map fun a => ((x :: l).map fun b => if a < b then d a * d b else 0).sum).sum =
        (l.map fun a => (l.map fun b => if a < b then d a * d b else 0).sum).sum := by
      congr 1
      refine List.map_congr_left fun a ha => ?_
      simp [(hp.1 a ha).not_gt]
    rw [e2, ih hp.2, List.map_cons, List.sum_cons, h2, List.map_cons, List.sum_cons, h1]
    simp
theorem lead {ι : Type} (f : ι → A[X]) (d : ι → ℕ) (h : ∀ i, (f i).natDegree ≤ d i) (l : List ι) :
    ((l.map f).prod).natDegree ≤ (l.map d).sum ∧ ((l.map f).prod).coeff (l.map d).sum = (l.map fun i => (f i).coeff (d i)).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add (h b) ih.1), by rw [coeff_mul_add_eq_of_natDegree_le (h b) ih.1, ih.2]⟩
theorem two_prod {a b : Fin n} (hab : a < b) (x y : A) (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    (l.map fun c => if c = a then x else if c = b then y else 1).prod = (if a ∈ l then x else 1) * (if b ∈ l then y else 1) := by
  induction l with
  | nil => simp
  | cons h l ih =>
    have hp := List.pairwise_cons.1 hl
    rw [List.map_cons, List.prod_cons, ih hp.2]
    by_cases e : h = a
    · subst e
      have : h ∉ l := fun m => lt_irrefl _ (hp.1 h m)
      simp [this, hab.ne']
    · by_cases e' : h = b
      · subst e'
        have : a ∉ l := fun m => lt_asymm hab (hp.1 a m)
        have t : h ∉ l := fun m => lt_irrefl _ (hp.1 h m)
        simp [this, t, hab.ne, e]
      · simp [e, e', List.mem_cons, Ne.symm e, Ne.symm e']
end alg
end AutomorphicRepComparison.CapelliCasimir₂
end
end
section
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.CapelliCasimir₂
open AutomorphicRepComparison.Cen (fac capelliPolynomial fac_deg)
section alg
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {E : Fin n → Fin n → A}
def PP (E : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) : A[X] := ((List.finRange n).map (fac E σ)).prod
theorem fix_card (σ : Equiv.Perm (Fin n)) : (∑ i : Fin n, if σ i = i then 1 else 0) + σ.support.card = n := by
  have d := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun i => σ i = i
  rw [Finset.card_univ, Fintype.card_fin] at d
  have e : σ.support = Finset.univ.filter fun i => ¬σ i = i := rfl
  rw [e, ← Finset.card_filter]
  exact d
theorem natDegree_permTerm_add_card_support_le (E : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) :
    (PP E σ).natDegree + σ.support.card ≤ n := by
  have a := (lead (fac E σ) (fun b => if σ b = b then 1 else 0) (fac_deg E σ) (List.finRange n)).1
  rw [← Fin.sum_univ_def] at a
  have := fix_card σ
  unfold PP
  omega
theorem lead_val (E : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) (c : Fin n) :
    (fac E σ c).coeff (if σ c = c then 1 else 0) = if σ c = c then 1 else E (σ c) c := by
  unfold fac
  split_ifs <;> simp [coeff_X, coeff_C]
theorem coeff_permTerm_swap (h2 : 2 ≤ n) (E : Fin n → Fin n → A) {a b : Fin n} (hab : a < b) :
    (PP E (Equiv.swap a b)).coeff (n - 2) = E b a * E a b := by
  have s := (lead (fac E (Equiv.swap a b)) (fun c => if Equiv.swap a b c = c then 1 else 0) (fac_deg E _) (List.finRange n)).2
  have f := fix_card (Equiv.swap a b)
  rw [Equiv.Perm.support_swap hab.ne, Finset.card_pair hab.ne] at f
  rw [← Fin.sum_univ_def, show (∑ i : Fin n, if Equiv.swap a b i = i then 1 else 0) = n - 2 by omega] at s
  simp only [lead_val] at s
  have e : (fun c => if Equiv.swap a b c = c then (1 : A) else E (Equiv.swap a b c) c) =
      fun c => if c = a then E b a else if c = b then E a b else 1 := funext fun c => by
    by_cases h : c = a
    · subst h; simp [hab.ne']
    · by_cases h' : c = b
      · subst h'; simp [hab.ne, h]
      · simp [h, h', Equiv.swap_apply_of_ne_of_ne h h']
  rw [e, two_prod hab _ _ _ (List.pairwise_lt_finRange n)] at s
  simpa [PP, List.mem_finRange] using s
theorem coeff_permTerm_one (h2 : 2 ≤ n) [Nontrivial A] (E : Fin n → Fin n → A) :
    (PP E 1).coeff (n - 2) = ∑ a, ∑ b, if a < b then dg E a * dg E b else 0 := by
  have e : fac E 1 = fun b => X + C (dg E b) := funext fun b => by
    simp only [fac, Equiv.Perm.one_apply, if_true, map_add, dg, rh]; abel
  simp only [Fin.sum_univ_def]
  rw [PP, e, lin_e2 _ _ _ (by rw [List.length_finRange]; omega), e2_eq _ _ (List.pairwise_lt_finRange n)]
theorem coeff2 (h2 : 2 ≤ n) (E : Fin n → Fin n → A) :
    (capelliPolynomial E).coeff (n - 2) = ∑ a, ∑ b, if a < b then dg E a * dg E b - E b a * E a b else 0 := by
  nontriviality A
  let f : Equiv.Perm (Fin n) → A := fun σ => (σ.sign : ℤ) • (PP E σ).coeff (n - 2)
  have e : (capelliPolynomial E).coeff (n - 2) = ∑ σ, f σ := by
    rw [capelliPolynomial, finsetSum_coeff]
    exact Finset.sum_congr rfl fun σ _ => by rw [coeff_smul]; rfl
  let pr : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let sw : Fin n × Fin n → Equiv.Perm (Fin n) := fun p => Equiv.swap p.1 p.2
  have inj : Set.InjOn sw pr := by
    rintro ⟨a, b⟩ h ⟨c, d⟩ h' q
    have h1 : a < b := (Finset.mem_filter.1 h).2
    have h2 : c < d := (Finset.mem_filter.1 h').2
    have q' : Equiv.swap c d a = b := by
      have := congrArg (fun s : Equiv.Perm (Fin n) => s a) q
      simpa [sw] using this.symm
    by_cases x : a = c
    · subst x
      rw [Equiv.swap_apply_left] at q'
      rw [q']
    · by_cases y : a = d
      · subst y
        rw [Equiv.swap_apply_right] at q'
        subst q'
        exact absurd h1 h2.not_gt
      · rw [Equiv.swap_apply_of_ne_of_ne x y] at q'
        exact absurd q' h1.ne
  have n1 : (1 : Equiv.Perm (Fin n)) ∉ pr.image sw := fun m => by
    obtain ⟨⟨a, b⟩, h, q⟩ := Finset.mem_image.1 m
    have h1 : a < b := (Finset.mem_filter.1 h).2
    have t : Equiv.swap a b a = a := by
      rw [show Equiv.swap a b = 1 from q]; rfl
    rw [Equiv.swap_apply_left] at t
    exact h1.ne t.symm
  have s : ∑ σ ∈ insert 1 (pr.image sw), f σ = ∑ σ, f σ := by
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ h => ?_
    have h1 : σ ≠ 1 := fun q => h (q ▸ Finset.mem_insert_self _ _)
    have c2 : σ.support.card ≠ 2 := fun q => by
      obtain ⟨x, y, ne, rfl⟩ := Equiv.Perm.card_support_eq_two.1 q
      refine h (Finset.mem_insert_of_mem (Finset.mem_image.2 ?_))
      rcases lt_or_gt_of_ne ne with l | l
      · exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, l⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, l⟩, Equiv.swap_comm _ _⟩
    have c3 := Equiv.Perm.two_le_card_support_of_ne_one h1
    have d := natDegree_permTerm_add_card_support_le E σ
    simp only [f]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
  rw [e, ← s, Finset.sum_insert n1, Finset.sum_image inj]
  have a1 : f 1 = ∑ a, ∑ b, if a < b then dg E a * dg E b else 0 := by
    simp only [f, Equiv.Perm.sign_one, Units.val_one, one_smul]
    exact coeff_permTerm_one h2 E
  have a2 : ∑ p ∈ pr, f (sw p) = ∑ a, ∑ b, if a < b then -(E b a * E a b) else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    show (if a < b then f (Equiv.swap a b) else 0) = _
    split_ifs with l
    · simp only [f]
      rw [Equiv.Perm.sign_swap l.ne, coeff_permTerm_swap h2 E l]
      simp
    · rfl
  rw [a1, a2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [sub_eq_add_neg]
  · simp
theorem pair_zero (e : Fin n → A) : ∑ a, ∑ b, (if a < b then (1 + 2 * rh n b) • e a + (-1 + 2 * rh n a) • e b else 0) = 0 := by
  have s1 : ∑ a, ∑ b, (if a < b then (1 + 2 * rh n b) • e a else 0) = ∑ c, (∑ b, if c < b then 1 + 2 * rh n b else 0) • e c := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have s2 : ∑ a, ∑ b, (if a < b then (-1 + 2 * rh n a) • e b else 0) = ∑ c, (∑ a, if a < c then -1 + 2 * rh n a else 0) • e c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have : ∀ a b : Fin n, (if a < b then (1 + 2 * rh n b) • e a + (-1 + 2 * rh n a) • e b else 0) =
      (if a < b then (1 + 2 * rh n b) • e a else 0) + (if a < b then (-1 + 2 * rh n a) • e b else 0) := fun a b => by
    split_ifs <;> simp
  simp only [this, Finset.sum_add_distrib]
  rw [s1, s2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← add_smul, f_zero, zero_smul]
theorem pair_id (hE : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E) {a b : Fin n} (h : a < b) : E a b * E b a + E b a * E a b =
    (E a a * E b b + E b b * E a a) - (2 : ℂ) • (dg E a * dg E b - E b a * E a b) + (2 * rh n a * rh n b) • (1 : A) +
      ((1 + 2 * rh n b) • E a a + (-1 + 2 * rh n a) • E b b) := by
  have h1 := hE a b b a
  have h2 := hE a a b b
  simp only [if_true, h.ne, h.ne', if_false, sub_zero] at h1 h2
  have e1 : E a b * E b a = E b a * E a b + (E a a - E b b) := by rw [← h1]; abel
  have e2 : E b b * E a a = E a a * E b b := (sub_eq_zero.1 h2).symm
  rw [e1, e2]
  simp only [dg, Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module
theorem casimir_eq_trace_sq_sub_capelli_coeff (hE : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E) (h2 : 2 ≤ n) : ∃ κ : ℂ, ∑ a, ∑ b, E a b * E b a =
    (∑ a, E a a) * (∑ a, E a a) - (2 : ℂ) • (capelliPolynomial E).coeff (n - 2) + κ • (1 : A) := by
  refine ⟨∑ a, ∑ b, if a < b then 2 * rh n a * rh n b else 0, ?_⟩
  rw [Finset.sum_mul_sum, sum_split (fun a b => E a b * E b a), sum_split (fun a b => E a a * E b b), coeff2 h2]
  have : ∀ a b : Fin n, (if a < b then E a b * E b a + E b a * E a b else 0) =
      (if a < b then E a a * E b b + E b b * E a a else 0) - (2 : ℂ) • (if a < b then dg E a * dg E b - E b a * E a b else 0) +
      (if a < b then 2 * rh n a * rh n b else 0) • (1 : A) +
      (if a < b then (1 + 2 * rh n b) • E a a + (-1 + 2 * rh n a) • E b b else 0) := fun a b => by
    split_ifs with h
    · exact pair_id hE h
    · simp
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
  rw [pair_zero (fun a => E a a)]
  simp only [add_zero, add_assoc, add_sub_assoc]
theorem casimir_mem_of_capelliDet_mem (hn : 0 < n) (hE : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E) (L : A →ₗ[ℂ] M) (N : Submodule ℂ M)
    (h : ∀ u, L (RamanujanSelberg.capelliColumnDet E u) ∈ N) (h1 : L 1 ∈ N) (hT : L ((∑ a, E a a) * (∑ a, E a a)) ∈ N) :
    L (∑ a, ∑ b, E a b * E b a) ∈ N := by
  rcases Nat.lt_or_ge n 2 with l | l
  · obtain rfl : n = 1 := by omega
    simpa [Fin.sum_univ_one] using hT
  · obtain ⟨κ, e⟩ := casimir_eq_trace_sq_sub_capelli_coeff hE l
    rw [e, map_add, map_sub, map_smul, map_smul]
    exact N.add_mem (N.sub_mem hT (N.smul_mem _ (coeff_in E L N h _))) (N.smul_mem _ h1)
end alg
end AutomorphicRepComparison.CapelliCasimir₂
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.CapelliCasimir₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt elementaryLieDerivative)
open RamanujanSelberg.CapelliOperatorCalculus (ElementaryMatrixOperator SmoothFunctionEnd capelliColumnDet_elementaryMatrixOperator_val coe_Ee_eq_dE elementaryMatrixOperator_gl_relations)
open RamanujanSelberg.CapelliAlongHomomorphism (smooth_translate_of_smoothAt elementaryLieDerivative_comp_leftTranslate cap_one)
open AutomorphicRepComparison.Cen (evL lie_add trace_mem)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
def TT (j : GLFin n 𝕜 →* GK K n) (ψ : Fa K n) : Fa K n := ∑ a, elementaryLieDerivative j a a ψ
def OO (j : GLFin n 𝕜 →* GK K n) (ψ : Fa K n) : Fa K n := ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ)
theorem dE_eq_finrank_inv_smul_lieD_sub (a b : Fin n) (ψ : Fa K n) : elementaryLieDerivative j a b ψ =
    (Module.finrank ℝ 𝕜 : ℂ)⁻¹ • (lieDerivativeAlong j (single a b 1) ψ - Complex.I • lieDerivativeAlong j (single a b RCLike.I) ψ) := funext fun g => by
  simp only [elementaryLieDerivative, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
  rfl
theorem elementaryDeriv_add {φ ψ : Fa K n} (s : SmoothAt j φ) (s' : SmoothAt j ψ) (a b : Fin n) :
    elementaryLieDerivative j a b (φ + ψ) = elementaryLieDerivative j a b φ + elementaryLieDerivative j a b ψ := by
  simp only [dE_eq_finrank_inv_smul_lieD_sub, lie_add s s']
  module
theorem dE_map_smul (c : ℂ) (φ : Fa K n) (a b : Fin n) : elementaryLieDerivative j a b (c • φ) = c • elementaryLieDerivative j a b φ := by
  simp only [dE_eq_finrank_inv_smul_lieD_sub, AutomorphicRepComparison.Cen.lie_smul]
  module
theorem ev_E {ψ : Fa K n} (s : SmoothAt j ψ) (a b : Fin n) : evL s (ElementaryMatrixOperator a b : SmoothFunctionEnd 𝕜 n) = elementaryLieDerivative j a b ψ := funext fun g => by
  show ((ElementaryMatrixOperator a b : SmoothFunctionEnd 𝕜 n) ⟨_, smooth_translate_of_smoothAt s g⟩).1 1 = _
  rw [coe_Ee_eq_dE, elementaryLieDerivative_comp_leftTranslate]
  show elementaryLieDerivative j a b ψ (g * j 1) = _
  rw [map_one, mul_one]
theorem ev_mul (P Q : SmoothFunctionEnd 𝕜 n) {ψ ψ' : Fa K n} (s : SmoothAt j ψ) (s' : SmoothAt j ψ')
    (h : ∀ g, Q ⟨_, smooth_translate_of_smoothAt s g⟩ = ⟨_, smooth_translate_of_smoothAt s' g⟩) : evL s (P * Q) = evL s' P := funext fun g => by
  show (P (Q ⟨_, smooth_translate_of_smoothAt s g⟩)).1 1 = (P ⟨_, smooth_translate_of_smoothAt s' g⟩).1 1
  rw [h]
theorem E_step {ψ : Fa K n} (s : SmoothAt j ψ) (a b : Fin n) (s' : SmoothAt j (elementaryLieDerivative j a b ψ)) (g) :
    (ElementaryMatrixOperator a b : SmoothFunctionEnd 𝕜 n) ⟨_, smooth_translate_of_smoothAt s g⟩ = ⟨_, smooth_translate_of_smoothAt s' g⟩ := Subtype.ext (by
  rw [coe_Ee_eq_dE]; exact elementaryLieDerivative_comp_leftTranslate j g ψ a b)
theorem T_step {ψ : Fa K n} (s : SmoothAt j ψ) (s' : SmoothAt j (TT j ψ)) (g) :
    (∑ a, (ElementaryMatrixOperator a a : SmoothFunctionEnd 𝕜 n)) ⟨_, smooth_translate_of_smoothAt s g⟩ = ⟨_, smooth_translate_of_smoothAt s' g⟩ := Subtype.ext (funext fun x => by
  rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  show _ = TT j ψ (g * j x)
  simp only [TT, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coe_Ee_eq_dE]
  exact congrFun (elementaryLieDerivative_comp_leftTranslate j g ψ a a) x)
theorem ev_cap {ψ : Fa K n} (s : SmoothAt j ψ) (u : ℂ) : evL s (RamanujanSelberg.capelliColumnDet (ElementaryMatrixOperator : _ → _ → SmoothFunctionEnd 𝕜 n) u) = capelli j u ψ := funext fun g => by
  rw [cap_one]
  exact congrFun (capelliColumnDet_elementaryMatrixOperator_val u ⟨_, smooth_translate_of_smoothAt s g⟩) 1
theorem ev_one {ψ : Fa K n} (s : SmoothAt j ψ) : evL s (1 : SmoothFunctionEnd 𝕜 n) = ψ := funext fun g => by
  show ψ (g * j 1) = ψ g
  rw [map_one, mul_one]
theorem T_mem (hn : 0 < n) {N : Submodule ℂ (Fa K n)} {ψ : Fa K n} (s : SmoothAt j ψ) (h1 : ψ ∈ N)
    (h : ∀ u, capelli j u ψ ∈ N) : TT j ψ ∈ N := by
  have := trace_mem hn (ElementaryMatrixOperator : _ → _ → SmoothFunctionEnd 𝕜 n) (evL s) N (fun u => by rw [ev_cap]; exact h u) (by rw [ev_one]; exact h1)
  rw [map_sum] at this
  simp only [ev_E] at this
  exact this
theorem O_mem (hn : 0 < n) {N : Submodule ℂ (Fa K n)} (sN : ∀ ψ ∈ N, SmoothAt j ψ)
    (dN : ∀ ψ ∈ N, ∀ a b, SmoothAt j (elementaryLieDerivative j a b ψ)) (cN : ∀ u, ∀ ψ ∈ N, capelli j u ψ ∈ N) {ψ : Fa K n} (h1 : ψ ∈ N) :
    OO j ψ ∈ N ∧ TT j ψ ∈ N := by
  have s := sN ψ h1
  have tm := T_mem hn s h1 fun u => cN u ψ h1
  refine ⟨?_, tm⟩
  have sT := sN _ tm
  have tt : evL s ((∑ a, (ElementaryMatrixOperator a a : SmoothFunctionEnd 𝕜 n)) * ∑ a, (ElementaryMatrixOperator a a : SmoothFunctionEnd 𝕜 n)) ∈ N := by
    rw [ev_mul _ _ s sT (T_step s sT), map_sum]
    simp only [ev_E]
    exact T_mem hn sT tm fun u => cN u _ tm
  have := CapelliCasimir₂.casimir_mem_of_capelliDet_mem hn (elementaryMatrixOperator_gl_relations : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations (ElementaryMatrixOperator : _ → _ → SmoothFunctionEnd 𝕜 n)) (evL s) N (fun u => by rw [ev_cap]; exact cN u ψ h1)
    (by rw [ev_one]; exact h1) tt
  have e : ∀ a b, evL s ((ElementaryMatrixOperator a b : SmoothFunctionEnd 𝕜 n) * (ElementaryMatrixOperator b a : SmoothFunctionEnd 𝕜 n)) = elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ) := fun a b => by
    rw [ev_mul _ _ s (dN ψ h1 b a) (E_step s b a (dN ψ h1 b a)), ev_E (dN ψ h1 b a)]
  simp only [map_sum, e] at this
  exact this
theorem cap_mem {V : Submodule ℂ (Fa K n)} (d : ∀ ψ ∈ V, ∀ a b, elementaryLieDerivative j a b ψ ∈ V) (u : ℂ) {ψ : Fa K n} (h : ψ ∈ V) :
    capelli j u ψ ∈ V := by
  have fold : ∀ (σ : Equiv.Perm (Fin n)) (l : List (Fin n)), l.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op j σ u) ψ ∈ V := fun σ l => by
    induction l with
    | nil => exact h
    | cons b l ih =>
      rw [List.foldr_cons]
      have : RamanujanSelberg.CapelliAlongHomomorphism.op j σ u b (l.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op j σ u) ψ) = elementaryLieDerivative j (σ b) b (l.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op j σ u) ψ) +
          (if σ b = b then u + ((n : ℂ) - 1) / 2 - b.val else 0) • l.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op j σ u) ψ := funext fun x => by
        simp only [RamanujanSelberg.CapelliAlongHomomorphism.op, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [this]
      exact V.add_mem (d _ ih _ _) (V.smul_mem _ ih)
  have : capelli j u ψ = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) • (List.finRange n).foldr (RamanujanSelberg.CapelliAlongHomomorphism.op j σ u) ψ := funext fun g => by
    rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_eq, Finset.sum_apply]
    rfl
  rw [this]
  exact V.sum_mem fun σ _ => V.smul_mem _ (fold σ _)
end AutomorphicRepComparison.CapelliCasimir₂
end
end
section
open NumberField Matrix
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.CapelliCasimir₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_val expG_zero)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt elementaryLieDerivative cj)
open DeterminantTwist₂ (cx mulFn_absDetPow_apply absDetPow_mul)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
theorem lie_tw {x : ℝ} {X : SquareMatrix₇ n 𝕜} {l : ℝ} (h : ∀ t : ℝ, cx x (j (matrixExpGL X t)) = ((Real.exp (t * l) : ℝ) : ℂ))
    {ψ : Fa K n} (s : SmoothAt j ψ) :
    lieDerivativeAlong j X (mulFn (cx x) ψ) = mulFn (cx x) (lieDerivativeAlong j X ψ) + (l : ℂ) • mulFn (cx x) ψ := funext fun g => by
  have a := AutomorphicRepComparison.Cen.hasDerivAt_lieD_zero s X g
  have b : HasDerivAt (fun t : ℝ => ((Real.exp (t * l) : ℝ) : ℂ)) (l : ℂ) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const l).exp).ofReal_comp
    simpa using this
  have c : HasDerivAt (fun t : ℝ => cx x g * (((Real.exp (t * l) : ℝ) : ℂ) * ψ (g * j (matrixExpGL X t)))) _ 0 :=
    (b.mul a).const_mul (cx x g)
  have e : (fun t : ℝ => mulFn (cx x) ψ (g * j (matrixExpGL X t))) =
      fun t => cx x g * (((Real.exp (t * l) : ℝ) : ℂ) * ψ (g * j (matrixExpGL X t))) := funext fun t => by
    rw [mulFn_absDetPow_apply, absDetPow_mul, h, mul_assoc]
  show deriv (fun t : ℝ => mulFn (cx x) ψ (g * j (matrixExpGL X t))) 0 = _
  rw [e, c.deriv]
  simp only [expG_zero, map_one, mul_one, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mulFn_absDetPow_apply]
  ring
theorem exp_nil {X : SquareMatrix₇ n 𝕜} (h : X * X = 0) : NormedSpace.exp X = 1 + X := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) X
  refine hs.unique ?_
  have : HasSum (fun k : ℕ => ((k.factorial : 𝕜)⁻¹) • X ^ k) (∑ k ∈ Finset.range 2, ((k.factorial : 𝕜)⁻¹) • X ^ k) :=
    hasSum_sum_of_ne_finset_zero (fun k hk => by
    have : 2 ≤ k := by
      have := hk
      simp at this
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le this
    rw [pow_add, pow_two, h, zero_mul, smul_zero])
  have e : ∑ k ∈ Finset.range 2, ((k.factorial : 𝕜)⁻¹) • X ^ k = 1 + X := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  rw [← e]
  exact this
theorem det_d (a : Fin n) (c : 𝕜) (t : ℝ) : (matrixExpGL (single a a c) t).val.det = NormedSpace.exp ((t : 𝕜) * c) := by
  have e : (t : 𝕜) • single a a c = diagonal fun i => if i = a then (t : 𝕜) * c else 0 := by
    ext p q
    by_cases h : p = q
    · subst h; by_cases h' : p = a <;> simp [single_apply, h', eq_comm]
    · simp [single_apply, h]
      intro h1 h2; exact absurd (h1.symm.trans h2) h
  rw [expG_val, e, Matrix.exp_diagonal, det_diagonal, Finset.prod_eq_single a (fun b _ q => by simp [q]) (by simp)]
  simp
theorem det_n {a b : Fin n} (q : a ≠ b) (c : 𝕜) (t : ℝ) : (matrixExpGL (single a b c) t).val.det = 1 := by
  have e : (t : 𝕜) • single a b c = single a b ((t : 𝕜) * c) := by rw [smul_single, smul_eq_mul]
  rw [expG_val, e, exp_nil (single_mul_single_of_ne _ _ _ _ q.symm _), ← transvection, det_transvection_of_ne _ _ q]
theorem det_nrm (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z)) (a b : Fin n) (c : 𝕜) (t : ℝ) :
    ‖(matrixExpGL (single a b c) t).val.det‖ = Real.exp (t * if a = b then RCLike.re c else 0) := by
  by_cases q : a = b
  · subst q; simp [det_d, hx]
  · simp [det_n q, q]
theorem nrm_R (z : ℝ) : ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z) := by
  rw [← Real.exp_eq_exp_ℝ]; simp [abs_of_pos (Real.exp_pos z)]
theorem nrm_C (z : ℂ) : ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z) := by
  rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]; rfl
theorem ab_R (w : RP K) (h : GLFin n ℝ) : abI (adelicDet (jR w h : GK K n)) = ‖h.val.det‖ ^ 1 := by
  show abI (adelicDet ((((Pi.mulSingle w h, 1) : RankinSelbergTheory.ArchimedeanGL₃ K n), 1) : GK K n)) = _
  rw [DeterminantTwist₂.ab_fin, pow_one, Real.norm_eq_abs, Finset.prod_eq_single w (fun v _ e => by simp [Pi.mulSingle_eq_of_ne e]) (by simp)]
  simp
theorem ab_C (w : CP K) (h : GLFin n ℂ) : abI (adelicDet (jC w h : GK K n)) = ‖h.val.det‖ ^ 2 := by
  show abI (adelicDet ((((1, Pi.mulSingle w h) : RankinSelbergTheory.ArchimedeanGL₃ K n), 1) : GK K n)) = _
  rw [DeterminantTwist₂.ab_fin, Finset.prod_eq_single w (fun v _ e => by simp [Pi.mulSingle_eq_of_ne e]) (by simp)]
  simp
theorem abs_det_complexPlace_conj (w : CP K) (h : GLFin n ℂ) : abI (adelicDet ((jC w).comp (cj n) h : GK K n)) = ‖h.val.det‖ ^ 2 := by
  rw [MonoidHom.comp_apply, ab_C]
  have : (cj n h).val = h.val.map (starRingEnd ℂ) := rfl
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp
def RestrictsAbsDet (j : GLFin n 𝕜 →* GK K n) : Prop := ∀ h, abI (adelicDet (j h)) = ‖h.val.det‖ ^ Module.finrank ℝ 𝕜
theorem cx_expG_single_eq_exp (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z)) (A : RestrictsAbsDet j) (x : ℝ) (a b : Fin n) (c : 𝕜) (t : ℝ) :
    cx x (j (matrixExpGL (single a b c) t)) =
      ((Real.exp (t * ((Module.finrank ℝ 𝕜 : ℝ) * x * if a = b then RCLike.re c else 0)) : ℝ) : ℂ) := by
  rw [cx, A, det_nrm hx, ← Real.exp_nat_mul, ← Complex.ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring
theorem elementaryDeriv_mulFn_twist (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z)) (A : RestrictsAbsDet j) (x : ℝ) (a b : Fin n) {ψ : Fa K n}
    (s : SmoothAt j ψ) : elementaryLieDerivative j a b (mulFn (cx x) ψ) = mulFn (cx x) (elementaryLieDerivative j a b ψ) + (if a = b then (x : ℂ) else 0) • mulFn (cx x) ψ := by
  have f0 : (Module.finrank ℝ 𝕜 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [dE_eq_finrank_inv_smul_lieD_sub, dE_eq_finrank_inv_smul_lieD_sub, lie_tw (cx_expG_single_eq_exp hx A x a b 1) s, lie_tw (cx_expG_single_eq_exp hx A x a b RCLike.I) s]
  funext g
  simp only [mulFn_absDetPow_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, RCLike.one_re, RCLike.I_re]
  by_cases q : a = b
  · simp only [q, if_true]
    push_cast
    field_simp
    ring
  · simp only [q, if_false]
    push_cast
    ring
end AutomorphicRepComparison.CapelliCasimir₂
end
end
