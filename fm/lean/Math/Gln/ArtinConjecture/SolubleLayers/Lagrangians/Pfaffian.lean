import Gln.ArtinConjecture.SolubleLayers.Lagrangians.ExteriorAlgebra
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Identities
set_option linter.unusedSectionVars false
namespace ArtinSoluble.T
open Finset
variable {ι : Type} [LinearOrder ι] [Fintype ι] {R : Type} [CommRing R] {M M' : Matrix ι ι R}
local notation "lin" => ExteriorAlgebra.ι (M := ι → R) R

lemma IsAlt.neg (h : IsAlt M) : IsAlt (-M) := ⟨fun i => by simp [h.1], fun i j => by simp [h.2 i j]⟩
lemma IsAlt.sub (h : IsAlt M) (h' : IsAlt M') : IsAlt (M - M') :=
  ⟨fun i => by simp [h.1, h'.1], fun i j => by simp [h.2 i j, h'.2 i j]; ring⟩
lemma isAlt_matOf (P : Finset ι → R) : IsAlt (matOf P) :=
  ⟨fun i => by simp [matOf], fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [matOf, h, h.not_gt]
    · simp [matOf]
    · simp [matOf, h, h.not_gt]⟩

def xx (i j : ι) : Subalgebra.center R (GrassmannAlgebra R ι) := ⟨gen i * gen j, Subalgebra.mem_center_iff.2 fun u => by
  induction u using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes _ _
  | ι v => rw [gen, gen, ← mul_assoc, lin_swap v, neg_mul, mul_assoc, lin_swap v]; simp [mul_assoc]
  | mul a b ha hb => exact (Commute.mul_left ha hb).eq
  | add a b ha hb => exact (Commute.add_left ha hb).eq⟩
lemma generator_mul_self_mul_eq_zero (i j : ι) : (gen i * (gen i * gen j) : GrassmannAlgebra R ι) = 0 := by simp [← mul_assoc]
lemma gen_mul_xx' (i j : ι) : (gen j * (gen i * gen j) : GrassmannAlgebra R ι) = 0 := by rw [gen_swap i j]; simp [← mul_assoc]
lemma xx_mul_self_eq_zero (i j : ι) : (xx i j * xx i j : Subalgebra.center R (GrassmannAlgebra R ι)) = 0 :=
  Subtype.ext (by simp [xx, mul_assoc, gen_mul_xx'])
lemma exp_eq (M : Matrix ι ι R) :
    exp M = (∏ e : ι × ι with e.1 < e.2, (1 + M e.1 e.2 • xx e.1 e.2) : Subalgebra.center R (GrassmannAlgebra R ι)) := by
  rw [← prod_map_toList, SubmonoidClass.coe_list_prod, List.map_map]; rfl
lemma exp_comm (M : Matrix ι ι R) (u : GrassmannAlgebra R ι) : u * exp M = exp M * u := by
  rw [exp_eq]; exact Subalgebra.mem_center_iff.1 (Subtype.prop _) u
@[simp] lemma exp_zero : exp (0 : Matrix ι ι R) = 1 := by simp [exp]
theorem exp_add (M M' : Matrix ι ι R) : exp (M + M') = exp M * exp M' := by
  rw [exp_eq, exp_eq, exp_eq, ← Subalgebra.coe_mul, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun e _ => Subtype.ext ?_)
  simp [xx, mul_add, add_mul, mul_assoc, gen_mul_xx', add_smul, add_assoc]
@[simp] lemma exp_neg_mul (M : Matrix ι ι R) : exp (-M) * exp M = 1 := by simp [← exp_add]

@[simp] lemma coeff_exp_empty (M : Matrix ι ι R) : coeff (exp M) ∅ = 1 := by
  unfold exp; generalize Finset.toList _ = l
  induction l with
  | nil => simp
  | cons e l ih => rw [List.map_cons, List.prod_cons, coeff_mul_empty, ih]; simp [coeff_mul_empty, gen]
@[simp] lemma pfaffian_empty (M : Matrix ι ι R) : pf M ∅ = 1 := coeff_exp_empty M

theorem der_exp (h : IsAlt M) (q : ι) : der q (exp M) = lin (M q) * exp M := by
  let l (e : ι × ι) : GrassmannAlgebra R ι := (if q = e.1 then M e.1 e.2 • gen e.2 else 0) - (if q = e.2 then M e.1 e.2 • gen e.1 else 0)
  have key (S : Finset (ι × ι)) : der q (∏ e ∈ S, (1 + M e.1 e.2 • xx e.1 e.2) : Subalgebra.center R (GrassmannAlgebra R ι)).1
      = (∑ e ∈ S, l e) * (∏ e ∈ S, (1 + M e.1 e.2 • xx e.1 e.2) : Subalgebra.center R (GrassmannAlgebra R ι)).1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert e S he ih =>
      rw [prod_insert he, sum_insert he, Subalgebra.coe_mul]
      generalize (∏ e ∈ S, (1 + M e.1 e.2 • xx e.1 e.2) : Subalgebra.center R (GrassmannAlgebra R ι)).1 = u at ih
      set f : Subalgebra.center R (GrassmannAlgebra R ι) := 1 + M e.1 e.2 • xx e.1 e.2
      have hf : f.1 = 1 + M e.1 e.2 • (gen e.1 * gen e.2) := rfl
      have h1 : l e * f.1 = l e := by simp [hf, mul_add, l, sub_mul, generator_mul_self_mul_eq_zero, gen_mul_xx']
      have h2 : der q (f.1 * u) = l e * u + f.1 * der q u := by
        simp [hf, add_mul, mul_assoc, der_gen_mul, l, sub_mul, mul_sub, smul_sub]; abel
      rw [h2, ih, add_mul, ← mul_assoc (l e), h1, ← mul_assoc, ← mul_assoc, Subalgebra.mem_center_iff.1 f.2]
  rw [exp_eq, key]; congr 1
  simp only [l, sum_sub_distrib, sum_filter]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type, ← sum_sub_distrib, lin_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single q fun x hx => by simp [hx.symm], Fintype.sum_eq_single q fun x hx => by simp [hx.symm]]
  rcases lt_trichotomy q j with hj | rfl | hj
  · simp [hj, hj.not_gt]
  · simp [h.1]
  · simp [hj, hj.not_gt, h.2 q j]

lemma ev_exp (h : IsAlt M) {n : ℕ} (v : Fin (n + 2) → ι) : ev v (exp M) =
    ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * M (v 0) (Fin.tail v j) * ev (Fin.tail v ∘ j.succAbove) (exp M) := by
  rw [ev_succ, der_exp h, ev_lin_mul]
lemma ev_exp_odd (h : IsAlt M) : ∀ {n : ℕ} (v : Fin n → ι), Odd n → ev v (exp M) = 0
  | 0, _, hn => by simp at hn
  | 1, v, _ => by simp [ev_succ, ev_zero, der_exp h, coeff_mul_empty]
  | n + 2, v, hn => by rw [ev_exp h]; exact sum_eq_zero fun j _ => by rw [ev_exp_odd h _ (by grind), mul_zero]
lemma ev_exp_neg (h : IsAlt M) : ∀ {n : ℕ} (v : Fin n → ι), ev v (exp (-M)) = (-1) ^ (n / 2) * ev v (exp M)
  | 0, _ => by simp [ev_zero]
  | 1, v => by simp [ev_exp_odd h v odd_one, ev_exp_odd h.neg v odd_one]
  | n + 2, v => by
    rw [ev_exp h, ev_exp h.neg, mul_sum]
    exact sum_congr rfl fun j _ => by rw [ev_exp_neg h, Nat.add_div_right _ two_pos, Matrix.neg_apply]; ring
lemma isSystem_pfaffian (h : IsAlt M) : IsSystem (pf M) := fun J hJ => by rw [pf, coeff_eq_ev, ev_exp_odd h _ hJ]
lemma pfaffian_neg (h : IsAlt M) (J : Finset ι) : pf (-M) J = (-1) ^ (J.card / 2) * pf M J := by
  rw [pf, pf, coeff_eq_ev, coeff_eq_ev, ev_exp_neg h]
lemma pfaffian_pair (h : IsAlt M) {i j : ι} (hij : i < j) : pf M {i, j} = M i j := by
  have := coeff_der j (der i (exp M)) ∅
  rw [coeff_der i, der_exp h, der_lin_mul] at this
  simpa [coeff_mul_empty, hij.ne, eps, hij.not_gt, pf] using this.symm

lemma coeff_mul_exp_neg (h : IsAlt M) (P : Finset ι → R) (Q : Finset ι) :
    coeff (coeff.symm P * exp (-M)) Q = ∑ J ∈ Q.powerset with Even J.card, sg Q J • (P (Q \ J) * pf M J) := by
  rw [exp_comm, coeff_mul, sum_filter]
  refine sum_congr rfl fun J _ => ?_
  rw [← pf, pfaffian_neg h]; split_ifs with hJ
  · simp [sg]; ring
  · simp [isSystem_pfaffian h J (by simpa using hJ)]

theorem within_pfaffian_iff (h : IsAlt M) {P : Finset ι → R} (hP : IsSystem P) (n : ℕ) :
    Within n P (pf M) ↔ GrassmannDegreeLE n (coeff.symm P * exp (-M)) := by
  refine ⟨fun hw Q hQ => ?_, fun hd Q _ hQ => by rw [← coeff_mul_exp_neg h, hd Q hQ]⟩
  rw [coeff_mul_exp_neg h]
  by_cases he : Even Q.card
  · exact hw Q he hQ
  · refine sum_eq_zero fun J hJ => ?_
    simp only [mem_filter, mem_powerset] at hJ
    have := card_sdiff_add_card_eq_card hJ.1
    rw [hP _ (by grind)]; simp

theorem wick_pfaffian (h : IsAlt M) : Wick (pf M) := by
  intro Q _ hQ q _
  have : coeff (gen q * der q (exp (-M)) * exp M) Q = 0 := by
    rw [der_exp h.neg, mul_assoc, mul_assoc, exp_neg_mul, mul_one, lin_eq_sum, mul_sum, map_sum, Finset.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    have : ({q, j} : Finset ι) ≠ Q := by rintro rfl; exact hQ.not_ge card_le_two
    rw [mul_smul_comm, gen_eq_mon j, gen_mul_mon]; split_ifs
    · simp
    · rw [map_smul, map_zsmul]; simp [coeff_mon, this]
  rw [← this, coeff_mul, sum_filter]
  refine sum_congr rfl fun J _ => ?_
  rw [coeff_gen_mul_der, ← pf, ← pf, pfaffian_neg h]
  by_cases hJ : Even J.card
  · by_cases hq : q ∈ J <;> simp [hJ, hq, sg]; ring
  · simp [isSystem_pfaffian h J (by simpa using hJ)]

theorem Wick.eq_pfaffian_of_wick {P : Finset ι → R} (hw : Wick P) (hP : IsSystem P) (h0 : P ∅ = 1) : P = pf (matOf P) := by
  have h := isAlt_matOf P
  funext Q
  induction Q using Finset.strongInduction with
  | H Q ih =>
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp [h0]
  rcases Nat.even_or_odd Q.card with he | ho
  swap
  · rw [hP Q ho, isSystem_pfaffian h Q ho]
  by_cases h2 : Q.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 h2
    rcases hij.lt_or_gt with hij | hij
    · simp [pfaffian_pair h hij]; simp [matOf, hij]
    · rw [pair_comm, pfaffian_pair h hij]; simp [matOf, hij]
  have hQ : 2 < Q.card := by have := card_pos.2 ⟨q, hq⟩; grind
  have e := (hw Q he hQ q hq).trans (wick_pfaffian h Q he hQ q hq).symm
  have hm : Q ∈ Q.powerset.filter fun J => Even J.card ∧ q ∈ J := by simp [he, hq]
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm,
    sum_congr rfl (g := fun J => sg Q J • (pf (matOf P) (Q \ J) * pf (matOf P) J)), add_left_inj] at e
  · simp [sg, h0] at e
    exact ((isUnit_neg_one (α := R)).pow _).mul_left_cancel e
  · intro J hJ
    simp only [mem_erase, mem_filter, mem_powerset] at hJ
    rw [ih J (Finset.ssubset_iff_subset_ne.2 ⟨hJ.2.1, hJ.1⟩), ih _ (sdiff_ssubset hJ.2.1 ⟨q, hJ.2.2.2⟩)]

inductive Derivs (E : GrassmannAlgebra R ι) : GrassmannAlgebra R ι → Prop
  | self : Derivs E E
  | der (q) {u} : Derivs E u → Derivs E (der q u)
  | comb (r : R) {u v} : Derivs E u → Derivs E v → Derivs E (r • u - v)

theorem minor_eq_zero (h : IsAlt M) {r : ℕ} (hr : GrassmannDegreeLE r (exp M)) {k : ℕ} (hk : r < k) (a b : Fin k → ι) :
    (M.submatrix a b).det = 0 := by
  have h1 (u) (hu : Derivs (exp M) u) : GrassmannDegreeLE r u := by
    induction hu with
    | self => exact hr
    | der q _ ih => exact ih.der q
    | comb c _ _ i1 i2 => intro J hJ; simp [i1 J hJ, i2 J hJ]
  have h2 (q u) (hu : Derivs (exp M) u) : Derivs (exp M) (lin (M q) * u) := by
    induction hu with
    | self => rw [← der_exp h]; exact .der q .self
    | der j hu ih => simpa [der_lin_mul] using Derivs.comb (M q j) hu (ih.der j)
    | comb c _ _ i1 i2 => simpa [mul_sub] using Derivs.comb c i1 i2
  have h3 (k) (a : Fin k → ι) : Derivs (exp M) (ExteriorAlgebra.ιMulti R k (fun i => M (a i)) * exp M) := by
    induction k with
    | zero => simpa using Derivs.self
    | succ k ih => rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc]; exact h2 _ _ (ih (Fin.tail a))
  have := ev_eq_zero b fun J hJ => h1 _ (h3 k a) J (hJ ▸ hk)
  rwa [ev_prod_mul, coeff_exp_empty, mul_one] at this

lemma det_bordered (h : IsAlt M) {n : ℕ} (v : Fin n → ι) (a b : ι) :
    (M.submatrix (Fin.cons a v : Fin (n + 1) → ι) (Fin.cons b v : Fin (n + 1) → ι)).det =
      ev v (exp M) * ev v (der b (der a (exp M))) + ev v (der a (exp M)) * ev v (der b (exp M)) := by
  induction n generalizing a b with
  | zero => simp [ev_zero, der_exp h, der_lin_mul, coeff_mul_empty]
  | succ n ih =>
    have h0 : (M.submatrix v v).det = ev v (exp M) ^ 2 := by
      rw [ev_succ]; simpa [sq] using ih (Fin.tail v) (v 0) (v 0)
    have h1 (j : Fin (n + 1)) : (M.submatrix v ((Fin.cons b v : Fin (n + 2) → ι) ∘ j.succ.succAbove)).det =
        ev v (exp M) * ev (v ∘ j.succAbove) (der b (exp M)) - ev (v ∘ j.succAbove) (exp M) * ev v (der b (exp M)) := by
      have e1 : (Fin.cons (v j) (v ∘ j.succAbove) : Fin (n + 1) → ι) ∘ j.cycleRange = v := by
        ext i; induction i using j.succAboveCases <;> simp [-Fin.cons_apply_cycleRange, -Fin.cons_comp_cycleRange]
      have e2 : (Fin.cons b v : Fin (n + 2) → ι) ∘ j.succ.succAbove = Fin.cons b (v ∘ j.succAbove) := by
        ext i; induction i using Fin.cases <;> simp [Fin.removeNth]
      have := Matrix.det_permute j.cycleRange
        (M.submatrix (Fin.cons (v j) (v ∘ j.succAbove) : Fin (n + 1) → ι) (Fin.cons b (v ∘ j.succAbove) : Fin (n + 1) → ι))
      rw [Matrix.submatrix_submatrix, e1, ih, der_swap, map_neg, ev_succAbove, ev_succAbove, Fin.sign_cycleRange,
        Function.comp_id] at this
      rw [e2, this]
      rcases Nat.even_or_odd j with hj | hj <;> simp [hj.neg_one_pow] <;> ring
    have e0 (c : ι) : (Fin.cons c v : Fin (n + 2) → ι) ∘ Fin.succ = v := by ext; simp
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Matrix.submatrix_submatrix, e0, Fin.succAbove_zero, h0, h1]
    rw [der_exp h a, der_lin_mul, map_sub, ev_lin_mul, ev_lin_mul, mul_sub, sub_add, sub_eq_add_neg _ (_ - _), mul_sum, sum_mul,
      ← sum_sub_distrib, ← sum_neg_distrib]
    congr 1
    · simp; ring
    · exact sum_congr rfl fun j _ => by simp; ring

lemma det_eq_ev_sq (h : IsAlt M) {n : ℕ} (v : Fin n → ι) : (M.submatrix v v).det = ev v (exp M) ^ 2 := by
  cases n with
  | zero => simp [ev_zero]
  | succ n => rw [ev_succ]; simpa [sq] using det_bordered h (Fin.tail v) (v 0) (v 0)

theorem det_eq_pfaffian_sq (h : IsAlt M) (J : Finset ι) : (M.submatrix ((↑) : J → ι) (↑)).det = pf M J ^ 2 := by
  rw [pf, coeff_eq_ev, ← det_eq_ev_sq h, ← Matrix.det_submatrix_equiv_self (J.orderIsoOfFin rfl).toEquiv]; rfl
end ArtinSoluble.T
