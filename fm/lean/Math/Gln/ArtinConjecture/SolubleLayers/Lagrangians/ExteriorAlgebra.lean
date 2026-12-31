import Gln.ArtinConjecture.SolubleLayers.Lagrangians.WickSystems
set_option linter.unusedSectionVars false
namespace ArtinSoluble.T
open Finset
variable {ι : Type} [LinearOrder ι]

@[simp] lemma eps_empty (a : ι) : eps a ∅ = 1 := by simp [eps]
lemma eps_insert (a : ι) {b : ι} {J : Finset ι} (h : b ∉ J) :
    eps a (insert b J) = (if b < a then -1 else 1) * eps a J := prod_insert h
lemma eps_of_le {a : ι} {J : Finset ι} (h : ∀ b ∈ J, a ≤ b) : eps a J = 1 :=
  prod_eq_one fun b hb => if_neg (h b hb).not_gt
lemma eps_union (a : ι) {J K : Finset ι} (h : Disjoint J K) : eps a (J ∪ K) = eps a J * eps a K := prod_union h
lemma eps_mul_self (a : ι) (J : Finset ι) : eps a J * eps a J = 1 := by
  rw [eps, ← prod_mul_distrib]; exact prod_eq_one fun b _ => by split_ifs <;> simp
@[simp] lemma sh_empty_left (K : Finset ι) : sh ∅ K = 1 := by simp [sh]
@[simp] lemma sh_empty_right (K : Finset ι) : sh K ∅ = 1 := by simp [sh]

variable [Fintype ι] {R : Type} [CommRing R]
local notation "lin" => ExteriorAlgebra.ι (M := ι → R) R

lemma lin_swap (v w : ι → R) : lin v * lin w = -(lin w * lin v) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
lemma gen_swap (a b : ι) : (gen a * gen b : GrassmannAlgebra R ι) = -(gen b * gen a) := lin_swap _ _
@[simp] lemma gen_sq (a : ι) : (gen a * gen a : GrassmannAlgebra R ι) = 0 := ExteriorAlgebra.ι_sq_zero _
lemma lin_eq_sum (v : ι → R) : lin v = ∑ j, v j • (gen j : GrassmannAlgebra R ι) := by
  simp only [gen, ← map_smul, ← map_sum]; congr 1; ext i; simp [Pi.single_apply]

lemma mon_eq_prod (J : Finset ι) : (mon J : GrassmannAlgebra R ι) = (J.sort.map gen).prod := by
  rw [mon, ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [gen, Set.powersetCard.ofFinEmbEquiv_symm_apply, Finset.orderEmbOfFin_apply]
@[simp] lemma mon_empty : (mon ∅ : GrassmannAlgebra R ι) = 1 := by simp [mon_eq_prod]
lemma mon_insert {a : ι} {J : Finset ι} (h : ∀ b ∈ J, a < b) : (mon (insert a J) : GrassmannAlgebra R ι) = gen a * mon J := by
  rw [mon_eq_prod, mon_eq_prod, sort_insert _ (fun b hb => (h b hb).le) (fun ha => (h a ha).false)]; simp

lemma gen_mul_mon (q : ι) (J : Finset ι) :
    (gen q * mon J : GrassmannAlgebra R ι) = if q ∈ J then 0 else eps q J • mon (insert q J) := by
  induction J using Finset.induction_on_min with
  | empty => rw [mon_insert (by simp)]; simp
  | insert a J h ih =>
    have ha : a ∉ J := fun ha => (h a ha).false
    rcases lt_trichotomy q a with hq | rfl | hq
    · have h2 : ∀ b ∈ insert a J, q < b := by grind
      rw [if_neg fun hh => (h2 q hh).false, mon_insert h2, eps_of_le fun b hb => (h2 b hb).le, one_smul]
    · simp [mon_insert h, ← mul_assoc]
    · rw [mon_insert h, ← mul_assoc, gen_swap, neg_mul, mul_assoc, ih, insert_comm q,
        mon_insert (a := a) (by grind), eps_insert _ ha, if_pos hq]
      by_cases hJ : q ∈ J
      · simp [hJ]
      · rw [if_neg hJ, if_neg (by grind), mul_smul_comm, neg_one_mul, neg_smul]

lemma mon_mul_mon (J K : Finset ι) :
    (mon J * mon K : GrassmannAlgebra R ι) = if Disjoint J K then sh J K • mon (J ∪ K) else 0 := by
  induction J using Finset.induction_on_min with
  | empty => simp
  | insert a J h ih =>
    have ha : a ∉ J := fun ha => (h a ha).false
    rw [mon_insert h, mul_assoc, ih]
    by_cases hd : Disjoint J K
    · rw [if_pos hd, mul_smul_comm, gen_mul_mon]
      by_cases hK : a ∈ K
      · simp [hK]
      · rw [if_neg (by grind), if_pos (by simp [hd, hK]), eps_union _ hd, eps_of_le fun b hb => (h b hb).le,
          smul_smul, insert_union, sh, sh, prod_insert ha, one_mul, mul_comm]
    · simp [hd]

lemma coeff_mon (J K : Finset ι) : coeff (mon J : GrassmannAlgebra R ι) K = if J = K then 1 else 0 := by
  simp [coeff, Finsupp.single_apply]
lemma coeff_symm_apply (P : Finset ι → R) : coeff.symm P = ∑ J, P J • (mon J : GrassmannAlgebra R ι) :=
  Module.Basis.equivFun_symm_apply _ _
lemma mon_induction {p : GrassmannAlgebra R ι → Prop} (u : GrassmannAlgebra R ι) (b : ∀ J, p (mon J))
    (add : ∀ u v, p u → p v → p (u + v)) (smul : ∀ (r : R) u, p u → p (r • u)) : p u := by
  rw [← coeff.symm_apply_apply u, coeff_symm_apply]
  exact sum_induction _ p add (by simpa using smul 0 _ (b ∅)) fun J _ => smul _ _ (b J)

theorem coeff_mul (u v : GrassmannAlgebra R ι) (Q : Finset ι) :
    coeff (u * v) Q = ∑ J ∈ Q.powerset, (sh J (Q \ J) : R) * (coeff u J * coeff v (Q \ J)) := by
  induction u using mon_induction with
  | add u u' h h' => simp [add_mul, mul_add, h, h', sum_add_distrib]
  | smul r u h => simp only [smul_mul_assoc, map_smul, Pi.smul_apply, h, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  | b J =>
  induction v using mon_induction with
  | add u u' h h' => simp [mul_add, h, h', sum_add_distrib]
  | smul r u h => simp only [mul_smul_comm, map_smul, Pi.smul_apply, h, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  | b K =>
    simp only [coeff_mon J, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_powerset, mon_mul_mon]
    by_cases hd : Disjoint J K
    · rw [if_pos hd, map_zsmul, Pi.smul_apply, coeff_mon, coeff_mon]
      by_cases hQ : J ∪ K = Q
      · subst hQ; simp [union_sdiff_cancel_left hd]
      · rw [if_neg hQ]; split_ifs with h1 h2 <;> try simp
        exact (hQ (h2 ▸ union_sdiff_of_subset h1)).elim
    · have : K ≠ Q \ J := fun h => hd (h ▸ disjoint_sdiff)
      simp [hd, coeff_mon, this]

lemma coeff_mul_empty (u v : GrassmannAlgebra R ι) : coeff (u * v) ∅ = coeff u ∅ * coeff v ∅ := by simp [coeff_mul]
@[simp] lemma coeff_one_empty : coeff (1 : GrassmannAlgebra R ι) ∅ = 1 := by rw [← mon_empty, coeff_mon]; simp
lemma gen_eq_mon (a : ι) : (gen a : GrassmannAlgebra R ι) = mon {a} := by simp [mon_eq_prod]
@[simp] lemma coeff_lin_empty (v : ι → R) : coeff (lin v) ∅ = 0 := by simp [lin_eq_sum, gen_eq_mon, coeff_mon]

def der (q : ι) : Module.End R (GrassmannAlgebra R ι) := CliffordAlgebra.contractLeft (LinearMap.proj q)
lemma der_lin_mul (q : ι) (v : ι → R) (u : GrassmannAlgebra R ι) : der q (lin v * u) = v q • u - lin v * der q u :=
  CliffordAlgebra.contractLeft_ι_mul _ _ _
lemma der_gen_mul (q a : ι) (u : GrassmannAlgebra R ι) : der q (gen a * u) = (if q = a then u else 0) - gen a * der q u := by
  simp [gen, der_lin_mul, Pi.single_apply]
@[simp] lemma der_one (q : ι) : der q (1 : GrassmannAlgebra R ι) = 0 := CliffordAlgebra.contractLeft_one _ _
lemma der_swap (a b : ι) (u : GrassmannAlgebra R ι) : der a (der b u) = -der b (der a u) := CliffordAlgebra.contractLeft_comm _ _ _
@[simp] lemma der_der (a : ι) (u : GrassmannAlgebra R ι) : der a (der a u) = 0 := CliffordAlgebra.contractLeft_contractLeft _ _

lemma der_mon_of_notMem {q : ι} {J : Finset ι} (hq : q ∉ J) : der q (mon J : GrassmannAlgebra R ι) = 0 := by
  induction J using Finset.induction_on_min with
  | empty => simp
  | insert a J h ih => rw [mon_insert h, der_gen_mul, ih (by grind), if_neg (by grind)]; simp
lemma mon_insert' {q : ι} {J : Finset ι} (hq : q ∉ J) : (mon (insert q J) : GrassmannAlgebra R ι) = eps q J • (gen q * mon J) := by
  rw [gen_mul_mon, if_neg hq, smul_smul, eps_mul_self, one_smul]
lemma der_mon_insert {q : ι} {J : Finset ι} (hq : q ∉ J) : der q (mon (insert q J) : GrassmannAlgebra R ι) = eps q J • mon J := by
  rw [mon_insert' hq, map_zsmul, der_gen_mul, der_mon_of_notMem hq]; simp

lemma coeff_der (q : ι) (u : GrassmannAlgebra R ι) (K : Finset ι) :
    coeff (der q u) K = if q ∈ K then 0 else eps q K * coeff u (insert q K) := by
  induction u using mon_induction with
  | add u u' h h' => simp only [map_add, Pi.add_apply, h, h']; split_ifs <;> ring
  | smul r u h => simp only [map_smul, Pi.smul_apply, h, smul_eq_mul]; split_ifs <;> ring
  | b J =>
    by_cases hq0 : q ∈ J
    · obtain ⟨J, hq, rfl⟩ : ∃ J', q ∉ J' ∧ insert q J' = J := ⟨J.erase q, by simp, insert_erase hq0⟩
      rw [der_mon_insert hq, map_zsmul, Pi.smul_apply, coeff_mon, coeff_mon]
      by_cases h : J = K
      · subst h; simp [hq]
      · rw [if_neg h]; split_ifs with h1 h2 <;> try simp
        exact (h (by rw [← erase_insert hq, h2, erase_insert h1])).elim
    · have : J ≠ insert q K := by grind
      simp [der_mon_of_notMem hq0, coeff_mon, this]

lemma coeff_gen_mul_der (q : ι) (u : GrassmannAlgebra R ι) (K : Finset ι) :
    coeff (gen q * der q u) K = if q ∈ K then coeff u K else 0 := by
  induction u using mon_induction with
  | add u u' h h' => simp only [map_add, mul_add, Pi.add_apply, h, h']; split_ifs <;> ring
  | smul r u h => simp only [map_smul, mul_smul_comm, Pi.smul_apply, h, smul_eq_mul]; split_ifs <;> ring
  | b J =>
    by_cases hq0 : q ∈ J
    · obtain ⟨J, hq, rfl⟩ : ∃ J', q ∉ J' ∧ insert q J' = J := ⟨J.erase q, by simp, insert_erase hq0⟩
      rw [der_mon_insert hq, mul_smul_comm, ← mon_insert' hq, coeff_mon]; grind
    · simp only [der_mon_of_notMem hq0, coeff_mon, mul_zero, map_zero, Pi.zero_apply]; grind

noncomputable def ev : {n : ℕ} → (Fin n → ι) → GrassmannAlgebra R ι →ₗ[R] R
  | 0, _ => LinearMap.proj ∅ ∘ₗ coeff.toLinearMap
  | _ + 1, v => ev (Fin.tail v) ∘ₗ der (v 0)
lemma ev_zero (v : Fin 0 → ι) (u : GrassmannAlgebra R ι) : ev v u = coeff u ∅ := rfl
lemma ev_succ {n : ℕ} (v : Fin (n + 1) → ι) (u : GrassmannAlgebra R ι) : ev v u = ev (Fin.tail v) (der (v 0) u) := rfl
lemma ev_cons {n : ℕ} (a : ι) (v : Fin n → ι) (u : GrassmannAlgebra R ι) : ev (Fin.cons a v) u = ev v (der a u) := by simp [ev_succ]

lemma ev_strictMono {n : ℕ} {v : Fin n → ι} (hv : StrictMono v) (u : GrassmannAlgebra R ι) : ev v u = coeff u (univ.image v) := by
  induction n generalizing u with
  | zero => simp [ev_zero]
  | succ n ih =>
    have h : ∀ b ∈ univ.image (Fin.tail v), v 0 < b := by simpa [Fin.tail] using fun i : Fin n => hv i.succ_pos
    rw [ev_succ, ih (v := Fin.tail v) (hv.comp Fin.strictMono_succ), coeff_der, if_neg fun hh => (h _ hh).false,
      eps_of_le fun b hb => (h b hb).le, Int.cast_one, one_mul]
    refine congrArg (coeff u) ?_; ext x; simp [Fin.exists_fin_succ, Fin.tail, eq_comm]
lemma coeff_eq_ev (u : GrassmannAlgebra R ι) (J : Finset ι) : coeff u J = ev (J.orderEmbOfFin rfl) u := by
  rw [ev_strictMono (OrderEmbedding.strictMono _)]; simp

lemma GrassmannDegreeLE.der {r : ℕ} {u : GrassmannAlgebra R ι} (h : GrassmannDegreeLE r u) (q : ι) : GrassmannDegreeLE r (der q u) := fun J hJ => by
  simp [coeff_der, h _ (hJ.trans_le (card_le_card (subset_insert q J)))]
lemma ev_eq_zero {n : ℕ} (v : Fin n → ι) {u : GrassmannAlgebra R ι} (h : ∀ J : Finset ι, J.card = n → coeff u J = 0) : ev v u = 0 := by
  induction n generalizing u with
  | zero => exact h _ rfl
  | succ n ih =>
    rw [ev_succ]; refine ih _ fun J hJ => ?_
    rw [coeff_der]; split_ifs with hq
    · rfl
    · rw [h _ (by simp [hq, hJ]), mul_zero]

lemma tail_succAbove {n : ℕ} (v : Fin (n + 2) → ι) (j : Fin (n + 1)) :
    Fin.tail (v ∘ j.succ.succAbove) = Fin.tail v ∘ j.succAbove := by ext i; simp [Fin.tail]

lemma ev_lin_mul {n : ℕ} (v : Fin (n + 1) → ι) (w : ι → R) (u : GrassmannAlgebra R ι) :
    ev v (lin w * u) = ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * w (v j) * ev (v ∘ j.succAbove) u := by
  induction n generalizing u with
  | zero => simp [ev_succ, ev_zero, der_lin_mul, coeff_mul_empty]
  | succ n ih =>
    rw [ev_succ, der_lin_mul, map_sub, Fin.sum_univ_succ, ih, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp; rfl
    · refine sum_congr rfl fun j _ => ?_
      rw [ev_succ, tail_succAbove]; simp [pow_succ, Fin.tail]

lemma ev_succAbove {n : ℕ} (v : Fin (n + 1) → ι) (j : Fin (n + 1)) (u : GrassmannAlgebra R ι) :
    ev (v ∘ j.succAbove) (der (v j) u) = (-1) ^ (j : ℕ) * ev v u := by
  induction n generalizing u with
  | zero => obtain rfl : j = 0 := by omega
            simp [ev_succ, ev_zero]
  | succ n ih =>
    induction j using Fin.cases with
    | zero => simp; rfl
    | succ j =>
      rw [ev_succ, tail_succAbove, der_swap, map_neg, show v j.succ = Fin.tail v j from rfl, ih, ev_succ v]
      simp [pow_succ]

lemma ev_prod_mul {n : ℕ} (v : Fin n → ι) (w : Fin n → ι → R) (u : GrassmannAlgebra R ι) :
    ev v (ExteriorAlgebra.ιMulti R n w * u) = (Matrix.of fun i j => w i (v j)).det * coeff u ∅ := by
  induction n with
  | zero => simp [ev_zero]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ev_lin_mul, Matrix.det_succ_row_zero, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [ih, ← mul_assoc]; rfl
end ArtinSoluble.T
