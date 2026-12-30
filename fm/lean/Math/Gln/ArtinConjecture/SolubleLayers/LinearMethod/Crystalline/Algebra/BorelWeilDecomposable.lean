import Mathlib
namespace ArtinSoluble.L.Crys.BorelWeil₂
open Function Matrix
variable {K H A : Type} [DecidableEq K] [Fintype K] [CommRing A]

def Dec (φ : (K → H) → A) : Prop := ∃ (u : A) (N : Matrix H K A), ∀ x, φ x = u * (N.submatrix x id).det

theorem minor_update (N : Matrix H K A) (s : K → H) (k : K) (j : H) :
    (N.submatrix (update s k j) id).det = cramer (N.submatrix s id)ᵀ (N j) k := by
  rw [cramer_transpose_apply]; congr 1; ext a b
  by_cases h : a = k <;> simp [updateRow_apply, h]

theorem cramer_row (N : Matrix H K A) (s : K → H) (j : H) :
    (N.submatrix s id).det • N j = ∑ t, (N.submatrix (update s t j) id).det • N (s t) := by
  rw [← det_transpose, ← mulVec_cramer]; ext a
  simp only [minor_update]
  simp [mulVec, dotProduct, mul_comm]

variable {φ ψ : (K → H) → A}

theorem Dec.perm (h : Dec φ) (x : K → H) {k l : K} (kl : k ≠ l) : φ (x ∘ Equiv.swap k l) = -φ x := by
  obtain ⟨u, N, h⟩ := h
  have := det_permute (Equiv.swap k l) (N.submatrix x id)
  simp only [submatrix_submatrix, comp_id] at this
  simp [h, this, kl]

theorem Dec.zero (h : Dec φ) {x : K → H} {k l : K} (kl : k ≠ l) (e : x k = x l) : φ x = 0 := by
  obtain ⟨u, N, h⟩ := h
  rw [h, det_zero_of_row_eq kl (by ext; simp [e]), mul_zero]

theorem Dec.plucker (h : Dec φ) (s x : K → H) (k : K) (j : H) :
    φ s * φ (update x k j) = ∑ t, φ (update s t j) * φ (update x k (s t)) := by
  obtain ⟨u, N, h⟩ := h
  have := congrArg (fun v => u * u * cramer (N.submatrix x id)ᵀ v k) (cramer_row N s j)
  simp only [map_smul, map_sum, Finset.sum_apply, Pi.smul_apply, ← minor_update, smul_eq_mul, Finset.mul_sum] at this
  simpa only [h, mul_mul_mul_comm u _ u] using this

theorem Dec.klein (h : Dec φ) (s : K → H) {k l : K} (kl : k ≠ l) (j q : H) :
    φ s * φ (update (update s l q) k j) =
      φ (update s k j) * φ (update s l q) + φ (update s l j) * φ (update (update s l q) k (s l)) := by
  rw [h.plucker, Fintype.sum_eq_add k l kl, update_comm kl.symm, update_eq_self]
  rintro t ⟨a, b⟩
  rw [h.zero (x := update (update s l q) k (s t)) a (by simp [a, b]), mul_zero]

theorem Dec.chart (h : Dec φ) (s x : K → H) :
    φ s ^ Fintype.card K * φ x = (of fun l t => φ (update s t (x l))).det * φ s := by
  obtain ⟨u, N, h⟩ := h
  have : φ s • N.submatrix x id = (of fun l t => φ (update s t (x l))) * N.submatrix s id := by
    ext l a
    simpa [h, mul_apply, Finset.mul_sum, mul_assoc] using congrArg (fun v => u * v a) (cramer_row N s (x l))
  have := congrArg det this
  rw [det_smul, det_mul] at this
  rw [h x]; nth_rw 2 [h s]; linear_combination u * this

theorem Dec.ext (h : Dec φ) (h' : Dec ψ) (s : K → H) (hu : IsUnit (φ s)) (e : φ s = ψ s)
    (e' : ∀ k j, (∀ t, s t ≠ j) → φ (update s k j) = ψ (update s k j)) (x : K → H) : φ x = ψ x := by
  have : ∀ k j, φ (update s k j) = ψ (update s k j) := fun k j => by
    by_cases c : ∀ t, s t ≠ j
    · exact e' k j c
    push Not at c; obtain ⟨t, rfl⟩ := c
    by_cases c : t = k
    · simpa [c]
    rw [h.zero c (by simp [c]), h'.zero c (by simp [c])]
  apply (hu.pow (Fintype.card K)).mul_left_cancel
  rw [h.chart, e, h'.chart]; simp only [this]

variable {𝔪 I : Ideal A} (le : I ≤ 𝔪) (hI : ∀ a ∈ 𝔪, ∀ e ∈ I, a * e = 0)
include le hI

theorem mul_jet {p p' p0 q q' q0 : A} (hp : p - p0 ∈ 𝔪) (hq : q - q0 ∈ 𝔪) (ep : p' - p ∈ I) (eq : q' - q ∈ I) :
    p' * q' = p * q + (p' - p) * q0 + p0 * (q' - q) := by
  linear_combination hI _ hp _ eq + hI _ hq _ ep + hI _ (le ep) _ eq

omit [Fintype K] in
theorem prod_jet (p p0 e : K → A) (hp : ∀ k, p k - p0 k ∈ 𝔪) (he : ∀ k, e k ∈ I) (S : Finset K) :
    ∏ k ∈ S, (p k + e k) - ∏ k ∈ S, p k = ∑ k ∈ S, e k * ∏ l ∈ S.erase k, p0 l := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have h1 : ∏ k ∈ S, p k - ∏ k ∈ S, p0 k ∈ 𝔪 := by
      simp only [← Ideal.Quotient.eq] at hp ⊢; simp [hp]
    have h2 : ∑ k ∈ S, e k * ∏ l ∈ (insert a S).erase k, p0 l = p0 a * ∑ k ∈ S, e k * ∏ l ∈ S.erase k, p0 l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hk), Finset.prod_insert (by simp [ha])]; ring
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha, h2,
      mul_jet le hI (p' := p a + e a) (q' := ∏ k ∈ S, (p k + e k)) (hp a) h1 (by simpa using he a)
        (ih ▸ I.sum_mem fun k _ => I.mul_mem_right _ (he k)), ih]
    ring

theorem det_jet (P E : Matrix K K A) (d : K → A) (hP : ∀ k l, P k l - diagonal d k l ∈ 𝔪) (hE : ∀ k l, E k l ∈ I) :
    P.det - ∏ k, d k ∈ 𝔪 ∧ (P + E).det - P.det = ∑ k, E k k * ∏ l ∈ Finset.univ.erase k, d l := by
  constructor
  · rw [← det_diagonal, ← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]; congr 1; ext k l
    exact Ideal.Quotient.eq.2 (hP k l)
  have h := fun σ : Equiv.Perm K => prod_jet le hI _ _ _ (fun k => hP (σ k) k) (fun k => hE (σ k) k) Finset.univ
  simp only [det_apply', ← Finset.sum_sub_distrib, ← mul_sub, Matrix.add_apply, h]
  rw [Fintype.sum_eq_single 1]
  · simp
  intro σ hσ
  rw [Finset.sum_eq_zero, mul_zero]
  intro k _
  obtain ⟨l, hl, lk⟩ := Finset.exists_mem_ne (Equiv.Perm.one_lt_card_support_of_ne_one hσ) k
  rw [Finset.prod_eq_zero (i := l) (by simp [lk]) (by exact diagonal_apply_ne _ (by simpa using hl)), mul_zero]

theorem mul_det_jet {u c : A} (hu : u - 1 ∈ 𝔪) (hc : c ∈ I) (P E : Matrix K K A) (d : K → A)
    (hP : ∀ k l, P k l - diagonal d k l ∈ 𝔪) (hE : ∀ k l, E k l ∈ I) :
    (u + c) * (P + E).det = u * P.det + c * ∏ k, d k + ∑ k, E k k * ∏ l ∈ Finset.univ.erase k, d l := by
  obtain ⟨a, b⟩ := det_jet le hI P E d hP hE
  rw [mul_jet le hI (p' := u + c) (q' := (P + E).det) hu a (by simpa) (b ▸ I.sum_mem fun k _ => I.mul_mem_right _ (hE k k)), b]
  ring

end ArtinSoluble.L.Crys.BorelWeil₂
