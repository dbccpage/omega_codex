import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic

noncomputable section
namespace ArtinSoluble.G.Artin
open Finset MvPolynomial

variable {O B P ι ι' σ : Type} [CommRing O] [CommRing B] [CommRing P] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype σ]

theorem shift_eq (a : Finset ι → B) (t J) : shift a t J = ∑ K, if J ⊆ K then a K * ∏ i ∈ K \ J, t i else 0 := by
  have e : ∀ K ∈ Jᶜ.powerset, (J ∪ K) \ J = K := fun K h => union_sdiff_cancel_left (disjoint_compl_right.mono_right (mem_powerset.1 h))
  rw [← sum_filter]
  exact sum_nbij' (J ∪ ·) (· \ J) (by simp) (by simp [subset_iff]) e (by simp) fun K h => by rw [e K h]

theorem shift_nil (a : Finset ι → B) (t) : shift a t ∅ = ev a t := by simp [shift, ev]

theorem der_prod [Algebra O P] (δ : Derivation O P P) (t : ι → P) (K : Finset ι) :
    δ (∏ i ∈ K, t i) = ∑ i ∈ K, (∏ k ∈ K.erase i, t k) * δ (t i) := by
  induction K using Finset.induction with
  | empty => simp
  | insert a K h ih =>
    rw [prod_insert h, sum_insert h, δ.leibniz, ih, erase_insert h, add_comm, smul_sum]
    refine congrArg₂ _ rfl (sum_congr rfl fun i hi => ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi h).symm, prod_insert (by simp [h]), mul_assoc]; rfl

theorem der_shift [Algebra O P] (δ : Derivation O P P) {a : Finset ι → P} (ha : ∀ J, δ (a J) = 0) (t J) :
    δ (shift a t J) = ∑ i ∈ Jᶜ, shift a t (insert i J) * δ (t i) := by
  simp only [shift_eq, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  by_cases h : J ⊆ K
  · simp [h, insert_subset_iff, ha, der_prod, sdiff_insert, mul_sub, mul_sum, mul_assoc, show Jᶜ ∩ K = K \ J by ext; simp [and_comm]]
  · simp [h, insert_subset_iff]

def gen (a : Finset ι' → O) (π : ι' → ι) (d : ι → ℕ) (J : Finset ι') : MvPolynomial ι O :=
  shift (fun J => C (a J)) (fun k => (d (π k) : MvPolynomial ι O) * X (π k)) J

theorem map_gen (j : O →+* B) (t : ι → B) (a : Finset ι' → O) (π d J) :
    eval₂Hom j t (gen a π d J) = shift (fun J => j (a J)) (fun k => d (π k) * t (π k)) J := by
  simp only [gen, shift, map_sum, map_mul, map_prod, map_natCast, eval₂Hom_C, eval₂Hom_X']

theorem gen_perm {a : Finset ι' → O} {π : ι' → ι} (ρ : Equiv.Perm ι') (hπ : ∀ k, π (ρ k) = π k) (ha : part ρ a = a) (d) (J : Finset ι') :
    gen a π d (J.image ρ) = gen a π d J := by
  rw [gen, gen, shift_eq, shift_eq]
  refine (Fintype.sum_bijective _ (image_injective ρ.injective).bijective_of_finite _ _ fun K => ?_).symm
  simp only [image_subset_image_iff ρ.injective, ← image_sdiff _ _ ρ.injective, prod_image ρ.injective.injOn, hπ,
    show a (K.image ρ) = a K from congrFun ha K]

theorem pderiv_gen_eq_card_mul {a : Finset ι' → O} {π : ι' → ι} {d J q x} (h : ∀ k, π k = q → k ∉ J ∧ gen a π d (insert k J) = x) :
    pderiv q (gen a π d J) = Nat.card {k // π k = q} * (x * d q) := by
  rw [gen, der_shift _ fun _ => pderiv_C, ← sum_subset (s₁ := univ.filter (π · = q)) (fun k hk => mem_compl.2 (h k (mem_filter.1 hk).2).1)
    (fun k _ hk => by simp [show π k ≠ q by simpa using hk]), Nat.card_eq_fintype_card, Fintype.card_subtype, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun k hk => congrArg₂ _ (h k (mem_filter.1 hk).2).2 (by simp [(mem_filter.1 hk).2])

theorem pderiv_gen_id (a : Finset ι → O) (d) {J q} (h : q ∉ J) : pderiv q (gen a id d J) = gen a id d (insert q J) * d q := by
  rw [pderiv_gen_eq_card_mul (x := gen a id d (insert q J)) (by rintro k rfl; exact ⟨h, rfl⟩)]; simp

structure Factors (a' : Finset ι' → O) (π : ι' → ι) (a : σ → Finset ι → O) (d : σ → ι → ℕ) : Prop where
  prod : ∀ t : ι → O, ev a' (fun k => t (π k)) = ∏ s, ev (a s) fun i => d s i * t i
  perm : ∀ k l, π l = π k → ∃ ρ : Equiv.Perm ι', (∀ k, π (ρ k) = π k) ∧ part ρ a' = a' ∧ ρ k = l

namespace Factors
variable [IsDomain O] [CharZero O] {a' : Finset ι' → O} {π : ι' → ι} {a : σ → Finset ι → O} {d : σ → ι → ℕ} (h : Factors a' π a d)
  (j : O →+* B) (t : ι → B)
include h

theorem gen_eq : gen a' π 1 ∅ = ∏ s, gen (a s) id (d s) ∅ := MvPolynomial.funext fun t => by
  simpa only [eval, map_prod, map_gen, shift_nil, Pi.one_apply, Nat.cast_one, one_mul, RingHom.id_apply, id] using h.prod t

theorem map : ev (fun J => j (a' J)) (fun k => t (π k)) = ∏ s, ev (fun J => j (a s J)) fun i => d s i * t i := by
  simpa only [map_prod, map_gen, shift_nil, Pi.one_apply, Nat.cast_one, one_mul, id] using congrArg (eval₂Hom j t) h.gen_eq

theorem pd (k) {J : Finset ι'} (hJ : ∀ z ∈ J, k ≠ z ∧ ∀ l, π l = π z → l = z) :
    pderiv (π k) (gen a' π 1 J) = Nat.card {l // π l = π k} * gen a' π 1 (insert k J) := by
  rw [pderiv_gen_eq_card_mul (x := gen a' π 1 (insert k J)) fun l hl => ⟨fun m => (hJ l m).1 ((hJ l m).2 k hl.symm), ?_⟩]; simp
  obtain ⟨ρ, h1, h2, rfl⟩ := h.perm k l hl
  rw [← gen_perm ρ h1 h2 _ (insert k J), image_insert, image_congr (g := id) fun z m => (hJ z m).2 _ (h1 z), image_id]

variable (u : IsUnit (ev (fun J => j (a' J)) fun k => t (π k)))
include u

theorem deriv (k) : Nat.card {l // π l = π k} * G.slope (fun J => j (a' J)) (fun k => t (π k)) {k} =
    ∑ s, G.slope (fun J => j (a s J)) (fun i => d s i * t i) {π k} * d s (π k) := by
  classical
  have := congrArg (eval₂Hom j t) (h.pd k (J := ∅) (by simp))
  simp only [h.gen_eq, der_prod, pderiv_gen_id _ _ (notMem_empty _), map_sum, map_mul, map_prod, map_natCast, map_gen, shift_nil, Pi.one_apply,
    Nat.cast_one, one_mul, id, insert_empty_eq] at this
  rw [G.slope, mul_left_comm, ← this, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [h.map, ← prod_erase_mul _ _ hs] at u ⊢
  rw [Ring.mul_inverse_rev, mul_assoc, Ring.inverse_mul_cancel_left _ _ (isUnit_of_mul_isUnit_left u), G.slope, mul_assoc]

theorem hub {k z o} (ne : k ≠ z) (hz : Nat.card {l // π l = π z} = 1) (h0 : ∀ s ≠ o, d s (π z) = 0) (h1 : d o (π k) = 1)
    (hm : d o (π z) = Nat.card {l // π l = π k}) : br (G.slope (fun J => j (a' J)) fun k => t (π k)) z k =
      br (G.slope (fun J => j (a o J)) fun i => d o i * t i) (π z) (π k) := by
  classical
  have one : ∀ l, π l = π z → l = z := fun l e => congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 hz).1.elim ⟨l, e⟩ ⟨z, rfl⟩)
  obtain ⟨g, e, dg⟩ : ∃ g, gen a' π 1 ∅ = g * gen (a o) id (d o) ∅ ∧ pderiv (π z) g = 0 :=
    ⟨_, h.gen_eq.trans (prod_erase_mul _ _ (mem_univ o)).symm, (der_prod ..).trans (sum_eq_zero fun s hs => by
      simp [pderiv_gen_id, h0 s (mem_erase.1 hs).1])⟩
  have e1 := h.pd z (J := ∅) (by simp)
  have e2 := h.pd k (J := ∅) (by simp)
  have e3 := h.pd k (J := {z}) (by simpa using ⟨ne, one⟩)
  have m0 : Nat.card {l // π l = π k} ≠ 0 := Nat.card_ne_zero.2 ⟨⟨k, rfl⟩, inferInstance⟩
  generalize Nat.card {l // π l = π k} = m at *
  simp only [e, Derivation.leibniz, dg, pderiv_gen_id _ _ (notMem_empty _), hz, hm, h1, Nat.cast_one, one_mul, mul_one, smul_eq_mul, mul_zero,
    add_zero, insert_empty_eq] at e1 e2
  simp only [← e1, Derivation.leibniz, pderiv_gen_id _ _ (notMem_singleton.2 (mt (one k) ne)), h1, Derivation.map_natCast, smul_eq_mul,
    Nat.cast_one] at e3
  have key : gen a' π 1 ∅ * gen a' π 1 {k, z} - gen a' π 1 {z} * gen a' π 1 {k} = g ^ 2 *
      (gen (a o) id (d o) ∅ * gen (a o) id (d o) {π k, π z} - gen (a o) id (d o) {π z} * gen (a o) id (d o) {π k}) := by
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 m0) ?_
    rw [e, ← e1]
    linear_combination g * gen (a o) id (d o) {π z} * m * e2 - g * gen (a o) id (d o) ∅ * e3
  replace key := congrArg (eval₂Hom j t) key
  replace e := congrArg (eval₂Hom j t) e
  simp only [map_sub, map_mul, map_pow, map_gen, shift_nil, Pi.one_apply, Nat.cast_one, one_mul, id] at key e
  have cl : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {a : Finset ι → B} {t}, IsUnit (ev a t) → ∀ z k,
      ev a t * shift a t {k, z} - shift a t {z} * shift a t {k} = ev a t ^ 2 * br (G.slope a t) z k := fun {_ _ _ a t} u z k => by
    have : ∀ J, shift a t J = ev a t * G.slope a t J := fun J => (Ring.mul_inverse_cancel_left _ _ u).symm
    simp only [this, br, pair_comm k z]; ring
  rw [cl u, cl (isUnit_of_mul_isUnit_right (e ▸ u)), ← mul_assoc, ← mul_pow, ← e] at key
  exact (u.pow 2).mul_left_cancel key

end Factors
end ArtinSoluble.G.Artin
