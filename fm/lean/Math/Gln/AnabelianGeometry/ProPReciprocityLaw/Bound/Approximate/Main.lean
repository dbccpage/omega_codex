import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Gelfond

set_option autoImplicit false

open Filter MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound

namespace Approximate

variable {p n : ℕ} [Fact p.Prime] {x : Fin n → ℂ_[p]} {J : Finset (Fin n)} {i : Fin n} {b : ℕ}

theorem isFree_insert {s ρ : ℕ} (hi : i ∉ J)
    (h : IsFree (fun o : Option J => o.elim (x i) fun a => x a) s ρ) :
    IsFree (fun a : (insert i J : Finset (Fin n)) => x a) s ρ := by
  convert isFree_comp h (Finset.subtypeInsertEquivOption hi).injective using 1
  rw [← Equiv.comp_symm_eq]
  ext (_ | a) <;> rfl

theorem frequently_isFree_pow {σ : Type} {t : σ → ℂ_[p]} {K : ℕ} (hK : K ≠ 0)
    (h : ∃ᶠ s in atTop, IsFree t s (s ^ b)) :
    ∃ᶠ m in atTop, IsFree t (m ^ K) ((m ^ K) ^ (2 * b)) := by
  refine frequently_atTop.2 fun M => ?_
  obtain ⟨s, hs, h⟩ := frequently_atTop.1 h ((M + 2) ^ K)
  have hM := (Nat.le_nthRoot_iff hK).2 hs
  refine ⟨K.nthRoot s, by omega, isFree_mono h ((Nat.le_nthRoot_iff hK).1 le_rfl) ?_⟩
  rw [pow_mul, pow_right_comm _ K]
  exact Nat.pow_le_pow_left ((Nat.lt_pow_nthRoot_add_one hK s).le.trans
    (Nat.pow_le_pow_left (by nlinarith [show 2 ≤ K.nthRoot s by omega]) K)) b

theorem exists_term (hx : ∀ a, ‖x a‖ ≤ 1) (hJ : ∃ᶠ s in atTop, IsFree (fun a : J => x a) s (s ^ b))
    (hmax : ∀ i ∉ J, ∀ B : ℕ, ∀ᶠ m in atTop,
      ¬IsFree (fun o : Option J => o.elim (x i) fun a => x a) m (m ^ B)) (j : ℕ) :
    ∃ s w : ℕ, j < s ∧ (∀ C ≤ j, w ^ C ≤ s) ∧ IsFree (fun a : J => x a) s (s ^ (2 * b)) ∧
      ∀ i, ∃ y Q, (i ∈ J → y = x i) ∧ y ∈ closure (Subfield.closure (Set.range x) : Set ℂ_[p]) ∧
        ‖y - x i‖ ≤ ((p : ℝ) ^ s ^ j)⁻¹ ∧ SizeLE w Q ∧ evalAt (fun a : J => x a) y Q = 0 ∧
        ((p : ℝ) ^ s ^ (2 * b))⁻¹ ≤ ‖evalAt (fun a : J => x a) y (pderiv none Q)‖ := by
  obtain ⟨K, hK⟩ : ∃ K, 3 * j + 7 ≤ K := ⟨_, le_rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, K * (2 * b) + K * j < E := exists_gt _
  obtain ⟨m, hfree, hm, hnot⟩ := ((frequently_isFree_pow (K := K) (by omega) hJ).and_eventually
    ((eventually_ge_atTop (4 * Fintype.card J + 12 + j)).and (eventually_all.2 fun i =>
      eventually_imp_distrib_left.2 fun hi => hmax i hi (E + 2)))).exists
  have hpow : ∀ {u v : ℕ}, u ≤ v → m ^ u ≤ m ^ v := Nat.pow_le_pow_right (by omega)
  have hmem : ∀ a, x a ∈ Subfield.closure (Set.range x) := fun a => Subfield.subset_closure ⟨a, rfl⟩
  refine ⟨m ^ K, m ^ 3, lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) m),
    fun C hC => by rw [← pow_mul]; exact hpow (by omega), hfree, fun i => ?_⟩
  by_cases hi : i ∈ J
  · exact ⟨x i, X none - X (some ⟨i, hi⟩), fun _ => rfl, subset_closure (hmem i), by simp,
      sizeLE_mono (sizeLE_sub (sizeLE_X _) (sizeLE_X _))
        (le_trans (by omega) (Nat.le_self_pow (by omega) m)), by simp,
      inv_prime_pow_le_one.trans (by simp)⟩
  have hρ : (m ^ K) ^ (2 * b) < m ^ E := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨y, Q, hnear, hsize, hroot, hderiv⟩ := exists_simple_root (fun a : J => hx a)
    (isFree_mono hfree (hpow (by omega)) le_rfl) (by omega) hρ.le (hnot i hi)
  refine ⟨y, Q, fun h => absurd h hi, ?_,
    hnear.trans (inv_prime_pow_le (by rw [← pow_mul]; exact hpow (by omega))), hsize, hroot, hderiv⟩
  exact mem_closure_of_norm_sub_lt (fun a : J => hx a) (fun a => hmem a)
    (norm_le_one_of_norm_sub_le (hx i) (hnear.trans inv_prime_pow_le_one)) (hmem i) hroot
    (hnear.trans_lt ((inv_prime_pow_lt hρ).trans_le hderiv))

end Approximate

open Approximate in
theorem existsApproximation : ExistsApproximation := by
  intro p n _ x i hx htr
  obtain ⟨J, hiJ, ⟨b, hJ⟩, hmax⟩ := Finite.exists_le_maximal (a := insert i ∅)
    (p := fun J : Finset (Fin n) => ∃ b : ℕ, ∃ᶠ s in atTop, IsFree (fun a : J => x a) s (s ^ b))
    ⟨17, (frequently_isFree _ (hx i) htr).mono fun _ => isFree_insert (Finset.notMem_empty i)⟩
  have hi : i ∈ J := hiJ (Finset.mem_insert_self i ∅)
  choose s w hs hw hfree y Q hfix hmem hnear hsize hroot hderiv using
    exists_term hx hJ fun a ha B => not_frequently.1 fun h =>
      ha (hmax ⟨B, h.mono fun _ => isFree_insert ha⟩ (J.subset_insert a) (J.mem_insert_self a))
  have hle := Ultrafilter.of_le (atTop : Filter ℕ)
  have hpos : ∀ j, 0 < s j := fun j => j.zero_le.trans_lt (hs j)
  exact ⟨{
    filter := .of atTop, scale := s, free := J, exponent := 2 * b, point := y, equation := Q
    size := w
    le_atTop := hle
    tendsto_scale := tendsto_atTop_mono (fun j => (hs j).le) hle
    size_pow_le := fun C => hle ((eventually_ge_atTop C).mono fun j => hw j C)
    free_nonempty := ⟨i, hi⟩
    isFree := .of_forall hfree
    point_of_mem_free := hfix
    point_mem_closure := hmem
    norm_sub_lt_one := fun j a => by
      simpa using (hnear j a).trans_lt (inv_prime_pow_lt (pow_pos (hpos j) j))
    norm_sub_le := fun C => hle ((eventually_ge_atTop C).mono fun j hj a =>
      (hnear j a).trans (inv_prime_pow_le (Nat.pow_le_pow_right (hpos j) hj)))
    sizeLE_equation := .of_forall hsize
    aeval_equation := .of_forall hroot
    le_norm_pderiv := .of_forall hderiv }, hi⟩

end MainClauses.AnabelianReciprocity.ProP.Bound
