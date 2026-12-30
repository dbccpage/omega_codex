import Mathlib
section
open Finset
namespace DiagonalCurves.StickelbergerGaussSum

variable {p : ℕ} [hpf : Fact p.Prime]

theorem sum_le_one {ι : Type*} (s : Finset ι) (g : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ s, g i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

theorem add_lt {a b : PadicAlgCl p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

theorem add_le {a b : PadicAlgCl p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)

theorem sum_lt_one {ι : Type*} (s : Finset ι) (g : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖g i‖ < 1) :
    ‖∑ i ∈ s, g i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact add_lt (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]

theorem one_sub_pow_le {μ : PadicAlgCl p} (h : ‖μ‖ ≤ 1) (i : ℕ) : ‖1 - μ ^ i‖ ≤ ‖1 - μ‖ := by
  rw [← mul_neg_geom_sum, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (sum_le_one _ _ fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h)

theorem norm_root {μ : PadicAlgCl p} {n : ℕ} (hn : n ≠ 0) (h : μ ^ n = 1) : ‖μ‖ = 1 := by
  have : ‖μ‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 this

theorem pi_pow {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  have hp := hpf.out
  have h1 : ‖ζ‖ ≤ 1 := (norm_root hp.ne_zero hζ.pow_eq_one).le
  have hs : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hζ' : IsPrimitiveRoot ζ (p - 1 + 1) := by rwa [hs]
  have e := hζ'.prod_one_sub_pow_eq_order
  have hc : ((p - 1 : ℕ) : PadicAlgCl p) + 1 = p := by exact_mod_cast hs
  rw [hc] at e
  have hk : ∀ k ∈ range (p - 1), ‖1 - ζ ^ (k + 1)‖ = ‖1 - ζ‖ := by
    intro k hk
    have hk' := mem_range.1 hk
    refine le_antisymm (one_sub_pow_le h1 _) ?_
    have hcop : (k + 1).Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hμ := hζ.pow_of_coprime (k + 1) hcop
    haveI : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨i, _, hi⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have := one_sub_pow_le (μ := ζ ^ (k + 1)) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1) i
    rwa [hi] at this
  rw [← norm_p, ← e, norm_prod, prod_congr rfl hk, prod_const, card_range, norm_sub_rev]

theorem pi_lt {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ < 1 := by
  have hp := hpf.out
  have e := pi_pow hζ
  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  rw [← e] at this
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by have := hp.two_le; omega)).1 this

theorem one_add_pow {π : PadicAlgCl p} (h : ‖π‖ ≤ 1) (t : ℕ) :
    ∃ c : PadicAlgCl p, ‖c‖ ≤ 1 ∧ (1 + π) ^ t = 1 + t * π + π ^ 2 * c := by
  induction t with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨t + c + π * c, add_le (add_le (IsUltrametricDist.norm_natCast_le_one _ t) hc) ?_, ?_⟩
    · rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) hc
    · rw [pow_succ, e]; push_cast; ring

variable {k : Type} [Field k] [Fintype k]

theorem chi_eq (φ : MulChar k (PadicAlgCl p)) {x : k} (hx : x ≠ 0) : ‖φ x‖ = 1 := by
  have h : φ x ^ (Fintype.card k - 1) = 1 := by
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, map_one]
  have := Fintype.one_lt_card (α := k)
  exact norm_root (by omega) h

theorem chi_le (φ : MulChar k (PadicAlgCl p)) (x : k) : ‖φ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp [MulChar.map_zero]
  · exact (chi_eq φ hx).le

theorem jac_le (χ φ : MulChar k (PadicAlgCl p)) : ‖jacobiSum χ φ‖ ≤ 1 :=
  sum_le_one _ _ fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (chi_le _ _) (norm_nonneg _) (chi_le _ _)

theorem G_sub (χ φ : MulChar k (PadicAlgCl p)) (h : χ * φ ≠ 1) (ψ : AddChar k (PadicAlgCl p)) :
    ‖gaussSum χ ψ‖ * ‖gaussSum φ ψ‖ ≤ ‖gaussSum (χ * φ) ψ‖ := by
  rw [← norm_mul, ← jacobiSum_mul_nontrivial h ψ, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (jac_le _ _)

theorem G_prod (χ χ' : MulChar k (PadicAlgCl p)) (h : χ ≠ 1) (h' : χ * χ' = 1) {ψ : AddChar k (PadicAlgCl p)}
    (hψ : ψ.IsPrimitive) {f : ℕ} (hc : Fintype.card k = p ^ f) :
    ‖gaussSum χ ψ‖ * ‖gaussSum χ' ψ‖ = ((p : ℝ)⁻¹) ^ f := by
  have e1 := gaussSum_mul_gaussSum_eq_card h hψ
  have hi : χ⁻¹ = χ' := inv_eq_of_mul_eq_one_right h'
  rw [hi] at e1
  rw [← mul_gaussSum_inv_eq_gaussSum χ' ψ, norm_mul, chi_eq χ' (by simp), one_mul, ← norm_mul, e1, hc]
  push_cast
  rw [norm_pow, norm_p]

variable [Algebra (ZMod p) k]

noncomputable def psi {ζ : PadicAlgCl p} (hζ : ζ ^ p = 1) : AddChar k (PadicAlgCl p) :=
  haveI : NeZero p := ⟨hpf.out.ne_zero⟩
  (AddChar.zmodChar p hζ).compAddMonoidHom (Algebra.trace (ZMod p) k).toAddMonoidHom

theorem psi_apply {ζ : PadicAlgCl p} (hζ : ζ ^ p = 1) (x : k) :
    psi hζ x = ζ ^ (Algebra.trace (ZMod p) k x).val := by
  haveI : NeZero p := ⟨hpf.out.ne_zero⟩
  simp [psi, AddChar.zmodChar_apply]

theorem psi_prim {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ p) :
    (psi hζ.pow_eq_one : AddChar k (PadicAlgCl p)).IsPrimitive := by
  haveI : NeZero p := ⟨hpf.out.ne_zero⟩
  refine AddChar.IsPrimitive.of_ne_one fun h1 => ?_
  have htr := (traceForm_nondegenerate (ZMod p) k).1 1
  simp_rw [Algebra.traceForm_apply, one_mul] at htr
  refine one_ne_zero (htr fun b => ?_)
  have h2 : ζ ^ (Algebra.trace (ZMod p) k b).val = 1 := by
    rw [← psi_apply hζ.pow_eq_one, h1, AddChar.one_apply]
  have h3 := (hζ.pow_eq_one_iff_dvd _).1 h2
  exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h3 (ZMod.val_lt _))

theorem psi_norm {ζ : PadicAlgCl p} (hζ : ζ ^ p = 1) (x : k) :
    (psi hζ x) = psi hζ (x ^ p) := by
  have e := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at e
  rw [psi_apply, psi_apply, e]

theorem G_frob {ζ : PadicAlgCl p} (hζ : ζ ^ p = 1) (φ : MulChar k (PadicAlgCl p)) :
    gaussSum (φ ^ p) (psi hζ) = gaussSum φ (psi hζ) := by
  have hp := hpf.out
  unfold gaussSum
  have he : ∀ x, (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) x = x ^ p := fun x => by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  rw [← Equiv.sum_comp (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k).toEquiv (fun x => φ x * psi hζ x)]
  refine sum_congr rfl fun x _ => ?_
  simp only [AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe, he]
  rw [map_pow, MulChar.pow_apply' _ hp.ne_zero, ← psi_norm]

end DiagonalCurves.StickelbergerGaussSum
end
section
open Finset
namespace DiagonalCurves.StickelbergerGaussSum

variable {p : ℕ} [hpf : Fact p.Prime] {k : Type} [Field k] [Fintype k]

theorem add_all {ω : MulChar k (PadicAlgCl p)}
    (hadd : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → ‖ω (x + y) - ω x - ω y‖ < 1)
    (hneg : ‖ω (-1) + 1‖ < 1) (x y : k) : ‖ω (x + y) - ω x - ω y‖ < 1 := by
  by_cases hx : x = 0
  · subst hx; simp [MulChar.map_zero]
  by_cases hy : y = 0
  · subst hy; simp [MulChar.map_zero]
  by_cases hxy : x + y = 0
  · have hy' : y = -1 * x := by linear_combination hxy
    have e : ω (x + y) - ω x - ω y = -(ω x * (ω (-1) + 1)) := by
      rw [hxy, MulChar.map_zero, hy', map_mul]; ring
    rw [e, norm_neg, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (chi_le _ _) (norm_nonneg _) hneg
  · exact hadd x y hx hy hxy

theorem nat_cong {ω : MulChar k (PadicAlgCl p)} (h : ∀ x y, ‖ω (x + y) - ω x - ω y‖ < 1) (n : ℕ) :
    ‖ω (n : k) - n‖ < 1 := by
  induction n with
  | zero => simp [MulChar.map_zero]
  | succ n ih =>
    have := add_lt (h n 1) ih
    convert this using 2
    push_cast
    rw [map_one]
    ring

theorem sum_cong {ω : MulChar k (PadicAlgCl p)} (h : ∀ x y, ‖ω (x + y) - ω x - ω y‖ < 1) {ι : Type*}
    (s : Finset ι) (y : ι → k) : ‖ω (∑ i ∈ s, y i) - ∑ i ∈ s, ω (y i)‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MulChar.map_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have := add_lt (h (y a) (∑ i ∈ s, y i)) ih
    convert this using 2
    ring

theorem sum_val {ω : MulChar k (PadicAlgCl p)} {f : ℕ} (hf : 0 < f) (hc : Fintype.card k = p ^ f)
    (ho : orderOf ω = p ^ f - 1) :
    ∑ x, ω⁻¹ x * ∑ i ∈ range f, ω x ^ p ^ i = ((p ^ f - 1 : ℕ) : PadicAlgCl p) := by
  classical
  have hp := hpf.out
  have e : ∀ i x, ω⁻¹ x * ω x ^ p ^ i = (ω⁻¹ * ω ^ p ^ i) x := fun i x => by
    rw [MulChar.mul_apply, MulChar.pow_apply' _ (pow_ne_zero _ hp.ne_zero)]
  simp_rw [mul_sum, e]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 hf)]
  · simp only [pow_zero, pow_one, inv_mul_cancel]
    rw [MulChar.sum_one_eq_card_units, Fintype.card_units, hc]
  · intro i hi h0
    have hi' := mem_range.1 hi
    refine MulChar.sum_eq_zero_of_ne_one fun h1 => ?_
    have h2 : ω ^ (p ^ i - 1) * ω = 1 * ω := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), one_mul]
      exact (inv_mul_eq_one.1 h1).symm
    have h3 := orderOf_dvd_of_pow_eq_one (mul_right_cancel h2)
    rw [ho] at h3
    have h4 : 1 < p ^ i := Nat.one_lt_pow h0 hp.one_lt
    have h5 : p ^ i < p ^ f := Nat.pow_lt_pow_right hp.one_lt hi'
    have := Nat.le_of_dvd (by omega) h3
    omega

variable [Algebra (ZMod p) k]

theorem tr_cong {ω : MulChar k (PadicAlgCl p)} (h : ∀ x y, ‖ω (x + y) - ω x - ω y‖ < 1) {f : ℕ}
    (hfr : Module.finrank (ZMod p) k = f) (x : k) :
    ‖(((Algebra.trace (ZMod p) k x).val : ℕ) : PadicAlgCl p) - ∑ i ∈ range f, ω x ^ p ^ i‖ < 1 := by
  have e : (((Algebra.trace (ZMod p) k x).val : ℕ) : k) = ∑ i ∈ range f, x ^ p ^ i := by
    have := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) k x
    rw [Nat.card_zmod, hfr] at this
    rw [← this, ← map_natCast (algebraMap (ZMod p) k), ZMod.natCast_zmod_val]
  have h1 := nat_cong h (Algebra.trace (ZMod p) k x).val
  have h2 := sum_cong h (range f) (fun i => x ^ p ^ i)
  rw [e] at h1
  have := add_lt (a := -(ω (∑ i ∈ range f, x ^ p ^ i) - (((Algebra.trace (ZMod p) k x).val : ℕ) : PadicAlgCl p)))
    (by rwa [norm_neg]) h2
  convert this using 2
  simp only [map_pow]
  ring

theorem G_one {ω : MulChar k (PadicAlgCl p)} (h : ∀ x y, ‖ω (x + y) - ω x - ω y‖ < 1) {f : ℕ} (hf : 0 < f)
    (hc : Fintype.card k = p ^ f) (hfr : Module.finrank (ZMod p) k = f) (ho : orderOf ω = p ^ f - 1)
    (hm : 1 < p ^ f - 1) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ p) :
    ‖ζ - 1‖ ≤ ‖gaussSum ω⁻¹ (psi hζ.pow_eq_one)‖ := by
  have hp := hpf.out
  have hπ := pi_lt hζ
  choose c hc1 hc2 using one_add_pow (p := p) hπ.le
  set t : k → ℕ := fun x => (Algebra.trace (ZMod p) k x).val with ht
  have hne : ω⁻¹ ≠ 1 := fun h1 => by
    have : ω = 1 := inv_eq_one.1 h1
    rw [this, orderOf_one] at ho
    omega
  have h0 := MulChar.sum_eq_zero_of_ne_one hne
  set S := ∑ x, ω⁻¹ x * (t x : PadicAlgCl p) with hS
  set E := ∑ x, ω⁻¹ x * c (t x) with hE
  have hg : gaussSum ω⁻¹ (psi hζ.pow_eq_one) = (ζ - 1) * (S + (ζ - 1) * E) := by
    have e1 : ∀ x, ω⁻¹ x * psi hζ.pow_eq_one x =
        ω⁻¹ x + (ζ - 1) * (ω⁻¹ x * (t x : PadicAlgCl p)) + (ζ - 1) ^ 2 * (ω⁻¹ x * c (t x)) := fun x => by
      have e2 := hc2 (t x)
      rw [show 1 + (ζ - 1) = ζ by ring] at e2
      rw [psi_apply]
      show ω⁻¹ x * ζ ^ t x = _
      rw [e2]
      ring
    unfold gaussSum
    simp_rw [e1]
    rw [sum_add_distrib, sum_add_distrib, h0, ← mul_sum, ← mul_sum, ← hS, ← hE]
    ring
  have hE1 : ‖E‖ ≤ 1 := sum_le_one _ _ fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (chi_le _ _) (norm_nonneg _) (hc1 _)
  have hpow : ‖(p : PadicAlgCl p) ^ f‖ < 1 := by
    rw [norm_pow, norm_p]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) hf.ne'
  have hu : ‖S + (ζ - 1) * E + 1‖ < 1 := by
    have hT := sum_val hf hc ho
    have d : S + (ζ - 1) * E + 1 = (∑ x, ω⁻¹ x * ((t x : PadicAlgCl p) - ∑ i ∈ range f, ω x ^ p ^ i)) +
        ((p : PadicAlgCl p) ^ f + (ζ - 1) * E) := by
      have e3 : ((p ^ f - 1 : ℕ) : PadicAlgCl p) + 1 = (p : PadicAlgCl p) ^ f := by
        exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
      simp_rw [mul_sub]
      rw [sum_sub_distrib, hT, ← hS, ← e3]
      ring
    rw [d]
    refine add_lt (sum_lt_one _ _ fun x _ => ?_) (add_lt hpow ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (chi_le _ _) (norm_nonneg _) (tr_cong h hfr x)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hπ hE1
  have hw : 1 ≤ ‖S + (ζ - 1) * E‖ := by
    have h1 := IsUltrametricDist.norm_add_le_max (S + (ζ - 1) * E + 1) (-(S + (ζ - 1) * E))
    rw [show S + (ζ - 1) * E + 1 + -(S + (ζ - 1) * E) = 1 by ring, norm_one, norm_neg] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · linarith
    · exact h2
  rw [hg, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) hw

end DiagonalCurves.StickelbergerGaussSum
end
section
namespace DiagonalCurves.StickelbergerGaussSum

def T (p f n : ℕ) : ℕ := ∑ s ∈ Finset.range f, (p ^ s * n) % (p ^ f - 1)

theorem mod_add_mod_eq_of_add_mod_eq_zero {a b m : ℕ} (h : (a + b) % m = 0) (ha : a % m ≠ 0) : a % m + b % m = m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mod_zero] at h ha; omega)
  have h1 := Nat.mod_lt a hm
  have h2 := Nat.mod_lt b hm
  have h3 : (a % m + b % m) % m = 0 := by rw [← Nat.add_mod]; exact h
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
  rcases c with _ | _ | c
  · omega
  · omega
  · nlinarith

theorem cop {p : ℕ} (hp : p.Prime) (s : ℕ) {f : ℕ} (hf : 0 < f) : Nat.Coprime (p ^ s) (p ^ f - 1) := by
  refine Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_)
  have h1 : p ∣ p ^ f := dvd_pow_self p hf.ne'
  have h2 := Nat.dvd_sub h1 h
  have h3 : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
  rw [show p ^ f - (p ^ f - 1) = 1 by omega] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

theorem ndv {p : ℕ} (hp : p.Prime) {f : ℕ} (hf : 0 < f) {n : ℕ} (hn : ¬ (p ^ f - 1) ∣ n) (s : ℕ) :
    (p ^ s * n) % (p ^ f - 1) ≠ 0 := fun h =>
  hn ((Nat.Coprime.dvd_mul_left (cop hp s hf).symm).1 (Nat.dvd_of_mod_eq_zero h))

theorem T_mod (p f n : ℕ) : T p f (n % (p ^ f - 1)) = T p f n := by
  simp [T, Nat.mul_mod]

theorem T_pmul {p : ℕ} (hp : 0 < p) (f n : ℕ) : T p f (p * n) = T p f n := by
  have e : ∀ s, p ^ s * (p * n) = p ^ (s + 1) * n := fun s => by ring
  simp only [T, e]
  have h1 := Finset.sum_range_succ' (fun s => (p ^ s * n) % (p ^ f - 1)) f
  have h2 := Finset.sum_range_succ (fun s => (p ^ s * n) % (p ^ f - 1)) f
  have h3 : (p ^ f * n) % (p ^ f - 1) = (p ^ 0 * n) % (p ^ f - 1) := by
    rw [pow_zero]; exact (Nat.modEq_sub (Nat.one_le_pow _ _ hp)).mul_right n
  omega

theorem rot {p f s n : ℕ} (hp : 0 < p) (hs : s < f) (hn : n < p ^ f - 1) :
    (p ^ s * n) % (p ^ f - 1) = p ^ s * (n % p ^ (f - s)) + n / p ^ (f - s) := by
  have hPD : p ^ s * p ^ (f - s) = p ^ f := by rw [← pow_add]; congr 1; omega
  have hP : 0 < p ^ s := pow_pos hp _
  have hD : 0 < p ^ (f - s) := pow_pos hp _
  have e := Nat.div_add_mod n (p ^ (f - s))
  have hq : p ^ f - 1 + 1 = p ^ f := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp)
  generalize p ^ s = P at *
  generalize p ^ (f - s) = D at *
  generalize p ^ f - 1 = m at *
  have hm : m + 1 = P * D := hq.trans hPD.symm
  have hl : n % D < D := Nat.mod_lt _ hD
  generalize n % D = l at *
  generalize n / D = h at *
  have hh : h < P := by
    by_contra H
    have : D * P ≤ D * h := Nat.mul_le_mul_left _ (not_lt.1 H)
    nlinarith
  have key : P * n = m * h + (h + P * l) := by
    calc P * n = P * (D * h + l) := by rw [e]
      _ = (P * D) * h + P * l := by ring
      _ = (m + 1) * h + P * l := by rw [hm]
      _ = m * h + (h + P * l) := by ring
  have lt : h + P * l < m := by
    by_contra H
    have a1 : h + 1 ≤ P := hh
    have a2 : l + 1 ≤ D := hl
    nlinarith [Nat.mul_le_mul_left P a2, Nat.mul_le_mul_left D a1]
  rw [key, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.add_comm]

end DiagonalCurves.StickelbergerGaussSum
end
section
namespace DiagonalCurves.StickelbergerGaussSum

theorem succ_parts {b D : ℕ} (h : ¬ D ∣ b + 1) : (b + 1) % D = b % D + 1 ∧ (b + 1) / D = b / D := by
  have hd := Nat.succ_div_of_not_dvd h
  have e1 := Nat.div_add_mod (b + 1) D
  have e2 := Nat.div_add_mod b D
  rw [hd] at e1
  generalize D * (b / D) = X at *
  exact ⟨by omega, hd⟩

theorem T_step {p f b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hn : b + 1 < p ^ f - 1) (hnd : ¬ p ∣ b + 1) :
    T p f (b + 1) = T p f b + T p f 1 := by
  unfold T
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  rw [rot hp.pos hs' hn, rot hp.pos hs' (by omega : b < _), rot hp.pos hs' (by omega : 1 < _)]
  have hD : p ∣ p ^ (f - s) := dvd_pow_self p (by omega)
  obtain ⟨h1, h2⟩ := succ_parts (D := p ^ (f - s)) (fun h => hnd (hD.trans h))
  have hD2 : 1 < p ^ (f - s) := Nat.one_lt_pow (by omega) hp.one_lt
  rw [h1, h2, Nat.mod_eq_of_lt hD2, Nat.div_eq_of_lt hD2]
  ring

theorem T_compl {p f n : ℕ} (hp : p.Prime) (hf : 0 < f) (h0 : 0 < n) (hn : n < p ^ f - 1) :
    T p f n + T p f (p ^ f - 1 - n) = f * (p ^ f - 1) := by
  unfold T
  rw [← Finset.sum_add_distrib]
  have : ∀ s ∈ Finset.range f, (p ^ s * n) % (p ^ f - 1) + (p ^ s * (p ^ f - 1 - n)) % (p ^ f - 1) = p ^ f - 1 := by
    intro s _
    refine mod_add_mod_eq_of_add_mod_eq_zero ?_ (ndv hp hf (fun h => by have := Nat.le_of_dvd h0 h; omega) s)
    rw [← Nat.mul_add, Nat.add_sub_cancel' hn.le, Nat.mul_mod_left]
  rw [Finset.sum_congr rfl this]
  simp

theorem geom (p : ℕ) (hp : 0 < p) (f : ℕ) : (∑ s ∈ Finset.range f, p ^ s) * (p - 1) + 1 = p ^ f := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ, add_right_comm, ih]
    simp only [Nat.add_sub_cancel]
    ring

theorem T_one {p f : ℕ} (hp : p.Prime) (hm : 1 < p ^ f - 1) : T p f 1 * (p - 1) = p ^ f - 1 := by
  have : T p f 1 = ∑ s ∈ Finset.range f, p ^ s := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    have hD2 : 1 < p ^ (f - s) := Nat.one_lt_pow (by omega) hp.one_lt
    rw [rot hp.pos hs' hm, Nat.mod_eq_of_lt hD2, Nat.div_eq_of_lt hD2]
    simp
  rw [this]
  have := geom p hp.pos f
  omega

theorem pow_T_le_of_pow_T_one_le {p f : ℕ} (hp : p.Prime) {v : ℕ → ℝ} {P : ℝ} (hP : 0 < P) (hv0 : ∀ n, 0 ≤ v n)
    (hsub : ∀ a b, ¬ (p ^ f - 1) ∣ a → ¬ (p ^ f - 1) ∣ b → ¬ (p ^ f - 1) ∣ a + b → v a * v b ≤ v (a + b))
    (hfrob : ∀ n, v (p * n) = v n) (h1 : P ^ T p f 1 ≤ v 1) :
    ∀ n, 0 < n → n < p ^ f - 1 → P ^ T p f n ≤ v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h0 hn
    by_cases hd : p ∣ n
    · obtain ⟨c, rfl⟩ := hd
      have hc : 0 < c := Nat.pos_of_mul_pos_left h0 |> fun _ => Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
      have hlt : c < p * c := by nlinarith [hp.two_le]
      rw [T_pmul hp.pos, hfrob]
      exact ih c hlt hc (by omega)
    · rcases Nat.lt_or_ge n 2 with h2 | h2
      · obtain rfl : n = 1 := by omega
        exact h1
      · obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
        have nd : ∀ c, 0 < c → c < p ^ f - 1 → ¬ (p ^ f - 1) ∣ c := fun c h h' hdv => by
          have := Nat.le_of_dvd h hdv; omega
        rw [T_step hp (by omega) hn hd, pow_add]
        calc _ ≤ v b * v 1 := mul_le_mul (ih b (by omega) (by omega) (by omega)) h1 (by positivity) (hv0 _)
          _ ≤ v (b + 1) := hsub b 1 (nd b (by omega) (by omega)) (nd 1 (by omega) (by omega)) (nd _ (by omega) hn)

theorem veq {p f : ℕ} (hp : p.Prime) (hf : 0 < f) {v : ℕ → ℝ} {P : ℝ} (hP : 0 < P)
    (hlow : ∀ n, 0 < n → n < p ^ f - 1 → P ^ T p f n ≤ v n)
    (hprod : ∀ n, 0 < n → n < p ^ f - 1 → v n * v (p ^ f - 1 - n) = P ^ (f * (p ^ f - 1))) :
    ∀ n, 0 < n → n < p ^ f - 1 → v n = P ^ T p f n := by
  intro n h0 hn
  have h0' : 0 < p ^ f - 1 - n := by omega
  have hn' : p ^ f - 1 - n < p ^ f - 1 := by omega
  have l1 := hlow n h0 hn
  have l2 := hlow _ h0' hn'
  have e := hprod n h0 hn
  rw [← T_compl hp hf h0 hn, pow_add] at e
  have q1 : 0 < P ^ T p f n := by positivity
  have q2 : 0 < P ^ T p f (p ^ f - 1 - n) := by positivity
  refine le_antisymm ?_ l1
  by_contra H
  have H' := not_le.1 H
  have := mul_lt_mul_of_pos_of_nonneg' H' l2 q2 (by linarith)
  linarith

theorem pure_id {x y x' y' m : ℕ} (h1 : x + x' = m) (h2 : y + y' = m) (hne : x + y ≠ m) (hx : x ≠ 0)
    (hy : y ≠ 0) : x' + y' = (x' + y') % m + m * (if x + y < m then 1 else 0) := by
  split_ifs with h
  · have : (x' + y') % m = x' + y' - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem T_final {p f A B : ℕ} (hp : p.Prime) (hf : 0 < f) (hA : ¬ (p ^ f - 1) ∣ A) (hB : ¬ (p ^ f - 1) ∣ B)
    (hAB : ¬ (p ^ f - 1) ∣ A + B) :
    T p f ((p ^ f - 2) * A) + T p f ((p ^ f - 2) * B) = T p f ((p ^ f - 2) * A + (p ^ f - 2) * B) +
      (p ^ f - 1) * ∑ s ∈ Finset.range f, (if (p ^ s * A) % (p ^ f - 1) + (p ^ s * B) % (p ^ f - 1) < p ^ f - 1 then 1 else 0) := by
  have hq : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ ≤ p ^ f := Nat.le_self_pow hf.ne' p
  unfold T
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have key : ∀ C : ℕ, ¬ (p ^ f - 1) ∣ C → (p ^ s * C) % (p ^ f - 1) + (p ^ s * ((p ^ f - 2) * C)) % (p ^ f - 1) = p ^ f - 1 := by
    intro C hC
    refine mod_add_mod_eq_of_add_mod_eq_zero ?_ (ndv hp hf hC s)
    have : p ^ s * C + p ^ s * ((p ^ f - 2) * C) = (p ^ s * C) * (p ^ f - 1) := by
      have : p ^ f - 1 = (p ^ f - 2) + 1 := by omega
      rw [this]; ring
    rw [this, Nat.mul_mod_left]
  have hne : (p ^ s * A) % (p ^ f - 1) + (p ^ s * B) % (p ^ f - 1) ≠ p ^ f - 1 := by
    intro h
    apply ndv hp hf hAB s
    rw [Nat.mul_add, Nat.add_mod, h, Nat.mod_self]
  have := pure_id (key A hA) (key B hB) hne (ndv hp hf hA s) (ndv hp hf hB s)
  rw [Nat.mul_add, Nat.add_mod (p ^ s * ((p ^ f - 2) * A))]
  exact this

end DiagonalCurves.StickelbergerGaussSum
end
section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumHasseDavenport
variable {k : Type} [Field k] [Fintype k]

theorem finite_monic_natDegree_eq (k : Type) [Field k] [Fintype k] (d : ℕ) : {f : k[X] | f.Monic ∧ f.natDegree = d}.Finite := by
  have : Finite (degreeLT k (d + 1)) := Finite.of_equiv _ (degreeLTEquiv k (d + 1)).symm.toEquiv
  refine Set.Finite.subset (Set.toFinite ((degreeLT k (d + 1) : Submodule k k[X]) : Set k[X])) ?_
  rintro f ⟨hf, rfl⟩
  simp only [SetLike.mem_coe, mem_degreeLT]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)

def MonicPolysOfDegree (k : Type) [Field k] [Fintype k] (d : ℕ) : Finset k[X] := (finite_monic_natDegree_eq k d).toFinset

theorem mem_monicPolysOfDegree {d : ℕ} {f : k[X]} : f ∈ MonicPolysOfDegree k d ↔ f.Monic ∧ f.natDegree = d := by simp [MonicPolysOfDegree]

def lam (χ : MulChar k ℂ) (A : AddChar k ℂ) (f : k[X]) : ℂ :=
  χ ((-1) ^ f.natDegree * f.coeff 0) * A (-f.nextCoeff)

variable (χ : MulChar k ℂ) (A : AddChar k ℂ)

theorem lam_mul {f g : k[X]} (hf : f.Monic) (hg : g.Monic) : lam χ A (f * g) = lam χ A f * lam χ A g := by
  simp only [lam, hf.natDegree_mul hg, mul_coeff_zero, hf.nextCoeff_mul hg, neg_add, AddChar.map_add_eq_mul, pow_add]
  rw [show (-1 : k) ^ f.natDegree * (-1) ^ g.natDegree * (f.coeff 0 * g.coeff 0) =
    ((-1) ^ f.natDegree * f.coeff 0) * ((-1) ^ g.natDegree * g.coeff 0) by ring, map_mul]
  ring

theorem lam_one : lam χ A (1 : k[X]) = 1 := by simp [lam, nextCoeff]

theorem lam_pow {f : k[X]} (hf : f.Monic) (n : ℕ) : lam χ A (f ^ n) = lam χ A f ^ n := by
  induction n with
  | zero => simp [lam_one]
  | succ n ih => rw [pow_succ, lam_mul χ A (hf.pow n) hf, ih, pow_succ]

def S (d : ℕ) : ℂ := ∑ f ∈ MonicPolysOfDegree k d, lam χ A f

theorem S_zero : S χ A 0 = 1 := by
  have : MonicPolysOfDegree k 0 = {1} := by
    ext f; simp only [mem_monicPolysOfDegree, mem_singleton]
    exact ⟨fun h => h.1.natDegree_eq_zero.1 h.2, fun h => by simp [h]⟩
  simp [S, this, lam_one]

theorem S_one : S χ A 1 = ∑ a, χ a * A a := by
  symm
  refine Finset.sum_bij (fun a _ => X - C a) (fun a _ => mem_monicPolysOfDegree.2 ⟨monic_X_sub_C a, natDegree_X_sub_C a⟩)
    (fun a _ b _ h => ?_) (fun f hf => ?_) (fun a _ => ?_)
  · exact C_injective (sub_right_injective h)
  · obtain ⟨h1, h2⟩ := mem_monicPolysOfDegree.1 hf
    refine ⟨-f.coeff 0, mem_univ _, ?_⟩
    have := h1.eq_X_add_C h2
    rw [map_neg, sub_neg_eq_add]; exact this.symm
  · simp [lam]

theorem S_two {d : ℕ} (hd : 2 ≤ d) {a : k} (ha : A a ≠ 1) : S χ A d = 0 := by
  have hc : (C a * X ^ (d - 1) : k[X]).natDegree ≤ d - 1 := natDegree_C_mul_X_pow_le _ _
  have hdeg : (C a * X ^ (d - 1) : k[X]).degree < (d : WithBot ℕ) :=
    (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : d - 1 < d))
  have key : ∀ f ∈ MonicPolysOfDegree k d, ∀ b : k, ((f + C b * X ^ (d - 1)).Monic ∧ (f + C b * X ^ (d - 1)).natDegree = d) ∧
      lam χ A (f + C b * X ^ (d - 1)) = A (-b) * lam χ A f := by
    intro f hf b
    obtain ⟨h1, h2⟩ := mem_monicPolysOfDegree.1 hf
    have hlt : (C b * X ^ (d - 1) : k[X]).degree < f.degree := by
      rw [degree_eq_natDegree h1.ne_zero, h2]
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : d - 1 < d))
    have hm := h1.add_of_left hlt
    have hn : (f + C b * X ^ (d - 1)).natDegree = d := by
      rw [natDegree_add_eq_left_of_degree_lt hlt, h2]
    refine ⟨⟨hm, hn⟩, ?_⟩
    have e1 : (f + C b * X ^ (d - 1)).nextCoeff = f.nextCoeff + b := by
      rw [nextCoeff_of_natDegree_pos (by omega), nextCoeff_of_natDegree_pos (by omega), hn, h2]
      simp
    have e2 : (f + C b * X ^ (d - 1)).coeff 0 = f.coeff 0 := by
      have : d - 1 ≠ 0 := by omega
      simp [coeff_X_pow, this.symm]
    simp only [lam, hn, h2, e1, e2, neg_add, AddChar.map_add_eq_mul]
    ring
  have : S χ A d = A a * S χ A d := by
    rw [S, Finset.mul_sum]
    refine Finset.sum_bij' (fun f _ => f + C a * X ^ (d - 1)) (fun f _ => f + C (-a) * X ^ (d - 1))
      (fun f hf => mem_monicPolysOfDegree.2 (key f hf _).1) (fun f hf => mem_monicPolysOfDegree.2 (key f hf _).1) (fun f _ => by simp)
      (fun f _ => by simp) (fun f hf => ?_)
    rw [(key f hf _).2, ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]
  have h2 : (1 - A a) * S χ A d = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm ha))

end DiagonalCurves.JacobiSumHasseDavenport
end
end
section
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumHasseDavenport
variable {k : Type} [Field k] [Fintype k]

def MonicIrreduciblesUpTo (k : Type) [Field k] [Fintype k] (s : ℕ) : Finset k[X] :=
  ((range (s + 1)).biUnion (MonicPolysOfDegree k)).filter Irreducible

theorem mem_monicIrreduciblesUpTo {s : ℕ} {P : k[X]} : P ∈ MonicIrreduciblesUpTo k s ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ s := by
  simp only [MonicIrreduciblesUpTo, mem_filter, mem_biUnion, mem_range, mem_monicPolysOfDegree]
  constructor
  · rintro ⟨⟨a, ha, h1, rfl⟩, h3⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨_, by omega, h1, rfl⟩, h2⟩

theorem inner_eq {d : ℕ} {f P : k[X]} (h1 : f.Monic) (h2 : f.natDegree = d) (hP : P.Monic) (hi : Irreducible P) :
    ∑ n ∈ Icc 1 d, (if P ^ n ∣ f then P.natDegree else 0) = (normalizedFactors f).count P * P.natDegree := by
  set c := (normalizedFactors f).count P with hc
  have hiff : ∀ n : ℕ, P ^ n ∣ f ↔ n ≤ c := fun n => by
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi h1.ne_zero,
      hP.normalize_eq_self, ← hc]
    exact Nat.cast_le
  have hcd : c ≤ d := by
    have h3 := natDegree_le_of_dvd ((hiff c).2 le_rfl) h1.ne_zero
    rw [hP.natDegree_pow, h2] at h3
    exact le_trans (Nat.le_mul_of_pos_right c hi.natDegree_pos) h3
  simp only [hiff]
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 1
  have : (Icc 1 d).filter (· ≤ c) = Icc 1 c := by
    ext n; simp only [mem_filter, mem_Icc]; omega
  rw [this]; simp

theorem deg_eq {d : ℕ} {f : k[X]} (hf : f ∈ MonicPolysOfDegree k d) :
    d = ∑ P ∈ MonicIrreduciblesUpTo k d, ∑ n ∈ Icc 1 d, if P ^ n ∣ f then P.natDegree else 0 := by
  obtain ⟨h1, h2⟩ := mem_monicPolysOfDegree.1 hf
  have hnf : ∀ P ∈ normalizedFactors f, Irreducible P ∧ P.Monic ∧ P ∣ f := fun P hP =>
    (Polynomial.mem_normalizedFactors_iff h1.ne_zero).1 hP
  have hprod : (normalizedFactors f).prod = f := by
    rw [prod_normalizedFactors_eq h1.ne_zero, h1.normalize_eq_self]
  have hd : d = ((normalizedFactors f).map natDegree).sum := by
    rw [← natDegree_multiset_prod_of_monic _ fun P hP => (hnf P hP).2.1, hprod, h2]
  have hsub : (normalizedFactors f).toFinset ⊆ MonicIrreduciblesUpTo k d := fun P hP => by
    have h := hnf P (Multiset.mem_toFinset.1 hP)
    exact mem_monicIrreduciblesUpTo.2 ⟨h.2.1, h.1, h2 ▸ natDegree_le_of_dvd h.2.2 h1.ne_zero⟩
  have e1 : ∀ P ∈ MonicIrreduciblesUpTo k d, (∑ n ∈ Icc 1 d, if P ^ n ∣ f then P.natDegree else 0) =
      (normalizedFactors f).count P * P.natDegree := fun P hP => by
    obtain ⟨a, b, _⟩ := mem_monicIrreduciblesUpTo.1 hP
    exact inner_eq h1 h2 a b
  rw [sum_congr rfl e1]
  conv_lhs => rw [hd, sum_multiset_map_count]
  simp only [smul_eq_mul]
  refine sum_subset hsub fun P _ hP => ?_
  rw [Multiset.count_eq_zero_of_notMem (fun h => hP (Multiset.mem_toFinset.2 h)), zero_mul]

variable (χ : MulChar k ℂ) (A : AddChar k ℂ)

theorem sum_dvd {Q : k[X]} (hQ : Q.Monic) {d : ℕ} (h : Q.natDegree ≤ d) :
    ∑ f ∈ (MonicPolysOfDegree k d).filter (Q ∣ ·), lam χ A f = lam χ A Q * S χ A (d - Q.natDegree) := by
  rw [S, mul_sum]
  symm
  refine sum_bij (fun g _ => Q * g) (fun g hg => ?_) (fun a _ b _ e => mul_left_cancel₀ hQ.ne_zero e)
    (fun f hf => ?_) (fun g hg => (lam_mul χ A hQ (mem_monicPolysOfDegree.1 hg).1).symm)
  · obtain ⟨a, b⟩ := mem_monicPolysOfDegree.1 hg
    exact mem_filter.2 ⟨mem_monicPolysOfDegree.2 ⟨hQ.mul a, by rw [hQ.natDegree_mul a, b]; omega⟩, dvd_mul_right _ _⟩
  · obtain ⟨hf1, g, rfl⟩ := mem_filter.1 hf
    obtain ⟨a, b⟩ := mem_monicPolysOfDegree.1 hf1
    have hg : g.Monic := hQ.of_mul_monic_left a
    exact ⟨g, mem_monicPolysOfDegree.2 ⟨hg, by rw [hQ.natDegree_mul hg] at b; omega⟩, rfl⟩

theorem sum_dvd' {Q : k[X]} {d : ℕ} (h : d < Q.natDegree) : (MonicPolysOfDegree k d).filter (Q ∣ ·) = ∅ := by
  refine filter_eq_empty_iff.2 fun f hf hd => ?_
  obtain ⟨a, b⟩ := mem_monicPolysOfDegree.1 hf
  have := natDegree_le_of_dvd hd a.ne_zero
  omega

def N (s : ℕ) : ℂ := ∑ p ∈ (MonicIrreduciblesUpTo k s ×ˢ Icc 1 s).filter (fun p => p.2 * p.1.natDegree = s),
  (p.1.natDegree : ℂ) * lam χ A p.1 ^ p.2

theorem recur (d : ℕ) : (d : ℂ) * S χ A d = ∑ s ∈ Icc 1 d, N χ A s * S χ A (d - s) := by
  set B := (MonicIrreduciblesUpTo k d ×ˢ Icc 1 d).filter (fun p => p.2 * p.1.natDegree ≤ d) with hB
  have step1 : (d : ℂ) * S χ A d = ∑ p ∈ B, (p.1.natDegree : ℂ) * lam χ A p.1 ^ p.2 *
      S χ A (d - p.2 * p.1.natDegree) := by
    have e : ∀ f ∈ MonicPolysOfDegree k d, (d : ℂ) * lam χ A f = ∑ p ∈ MonicIrreduciblesUpTo k d ×ˢ Icc 1 d,
        if p.1 ^ p.2 ∣ f then (p.1.natDegree : ℂ) * lam χ A f else 0 := fun f hf => by
      conv_lhs => rw [deg_eq hf]
      rw [sum_product]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun P _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [S, mul_sum, sum_congr rfl e, sum_comm, hB, sum_filter]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, b, c⟩ := mem_monicIrreduciblesUpTo.1 hp1
    rw [← sum_filter, ← mul_sum]
    have hdeg := a.natDegree_pow p.2
    split_ifs with hle
    · have := sum_dvd χ A (a.pow p.2) (d := d) (by rw [hdeg]; exact hle)
      rw [this, lam_pow χ A a, hdeg, mul_assoc]
    · rw [sum_dvd' (Q := p.1 ^ p.2) (d := d) (by rw [hdeg]; omega)]; simp
  rw [step1]
  have hmaps : ∀ p ∈ B, p.2 * p.1.natDegree ∈ Icc 1 d := fun p hp => by
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hp3, hp4⟩ := mem_product.1 hp1
    obtain ⟨a, b, c⟩ := mem_monicIrreduciblesUpTo.1 hp3
    have := (mem_Icc.1 hp4).1
    exact mem_Icc.2 ⟨Nat.mul_pos this b.natDegree_pos, hp2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
  have exists_place_above₆ : B.filter (fun p => p.2 * p.1.natDegree = s) =
      (MonicIrreduciblesUpTo k s ×ˢ Icc 1 s).filter (fun p => p.2 * p.1.natDegree = s) := by
    ext ⟨P, n⟩
    simp only [hB, mem_filter, mem_product, mem_monicIrreduciblesUpTo, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨a, b, c⟩, e, f⟩, g⟩, h⟩
      have h3 : 0 < P.natDegree := b.natDegree_pos
      exact ⟨⟨⟨a, b, h ▸ Nat.le_mul_of_pos_left _ e⟩, e, h ▸ Nat.le_mul_of_pos_right _ h3⟩, h⟩
    · rintro ⟨⟨⟨a, b, c⟩, e, f⟩, h⟩
      exact ⟨⟨⟨⟨a, b, by omega⟩, e, by omega⟩, by omega⟩, h⟩
  rw [exists_place_above₆, N, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.1 hp).2]

theorem N_eq {a : k} (ha : A a ≠ 1) {r : ℕ} (hr : 0 < r) : N χ A r = -(-S χ A 1) ^ r := by
  induction r, hr using Nat.le_induction with
  | base =>
    have := recur χ A 1
    simpa [S_zero] using this.symm
  | succ n hn ih =>
    have h := recur χ A (n + 1)
    rw [S_two χ A (by omega) ha, mul_zero, sum_eq_add n (n + 1) (by omega) (fun c hc hne => ?_)
      (fun h => absurd (mem_Icc.2 ⟨by omega, by omega⟩) h) (fun h => absurd (mem_Icc.2 ⟨by omega, by omega⟩) h)] at h
    · rw [show n + 1 - n = 1 by omega, Nat.sub_self, S_zero, ih, mul_one] at h
      rw [pow_succ]
      linear_combination -h
    · have := mem_Icc.1 hc
      rw [S_two χ A (by omega) ha, mul_zero]
end DiagonalCurves.JacobiSumHasseDavenport
end
end
section
open Polynomial Finset IntermediateField
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumHasseDavenport
variable {k k' : Type} [Field k] [Fintype k] [Field k'] [Fintype k'] [Algebra k k']
variable (χ : MulChar k ℂ) (A : AddChar k ℂ)

theorem card_k' : Nat.card k' = Nat.card k ^ Module.finrank k k' := by
  simpa [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := k) (V := k')

theorem minpoly_dvd (x : k') : minpoly k x ∣ X ^ Nat.card k ^ Module.finrank k k' - X := by
  refine minpoly.dvd _ _ ?_
  rw [← card_k' (k := k) (k' := k')]
  simp [Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem irr_minpoly (x : k') : Irreducible (minpoly k x) := minpoly.irreducible (.of_finite k x)

theorem deg_dvd (x : k') : (minpoly k x).natDegree ∣ Module.finrank k k' :=
  (irr_minpoly x).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (minpoly_dvd x)

theorem card_fib {P : k[X]} (hP : P.Monic) (hi : Irreducible P) (hd : P.natDegree ∣ Module.finrank k k') :
    (univ.filter (fun x : k' => minpoly k x = P)).card = P.natDegree := by
  have hdvd := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 hd
  rw [← card_k' (k := k) (k' := k')] at hdvd
  have hs : (P.map (algebraMap k k')).Splits := by
    refine Splits.of_dvd (splits_X_pow_nat_card_sub_X (K := k')) ?_ (by simpa using map_dvd (algebraMap k k') hdvd)
    exact FiniteField.X_pow_card_sub_X_ne_zero k' Finite.one_lt_card
  rw [← card_rootSet_eq_natDegree (K := k') (PerfectField.separable_of_irreducible hi) hs]
  symm
  refine Fintype.card_of_subtype _ fun x => ?_
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl
    exact mem_rootSet.2 ⟨hP.ne_zero, minpoly.aeval _ _⟩
  · intro h
    exact (minpoly.eq_of_irreducible_of_monic hi (mem_rootSet.1 h).2 hP).symm

theorem lam_pow_minpoly (x : k') : lam χ A (minpoly k x) ^ (Module.finrank k k' / (minpoly k x).natDegree) =
    χ (Algebra.norm k x) * A (Algebra.trace k k' x) := by
  have hx : IsIntegral k x := .of_finite k x
  have hm : Module.finrank k k' / (minpoly k x).natDegree = Module.finrank k⟮x⟯ k' := by
    rw [← Module.finrank_mul_finrank k k⟮x⟯ k', adjoin.finrank hx]
    exact Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hx)
  have h0 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hx)
  simp only [adjoin.powerBasis_gen, adjoin.powerBasis_dim, minpoly_gen] at h0
  rw [hm, Algebra.norm_eq_norm_adjoin k x, h0, trace_eq_finrank_mul_minpoly_nextCoeff, lam, mul_pow, map_pow,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

theorem gauss_eq : ∑ x : k', χ (Algebra.norm k x) * A (Algebra.trace k k' x) = N χ A (Module.finrank k k') := by
  set r := Module.finrank k k' with hr
  have hr0 : 0 < r := Module.finrank_pos
  have hmaps : ∀ x ∈ (univ : Finset k'), ((minpoly k x, r / (minpoly k x).natDegree) : k[X] × ℕ) ∈
      (MonicIrreduciblesUpTo k r ×ˢ Icc 1 r).filter (fun p => p.2 * p.1.natDegree = r) := fun x _ => by
    have h1 := deg_dvd (k := k) x
    have h2 := Nat.le_of_dvd hr0 h1
    have h3 : 0 < (minpoly k x).natDegree := minpoly.natDegree_pos (.of_finite k x)
    have h4 := Nat.div_mul_cancel h1
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_monicIrreduciblesUpTo.2 ⟨minpoly.monic (.of_finite k x), irr_minpoly x, h2⟩,
      mem_Icc.2 ⟨Nat.div_pos h2 h3, Nat.div_le_self _ _⟩⟩, h4⟩
  rw [N, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨P, n⟩ := p
  obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
  obtain ⟨a, b, c⟩ := mem_monicIrreduciblesUpTo.1 (mem_product.1 hp1).1
  simp only at hp2 a b c ⊢
  have hpos := b.natDegree_pos
  have hn : r / P.natDegree = n := by rw [← hp2]; exact Nat.mul_div_cancel _ hpos
  have hf : univ.filter (fun x : k' => (minpoly k x, r / (minpoly k x).natDegree) = (P, n)) =
      univ.filter (fun x : k' => minpoly k x = P) := by
    ext x; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, hn]⟩⟩
  have hc := card_fib (k' := k') a b (Dvd.intro_left n hp2)
  rw [hf, sum_congr rfl (g := fun _ => lam χ A P ^ n) fun x hx => ?_, sum_const, hc, nsmul_eq_mul]
  have hx' := (mem_filter.1 hx).2
  rw [← lam_pow_minpoly, hx', hn]

theorem hasseDavenport_gaussSum {a : k} (ha : A a ≠ 1) :
    ∑ x : k', χ (Algebra.norm k x) * A (Algebra.trace k k' x) = -(-∑ a, χ a * A a) ^ Module.finrank k k' := by
  rw [gauss_eq, N_eq χ A ha Module.finrank_pos, S_one]
end DiagonalCurves.JacobiSumHasseDavenport
end
end
section
open Finset
noncomputable section
namespace DiagonalCurves.JacobiSumHasseDavenport
variable {k k' : Type} [Field k] [Fintype k] [Field k'] [Fintype k'] [Algebra k k']

theorem lift_ne {χ : MulChar k ℂ} {χ' : MulChar k' ℂ} (h : ∀ x, χ' x = χ (Algebra.norm k x)) (hχ : χ ≠ 1) : χ' ≠ 1 := by
  rintro rfl
  refine hχ (MulChar.ext fun u => ?_)
  obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective k k' u
  have e : (u : k) = Algebra.norm k (x : k') := by rw [← hx]; rfl
  rw [MulChar.one_apply u.isUnit, e, ← h, MulChar.one_apply x.isUnit]

theorem gs {χ : MulChar k ℂ} {χ' : MulChar k' ℂ} (h : ∀ x, χ' x = χ (Algebra.norm k x)) {A : AddChar k ℂ}
    {A' : AddChar k' ℂ} (hA : ∀ x, A' x = A (Algebra.trace k k' x)) {a : k} (ha : A a ≠ 1) :
    gaussSum χ' A' = -(-gaussSum χ A) ^ Module.finrank k k' := by
  have := hasseDavenport_gaussSum (k' := k') χ A ha
  simp only [gaussSum, h, hA]
  exact this

theorem hasseDavenport_jacobiSum (χ ψ : MulChar k ℂ) (χ' ψ' : MulChar k' ℂ) (hχψ : χ * ψ ≠ 1)
    (h1 : ∀ x, χ' x = χ (Algebra.norm k x)) (h2 : ∀ x, ψ' x = ψ (Algebra.norm k x)) :
    -jacobiSum χ' ψ' = (-jacobiSum χ ψ) ^ Module.finrank k k' := by
  obtain ⟨A, hA⟩ : ∃ A : AddChar k ℂ, A 1 ≠ 1 := AddChar.exists_apply_ne_zero.2 one_ne_zero
  let A' : AddChar k' ℂ := A.compAddMonoidHom (Algebra.trace k k').toAddMonoidHom
  have hA' : ∀ x, A' x = A (Algebra.trace k k' x) := fun _ => rfl
  have h3 : ∀ x, (χ' * ψ') x = (χ * ψ) (Algebra.norm k x) := fun x => by
    simp [MulChar.mul_apply, h1, h2]
  have hne := lift_ne h3 hχψ
  have hprim : A.IsPrimitive := AddChar.IsPrimitive.of_ne_one fun h => hA (by simp [h])
  have hc : (Fintype.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hG := gaussSum_ne_zero_of_nontrivial hc hχψ hprim
  have e1 := jacobiSum_mul_nontrivial hχψ A
  have e2 := jacobiSum_mul_nontrivial hne A'
  rw [gs h3 hA' hA, gs h1 hA' hA, gs h2 hA' hA] at e2
  set r := Module.finrank k k'
  have hG' : (-gaussSum (χ * ψ) A) ^ r ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hG)
  refine mul_left_cancel₀ hG' ?_
  rw [← mul_pow, show -gaussSum (χ * ψ) A * -jacobiSum χ ψ = -gaussSum χ A * -gaussSum ψ A by rw [neg_mul_neg, e1, neg_mul_neg], mul_pow]
  linear_combination e2
end DiagonalCurves.JacobiSumHasseDavenport
end
end
