import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.UnramifiedCharacters
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups

set_option autoImplicit false

open scoped Classical Pointwise
noncomputable section

namespace ArtinGaloisProofs.F8B_unr

section norm
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_lt : ‖(p : PadicAlgCl p)‖ < 1 ∧ 0 < ‖(p : PadicAlgCl p)‖ := by
  have e : ‖(p : PadicAlgCl p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
    exact PadicAlgCl.norm_extends p _
  rw [e]
  exact ⟨Padic.norm_p_lt_one, norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)⟩

theorem norm_prime {q : ℕ} (hq : q.Prime) : ‖(p : PadicAlgCl p)‖ ≤ ‖(q : PadicAlgCl p)‖ := by
  rcases eq_or_ne q p with rfl | h
  · rfl
  · have e : ‖(q : PadicAlgCl p)‖ = ‖(q : ℚ_[p])‖ := by
      rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) q]
      exact PadicAlgCl.norm_extends p _
    rw [e, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hq).2 h.symm)]
    exact norm_p_lt.1.le

theorem nat_le_one (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem expand {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) (n : ℕ) :
    ∃ s : PadicAlgCl p, ‖s‖ ≤ 1 ∧ (1 + t) ^ n = 1 + n * t + t ^ 2 * s := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, e⟩ := ih
    refine ⟨s * (1 + t) + n, ?_, ?_⟩
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (nat_le_one n))
      rw [norm_mul]
      refine mul_le_one₀ hs (norm_nonneg _) ?_
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le ht)
    · rw [pow_succ, e]; push_cast; ring

theorem near_norm {x : PadicAlgCl p} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (x := x - 1) (y := (1 : PadicAlgCl p)) (by rw [norm_one]; exact hx.ne)
  rw [sub_add_cancel, norm_one, max_eq_right hx.le] at h
  exact h

theorem near_mul {x y : PadicAlgCl p} {r : ℝ} (hr : r ≤ 1) (hx : ‖x - 1‖ < r) (hy : ‖y - 1‖ < r) :
    ‖x * y - 1‖ < r := by
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hx)
  rwa [norm_mul, near_norm (hx.trans_le hr), one_mul]

theorem near_inv {x : PadicAlgCl p} {r : ℝ} (hr : r ≤ 1) (hx : ‖x - 1‖ < r) :
    ‖x⁻¹ - 1‖ < r := by
  have h1 := near_norm (hx.trans_le hr)
  have h0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  rw [show x⁻¹ - 1 = x⁻¹ * -(x - 1) by field_simp; ring, norm_mul, norm_inv, h1, inv_one,
    one_mul, norm_neg]
  exact hx

theorem near_pow {x : PadicAlgCl p} {r : ℝ} (hr : r ≤ 1) (hx : ‖x - 1‖ < r) (n : ℕ) :
    ‖x ^ n - 1‖ < r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt hx
  | succ n ih => rw [pow_succ]; exact near_mul hr ih hx

theorem root_eq_one {m : ℕ} : ∀ {x : PadicAlgCl p}, ‖x - 1‖ < ‖(p : PadicAlgCl p)‖ → 0 < m →
    x ^ m = 1 → x = 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hm he
    rcases eq_or_ne m 1 with rfl | h1
    · simpa using he
    have hq := Nat.minFac_prime h1
    obtain ⟨k, hk⟩ := m.minFac_dvd
    have k0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hk; omega)
    have hkm : k < m := by
      rw [hk]; exact lt_mul_of_one_lt_left k0 hq.one_lt
    have hy := near_pow norm_p_lt.1.le hx k
    have hyq : (x ^ k) ^ m.minFac = 1 := by rw [← pow_mul, mul_comm, ← hk, he]
    refine ih k hkm hx k0 ?_
    generalize x ^ k = y at hy hyq
    obtain ⟨s, hs, e⟩ := expand (hy.trans norm_p_lt.1).le m.minFac
    rw [add_sub_cancel, hyq] at e
    by_contra hne
    have t0 : 0 < ‖y - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have e' : (m.minFac : PadicAlgCl p) * (y - 1) = -((y - 1) ^ 2 * s) := by linear_combination -e
    have e'' := congrArg norm e'
    rw [norm_mul, norm_neg, norm_mul, norm_pow] at e''
    nlinarith [norm_prime (p := p) hq, mul_le_of_le_one_right (sq_nonneg ‖y - 1‖) hs]

theorem near_p_pow {x : PadicAlgCl p} (hx : ‖x - 1‖ < ‖(p : PadicAlgCl p)‖) (k : ℕ) :
    ‖x ^ p ^ k - 1‖ < ‖(p : PadicAlgCl p)‖ ^ (k + 1) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hy := near_pow norm_p_lt.1.le hx (p ^ k)
    rw [pow_succ p k, pow_mul]
    generalize x ^ p ^ k = y at ih hy
    obtain ⟨s, hs, e⟩ := expand (hy.trans norm_p_lt.1).le p
    rw [add_sub_cancel] at e
    rw [e, show 1 + (p : PadicAlgCl p) * (y - 1) + (y - 1) ^ 2 * s - 1 =
      ((p : PadicAlgCl p) + (y - 1) * s) * (y - 1) by ring, norm_mul, pow_succ' _ (k + 1)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (mul_lt_mul_of_pos_left ih norm_p_lt.2)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans hy.le

end norm

section group
open ArtinSoluble

theorem isOpen_core {V : Subgroup GQ} (hV : IsOpen (V : Set GQ)) :
    IsOpen (V.normalCore : Set GQ) := by
  have := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_
  have e : (V.normalCore : Set GQ) = ⋂ b : GQ, (fun a : GQ => b * a * b⁻¹) ⁻¹' (V : Set GQ) := by
    ext a; simp [Subgroup.normalCore]
  rw [e]
  exact isClosed_iInter fun b => (V.isClosed_of_isOpen hV).preimage (by fun_prop)

theorem coprime_relIndex {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hne : ℓ ≠ p) {W J : Subgroup GQ}
    [W.Normal] (hW : IsOpen (W : Set GQ)) (k : ℕ) (h : ∀ g ∈ J, g ^ p ^ k ∈ W) :
    (W.relIndex J).Coprime ℓ := by
  have := W.quotient_finite_of_isOpen hW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ((Nat.Prime.coprime_iff_not_dvd hℓ).2 fun hd => ?_).symm
  have := Fact.mk hℓ
  rw [Subgroup.relIndex, Subgroup.index_eq_card] at hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := J ⧸ W.subgroupOf J) ℓ hd
  induction x using QuotientGroup.induction_on with
  | _ g =>
    have h1 : (g : J ⧸ W.subgroupOf J) ^ p ^ k = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact h g g.2
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hx] at h2
    exact hne ((Nat.prime_dvd_prime_iff_eq hℓ hp).1 (hℓ.dvd_of_dvd_pow h2))

theorem tame_iter {v : QPlace} {φ g : GQ} {W : Subgroup GQ} [W.Normal] (hφ : v.IsFrob φ)
    (hW : IsOpen (W : Set GQ)) (hc : (W.relIndex v.I).Coprime v.char) (hg : g ∈ v.I) (j : ℕ) :
    ((φ : GQ ⧸ W) ^ j)⁻¹ * g * (φ : GQ ⧸ W) ^ j = (g : GQ ⧸ W) ^ v.char ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show ((φ : GQ ⧸ W) ^ (j + 1))⁻¹ * g * (φ : GQ ⧸ W) ^ (j + 1) =
      (φ : GQ ⧸ W)⁻¹ * (((φ : GQ ⧸ W) ^ j)⁻¹ * g * (φ : GQ ⧸ W) ^ j) * φ by
        simp only [pow_succ, mul_inv_rev, mul_assoc]]
    rw [ih, ← QuotientGroup.mk_pow, hφ.tame_rel hW hc (pow_mem hg _), QuotientGroup.mk_pow,
      ← pow_mul, ← pow_succ]

end group

end ArtinGaloisProofs.F8B_unr
