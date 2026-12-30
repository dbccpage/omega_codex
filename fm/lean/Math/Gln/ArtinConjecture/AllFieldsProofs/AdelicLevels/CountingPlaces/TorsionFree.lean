import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevels
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicLocalResidues
open NumberField
variable {k : Type} [Field k] [NumberField k] {v : AdelicSymplecticBasics.Pl k} {N : ℕ}

theorem ult (a b : AdelicSymplecticBasics.Fv k v) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b

theorem sum_le {ι : Type} (s : Finset ι) (f : ι → AdelicSymplecticBasics.Fv k v) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc h

theorem mul_le {X Y : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k v)} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (hX : ∀ i j, ‖X i j‖ ≤ a) (hY : ∀ i j, ‖Y i j‖ ≤ b) (i j : Fin N) : ‖(X * Y) i j‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  exact sum_le _ _ (mul_nonneg a0 b0) fun l _ => (norm_mul _ _).le.trans (mul_le_mul (hX i l) (hY l j) (norm_nonneg _) a0)

theorem pow_le_entry {X : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k v)} {r : ℝ} (r0 : 0 ≤ r) (hX : ∀ i j, ‖X i j‖ ≤ r) :
    ∀ (n : ℕ) (i j : Fin N), ‖(X ^ (n + 1)) i j‖ ≤ r ^ (n + 1) := by
  intro n
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    intro i j
    rw [pow_succ X, pow_succ r]
    exact mul_le (pow_nonneg r0 _) r0 ih hX i j

theorem integral_and_inv_integral_of_mem_integralGL {g : GL (Fin N) (AdelicSymplecticBasics.Fv k v)} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) : SymplecticTransfer.IsIntegralMatrix₃ v g.1 ∧ SymplecticTransfer.IsIntegralMatrix₃ v (g⁻¹).1 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one =>
    constructor <;>
    · intro i j
      simp only [inv_one, Units.val_one, Matrix.one_apply]
      split <;> simp
  | mul x y _ _ hx hy =>
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    exact ⟨fun i j => by simpa using mul_le zero_le_one zero_le_one hx.1 hy.1 i j,
      fun i j => by simpa using mul_le zero_le_one zero_le_one hy.2 hx.2 i j⟩
  | inv x _ hx => rw [inv_inv]; exact ⟨hx.2, hx.1⟩

theorem norm_sub_one_le_of_mem_congruenceSubgroup_two {g : AutomorphicComparison.GLv (Fin N) v} (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N 2) : ∀ i j, ‖(g.1 - 1) i j‖ ≤ ((SymplecticTransfer.qv v : ℝ)⁻¹) ^ 2 := by
  set c : ℝ := ((SymplecticTransfer.qv v : ℝ)⁻¹) ^ 2 with hc
  have c0 : 0 ≤ c := sq_nonneg _
  suffices h : g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) ∧ ∀ i j, ‖(g.1 - 1) i j‖ ≤ c from h.2
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1, hx.2⟩
  | one => exact ⟨one_mem _, fun i j => by simpa using c0⟩
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, fun i j => ?_⟩
    rw [Units.val_mul, show x.1 * y.1 - 1 = (x.1 - 1) * y.1 + (y.1 - 1) by noncomm_ring, Matrix.add_apply]
    refine (ult _ _).trans (max_le ?_ (hy.2 i j))
    simpa using mul_le c0 zero_le_one hx.2 (integral_and_inv_integral_of_mem_integralGL hy.1).1 i j
  | inv x _ hx =>
    refine ⟨inv_mem hx.1, fun i j => ?_⟩
    rw [show (x⁻¹).1 - 1 = -((x⁻¹).1 * (x.1 - 1)) by rw [mul_sub, mul_one, Units.inv_mul, neg_sub], Matrix.neg_apply, norm_neg]
    simpa using mul_le zero_le_one c0 (integral_and_inv_integral_of_mem_integralGL hx.1).2 hx.2 i j

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_nat_le (n : ℕ) : ‖(n : AdelicSymplecticBasics.Fv k v)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ n

theorem norm_other {l : ℕ} (hl : l.Prime) (ne : l ≠ p) (hp1 : ‖(p : AdelicSymplecticBasics.Fv k v)‖ < 1) : ‖(l : AdelicSymplecticBasics.Fv k v)‖ = 1 := by
  refine le_antisymm (norm_nat_le l) (not_lt.1 fun h => ?_)
  have g := Int.gcd_eq_gcd_ab l p
  rw [Int.gcd_natCast_natCast, (Nat.coprime_primes hl hp.out).2 ne] at g
  have e : (1 : AdelicSymplecticBasics.Fv k v) = (l : AdelicSymplecticBasics.Fv k v) * (Int.gcdA l p : AdelicSymplecticBasics.Fv k v) + (p : AdelicSymplecticBasics.Fv k v) * (Int.gcdB l p : AdelicSymplecticBasics.Fv k v) := by
    have := congrArg (fun z : ℤ => (z : AdelicSymplecticBasics.Fv k v)) g
    simpa using this
  have hi (z : ℤ) : ‖(z : AdelicSymplecticBasics.Fv k v)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ z
  have := (norm_one (α := AdelicSymplecticBasics.Fv k v)).symm.trans_le ((congrArg norm e).le.trans (ult _ _))
  refine this.not_gt (max_lt ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hi _)).trans_lt h
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hi _)).trans_lt hp1

theorem prime_order {g : AutomorphicComparison.GLv (Fin N) v} (hp0 : (p : AdelicSymplecticBasics.Fv k v) ≠ 0) (hp1 : ‖(p : AdelicSymplecticBasics.Fv k v)‖ < 1) {c : ℝ}
    (c0 : 0 ≤ c) (c1 : c < 1) (cp : c ^ (p - 1) < ‖(p : AdelicSymplecticBasics.Fv k v)‖) (hg : ∀ i j, ‖(g.1 - 1) i j‖ ≤ c)
    {l : ℕ} (hl : l.Prime) (e : g ^ l = 1) : g = 1 := by
  by_contra ne
  have ne' : ∃ a b, (g.1 - 1) a b ≠ 0 := by
    by_contra! h
    exact ne (Units.ext (sub_eq_zero.1 (Matrix.ext h)))
  obtain ⟨a₁, b₁, hab⟩ := ne'
  obtain ⟨⟨a, b⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N × Fin N)) (fun x => ‖(g.1 - 1) x.1 x.2‖)
    ⟨(a₁, b₁), Finset.mem_univ _⟩
  set X := g.1 - 1 with hX
  set r := ‖X a b‖ with hr
  have le : ∀ i j, ‖X i j‖ ≤ r := fun i j => hmax (i, j) (Finset.mem_univ _)
  have r0 : 0 < r := (norm_pos_iff.2 hab).trans_le (le a₁ b₁)
  have rc : r ≤ c := hg a b
  have r1 : r < 1 := rc.trans_lt c1
  have expand : ∑ i ∈ Finset.range (l + 1), X ^ i * 1 ^ (l - i) * (l.choose i : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k v)) = 1 := by
    rw [← (Commute.one_right X).add_pow, hX, sub_add_cancel, ← Units.val_pow_eq_pow_val, e, Units.val_one]
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by have := hl.two_le; omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at expand
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one, Nat.choose_one_right] at expand
  rw [add_eq_right, add_eq_zero_iff_eq_neg] at expand
  have lX : (X * ((m + 2 : ℕ) : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k v))) a b = X a b * ((m + 2 : ℕ) : AdelicSymplecticBasics.Fv k v) := by
    rw [← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul, mul_comm]
  have eq := congrArg (fun M : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k v) => ‖M a b‖) expand
  simp only [Matrix.neg_apply, norm_neg, lX, norm_mul, Matrix.sum_apply] at eq
  have lpos : 0 < ‖((m + 2 : ℕ) : AdelicSymplecticBasics.Fv k v)‖ := by
    by_cases h : m + 2 = p
    · rw [h]; exact norm_pos_iff.2 hp0
    · rw [norm_other hl h hp1]; exact one_pos
  have term : ∀ i ∈ Finset.range (m + 1), ‖(X ^ (i + 1 + 1) * ((m + 2).choose (i + 1 + 1) : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k v))) a b‖ <
      r * ‖((m + 2 : ℕ) : AdelicSymplecticBasics.Fv k v)‖ := fun i hi => by
    rw [← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul, norm_mul]
    have pw := pow_le_entry r0.le le (i + 1) a b
    by_cases h : m + 2 = p
    · have hi' := Finset.mem_range.1 hi
      by_cases top : i = m
      · subst top
        rw [Nat.choose_self, Nat.cast_one, norm_one, one_mul]
        refine pw.trans_lt ?_
        rw [pow_succ', h]
        refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ cp) r0
        rw [show p - 1 = i + 1 by omega]
        exact pow_le_pow_left₀ r0.le rc _
      · obtain ⟨d, hd⟩ := hp.out.dvd_choose_self (k := i + 1 + 1) (by omega) (by omega)
        rw [h, hd, Nat.cast_mul, norm_mul]
        calc ‖(p : AdelicSymplecticBasics.Fv k v)‖ * ‖(d : AdelicSymplecticBasics.Fv k v)‖ * ‖(X ^ (i + 1 + 1)) a b‖ ≤ ‖(p : AdelicSymplecticBasics.Fv k v)‖ * 1 * r ^ (i + 1 + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (norm_nat_le d) (norm_nonneg _)) pw (norm_nonneg _) (by positivity)
          _ = ‖(p : AdelicSymplecticBasics.Fv k v)‖ * r * r ^ (i + 1) := by ring
          _ < _ := by
            rw [mul_comm r]
            exact mul_lt_of_lt_one_right (mul_pos (norm_pos_iff.2 hp0) r0) (pow_lt_one₀ r0.le r1 (by omega))
    · rw [norm_other hl h hp1, mul_one]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le _)) (pw.trans_lt ?_)
      exact pow_lt_self_of_lt_one₀ r0 r1 (by omega)
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (t := Finset.range (m + 1)) ⟨0, Finset.mem_range.2 m.succ_pos⟩
    (fun i => (X ^ (i + 1 + 1) * ((m + 2).choose (i + 1 + 1) : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k v))) a b)
  have := hle.trans_lt (term i hi)
  rw [eq, ← hr] at this
  exact lt_irrefl _ this

theorem tors (hp0 : (p : AdelicSymplecticBasics.Fv k v) ≠ 0) (hp1 : ‖(p : AdelicSymplecticBasics.Fv k v)‖ < 1) {x : AdelicSymplecticBasics.Fv k v}
    (hx : ‖x‖ = (SymplecticTransfer.qv v : ℝ)⁻¹) (x1 : ‖x‖ < 1) (val : ∀ y : AdelicSymplecticBasics.Fv k v, ‖y‖ < 1 → ‖y‖ ^ (p - 1) ≤ ‖(p : AdelicSymplecticBasics.Fv k v)‖)
    (g : AutomorphicComparison.GLv (Fin N) v) (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N 2) (fin : IsOfFinOrder g) : g = 1 := by
  by_contra ne
  obtain ⟨l, hl, d, hd⟩ := Nat.exists_prime_and_dvd (n := orderOf g) (fun h => ne (orderOf_eq_one_iff.1 h))
  have e : (g ^ d) ^ l = 1 := by rw [← pow_mul, mul_comm, ← hd, pow_orderOf_eq_one]
  have hd0 : d ≠ 0 := by rintro rfl; exact fin.orderOf_pos.ne' (by simpa using hd)
  have q0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have q1 : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) x1 two_ne_zero
  have cp : (‖x‖ ^ 2) ^ (p - 1) < ‖(p : AdelicSymplecticBasics.Fv k v)‖ := by
    rw [← pow_mul, mul_comm, pow_mul]
    calc (‖x‖ ^ (p - 1)) ^ 2 ≤ ‖(p : AdelicSymplecticBasics.Fv k v)‖ ^ 2 := pow_le_pow_left₀ (by positivity) (val x x1) _
      _ < _ := pow_lt_self_of_lt_one₀ (norm_pos_iff.2 hp0) hp1 one_lt_two
  have h1 : g ^ d = 1 := prime_order hp0 hp1 q0 q1 cp
    (fun i j => by rw [hx]; exact norm_sub_one_le_of_mem_congruenceSubgroup_two (pow_mem hg d) i j) hl e
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (orderOf_dvd_of_pow_eq_one h1)
  rw [hd] at this
  nlinarith [hl.two_le, Nat.pos_of_ne_zero hd0]

end ArtinAllFieldsProofs.CyclotomicLocalResidues
