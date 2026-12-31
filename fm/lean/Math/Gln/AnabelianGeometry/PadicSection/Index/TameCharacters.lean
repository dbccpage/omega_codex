import Gln.AnabelianGeometry.PadicSection.Index.LocalDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.Tame
open scoped IntermediateField

variable {p : ℕ} [Fact p.Prime]

theorem exists_isCoprime_mul_eq (m n : ℤ) : ∃ i j : ℤ, IsCoprime i j ∧ m * i = n * j := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨1, 0, isCoprime_one_left, by simp⟩
  obtain ⟨d, j, i, -, h, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n hm)
  exact ⟨i, j, (Int.isCoprime_iff_gcd_eq_one.2 h).symm, by ring⟩

section Norm
variable {x y : PadicAlgCl p}

theorem norm_map (σ : AbsGalois p) (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv σ x).symm

theorem norm_natCast_prime {l : ℕ} (hl : l.Prime) (hp : l ≠ p) : ‖(l : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes Fact.out hl).2 hp.symm

theorem norm_eq_one_of_near (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  simpa [hx.le] using
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using hx.ne)

theorem near_div (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x / y - 1‖ < 1 := by
  have h := norm_eq_one_of_near hy
  rw [div_sub_one (by rintro rfl; simp at h), norm_div, h, div_one, ← sub_add_sub_cancel x 1 y]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx (by rwa [norm_sub_rev]))

theorem near_zpow (hx : ‖x - 1‖ < 1) (n : ℤ) : ‖x ^ n - 1‖ < 1 := by
  have h0 : x ≠ 0 := by rintro rfl; simp at hx
  induction n with
  | zero => simp
  | succ n ih => simpa [zpow_add_one₀ h0] using near_div ih (near_div (x := 1) (by simp) hx)
  | pred n ih => rw [zpow_sub_one₀ h0]; exact near_div ih hx

theorem exists_pow_near (hx : ‖x‖ = 1) : ∃ m : ℕ, 0 < m ∧ ‖x ^ m - 1‖ < 1 := by
  let E := ℚ_[p]⟮x⟯.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  let u (n : ℕ) : E := ⟨x ^ n, pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] x) n⟩
  obtain ⟨_, -, φ, hφ, h⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq (x := u)
    fun n => by simp [u, hx]
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 h.cauchySeq 1 one_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (hφ n.lt_add_one)
  have h1 : dist (x ^ φ (n + 1)) (x ^ φ n) < 1 := hn (n + 1) n.le_succ
  rw [dist_eq_norm, hm, add_assoc, pow_add, ← mul_sub_one] at h1
  exact ⟨m + 1, m.succ_pos, by simpa [hx] using h1⟩

theorem exists_near_root {m : ℕ} (hm : 0 < m) {ξ : PadicAlgCl p} (hξ : IsPrimitiveRoot ξ m)
    (hx : ‖x ^ m - 1‖ < 1) : ∃ i : ℤ, ‖x / ξ ^ i - 1‖ < 1 := by
  have h := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod hξ hm (one_pow m))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, mul_one] at h
  by_contra! hi
  rw [h, norm_prod] at hx
  refine hx.not_ge (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le)
    le_rfl fun i _ => ?_)
  simpa [div_sub_one (pow_ne_zero i (hξ.ne_zero hm.ne')),
    (hξ.isOfFinOrder hm.ne').norm_eq_one] using hi i

theorem exists_isCoprime_near (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ i j : ℤ, IsCoprime i j ∧ ‖x ^ i / y ^ j - 1‖ < 1 := by
  obtain ⟨m, hm, hx⟩ := exists_pow_near hx
  obtain ⟨n, hn, hy⟩ := exists_pow_near hy
  have hmn := Nat.mul_pos hm hn
  have : NeZero (m * n) := ⟨hmn.ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (m * n)
  obtain ⟨r, hr⟩ := exists_near_root (x := x) hmn hξ (by simpa [pow_mul] using near_zpow hx n)
  obtain ⟨s, hs⟩ := exists_near_root (x := y) hmn hξ (by simpa [pow_mul'] using near_zpow hy m)
  obtain ⟨i, j, hij, h⟩ := exists_isCoprime_mul_eq r s
  refine ⟨i, j, hij, ?_⟩
  have := near_div (near_zpow hr i) (near_zpow hs j)
  rwa [div_zpow, div_zpow, ← zpow_mul, ← zpow_mul, h,
    div_div_div_cancel_right₀ (zpow_ne_zero _ (hξ.ne_zero hmn.ne'))] at this

theorem exists_norm_pow_eq (hx : x ≠ 0) : ∃ (d : ℕ) (m : ℤ), d ≠ 0 ∧ ‖x‖ ^ d = (p : ℝ) ^ m := by
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x
  have hd := (minpoly.natDegree_pos hi).ne'
  refine ⟨_, _, hd, Eq.trans ?_ (Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero hi hx))⟩
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) hd]

theorem exists_isCoprime_norm (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ i j : ℤ, IsCoprime i j ∧ ‖x ^ i / y ^ j‖ = 1 := by
  obtain ⟨d, m, hd, hm⟩ := exists_norm_pow_eq hx
  obtain ⟨e, n, he, hn⟩ := exists_norm_pow_eq hy
  obtain ⟨i, j, hij, h⟩ := exists_isCoprime_mul_eq (m * e) (n * d)
  refine ⟨i, j, hij, ?_⟩
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (zpow_ne_zero _ hy))]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (mul_ne_zero hd he)).1 ?_
  have key : (‖x‖ ^ d) ^ (e * i) = (‖y‖ ^ e) ^ (d * j) := by
    rw [hm, hn, ← zpow_mul, ← zpow_mul, ← mul_assoc, h, mul_assoc]
  simp only [norm_zpow, ← zpow_natCast, ← zpow_mul, Nat.cast_mul] at key ⊢
  convert key using 2 <;> ring

end Norm

variable {l : ℕ} {Γ : Subgroup (AbsGalois p)} (ψ : AddChar (ZMod l) (PadicAlgCl p))

def IsRadical (a : Γ → ZMod l) (α : PadicAlgCl p) : Prop := ∀ σ : Γ, σ.1 α = ψ (a σ) * α

variable (Γ) in
def unramified : AddSubgroup (Γ → ZMod l) where
  carrier := {a | ∃ α, ‖α‖ = 1 ∧ IsRadical ψ a α}
  zero_mem' := ⟨1, norm_one, fun σ => by simp⟩
  add_mem' := fun ⟨α, hα, ha⟩ ⟨β, hβ, hb⟩ => ⟨α * β, by simp [hα, hβ], fun σ => by
    rw [map_mul, ha, hb, Pi.add_apply, ψ.map_add_eq_mul, mul_mul_mul_comm]⟩
  neg_mem' := fun ⟨α, hα, ha⟩ => ⟨α⁻¹, by simp [hα], fun σ => by
    rw [map_inv₀, ha, Pi.neg_apply, ψ.map_neg_eq_inv, mul_inv]⟩

variable {ψ} {a b : Γ → ZMod l} {α β : PadicAlgCl p}

theorem IsRadical.div (ha : IsRadical ψ a α) (hb : IsRadical ψ b β) : IsRadical ψ (a - b) (α / β) :=
  fun σ => by rw [map_div₀, ha, hb, Pi.sub_apply, ψ.map_sub_eq_div, mul_div_mul_comm]

theorem IsRadical.zpow (ha : IsRadical ψ a α) (n : ℤ) : IsRadical ψ (n • a) (α ^ n) :=
  fun σ => by rw [map_zpow₀, ha, Pi.smul_apply, ψ.map_zsmul_eq_zpow, mul_zpow]

theorem IsRadical.exists_isCoprime (ha : IsRadical ψ a α) (hb : IsRadical ψ b β) (hα : α ≠ 0)
    (hβ : β ≠ 0) : ∃ i j : ℤ, IsCoprime i j ∧ i • a - j • b ∈ unramified Γ ψ := by
  obtain ⟨i, j, hij, h⟩ := exists_isCoprime_norm hα hβ
  exact ⟨i, j, hij, _, h, (ha.zpow i).div (hb.zpow j)⟩

variable [Fact l.Prime]

theorem IsRadical.eq_zero (hp : l ≠ p) (hψ : ψ.IsPrimitive) (ha : IsRadical ψ a α)
    (hα : ‖α - 1‖ < 1) : a = 0 := by
  funext σ
  have h1 := near_div (x := σ.1 α) (by rwa [← norm_map σ.1, map_sub, map_one] at hα) hα
  rw [ha, mul_div_cancel_right₀ _ (by rintro rfl; simp at hα)] at h1
  by_contra h0
  obtain ⟨x, -, hx⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
    fun x : ZMod l => ψ (x * a σ) - 1
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  rw [Finset.sum_sub_distrib, AddChar.sum_mulShift _ hψ, ← zsmul_eq_mul, ψ.map_zsmul_eq_zpow] at hx
  simpa [show a σ ≠ 0 from h0, norm_natCast_prime Fact.out hp] using hx.trans_lt (near_zpow h1 n)

theorem exists_isCoprime_of_unramified (hp : l ≠ p) (hψ : ψ.IsPrimitive) (ha : a ∈ unramified Γ ψ)
    (hb : b ∈ unramified Γ ψ) : ∃ i j : ℤ, IsCoprime i j ∧ i • a = j • b := by
  obtain ⟨α, hα, ha⟩ := ha
  obtain ⟨β, hβ, hb⟩ := hb
  obtain ⟨i, j, hij, h⟩ := exists_isCoprime_near hα hβ
  exact ⟨i, j, hij, sub_eq_zero.1 (((ha.zpow i).div (hb.zpow j)).eq_zero hp hψ h)⟩

theorem exists_isRadical_norm_eq (hp : l ≠ p) (hψ : ψ.IsPrimitive)
    (hfix : ∀ (σ : Γ) x, σ.1 (ψ x) = ψ x) (ha : IsCharacter a) (hs : Function.Surjective a)
    {w : PadicAlgCl p} (hw : ∀ σ : Γ, a σ = 0 → σ.1 w = w) :
    ∃ (n : ℤ) (α : PadicAlgCl p), ‖α‖ = ‖w‖ ∧ IsRadical ψ (n • a) α := by
  choose s hs using hs
  have hW (σ : Γ) : σ.1 w = (s (a σ)).1 w := by
    have h := ha.2 (s (a σ)) ((s (a σ))⁻¹ * σ)
    rw [mul_inv_cancel_left, hs, left_eq_add] at h
    simpa using congrArg (s (a σ)).1 (hw _ h)
  let R (i : ZMod l) := ∑ x, ψ (i * -x) * (s x).1 w
  have hsum : ∑ i, R i = l * w := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, AddChar.sum_mulShift _ hψ]
    simp [hw _ (hs 0)]
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty R
  rw [hsum, norm_mul, norm_natCast_prime Fact.out hp, one_mul] at hi
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
  refine ⟨n, R n, hi.antisymm' ?_, fun σ => ?_⟩
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun x _ => by
      rw [norm_mul, ψ.norm_apply, one_mul, norm_map]
  · rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (a σ)) _ _ fun x => ?_
    have h : σ.1 ((s x).1 w) = (s (a σ + x)).1 w := by simpa [ha.2, hs] using hW (σ * s x)
    rw [map_mul, hfix, h, ← mul_assoc, ← ψ.map_add_eq_mul]
    congr 2
    simp only [Pi.smul_apply, Equiv.coe_addLeft]
    ring

end MainClauses.AnabelianReciprocity.PadicSection.Index.Tame
