import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Isogeny

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ} {τ : Matrix n n ℂ}

def standardTheta (ψ : ℚ_[p] → ℂ) (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ_[p]) : ℂ :=
  ∑' m : n → ℤ, letI v : n → ℚ := fun i => m i - fract (y (.inr i))
    e ((fun i => (v i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (v i : ℂ)) / 2) *
      ψ (∑ i, ((v i : ℚ_[p]) + y (.inr i) / 2) * y (.inl i))

namespace Series
variable {x y : ℚ_[p]}

theorem integral_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 := (PadicInt.subring p).add_mem hx hy

theorem integral_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := (PadicInt.subring p).sub_mem hx hy

theorem integral_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := (PadicInt.subring p).mul_mem hx hy

theorem integral_natCast (k : ℕ) : ‖(k : ℚ_[p])‖ ≤ 1 := natCast_mem (PadicInt.subring p) k

theorem integral_sum {ι : Type*} [Fintype ι] {f : ι → ℚ_[p]} (h : ∀ i, ‖f i‖ ≤ 1) : ‖∑ i, f i‖ ≤ 1 :=
  (PadicInt.subring p).sum_mem fun i _ => h i

theorem integral_of_eq (hx : ‖x‖ ≤ 1) (h : y = x) : ‖y‖ ≤ 1 := h ▸ hx

theorem integral_congr (h : ‖x - y‖ ≤ 1) : ‖x‖ ≤ 1 ↔ ‖y‖ ≤ 1 :=
  ⟨fun hx => by simpa using integral_sub hx h, fun hy => by simpa using integral_add h hy⟩

theorem sum_residues {Q N : ℕ} [NeZero Q] (hQ : Q = p ^ N) (x : ℚ_[p]) (c : ℂ) :
    ∑ j : ZMod Q, (if ‖(x - j.val) / Q‖ ≤ 1 then c else 0) = if ‖x‖ ≤ 1 then c else 0 := by
  have h0 : (Q : ℚ_[p]) ≠ 0 := NeZero.ne _
  split_ifs with hx
  · subst hQ
    obtain ⟨x, rfl⟩ : ∃ z : ℤ_[p], x = z := ⟨⟨x, hx⟩, rfl⟩
    have (j : ZMod (p ^ N)) : ‖(x - j.val : ℚ_[p]) / (p ^ N : ℕ)‖ ≤ 1 ↔ PadicInt.toZModPow N x = j := by
      rw [norm_div, div_le_one (norm_pos_iff.2 h0), Nat.cast_pow, Padic.norm_p_pow]
      refine (PadicInt.norm_le_pow_iff_mem_span_pow (x - (j.val : ℤ_[p])) N).trans ?_
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
        sub_eq_zero]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · refine Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hx ?_
    exact integral_of_eq (integral_add (integral_mul h (integral_natCast Q)) (integral_natCast j.val))
      (by field_simp; ring)

theorem inv_mem_awayInt {Q N : ℕ} [NeZero Q] (hQ : Q = p ^ N) : (Q : ℚ)⁻¹ ∈ awayInt p :=
  ⟨N, 1, by simp [hQ, NeZero.ne p]⟩

end Series
open Series

def IsUnramifiedChar (ψ : ℚ_[p] → ℂ) : Prop := ∃ ν : ℤ_[p]ˣ, ∀ t, ψ t = stdChar p ((ν : ℤ_[p]) * t)

omit [DecidableEq n] in
theorem IsThetaNull.isUnramifiedChar (h : IsThetaNull ψ ϑ) : IsUnramifiedChar ψ :=
  let ⟨_, _, _, ⟨ν, _, h⟩, _⟩ := h
  ⟨ν, h⟩

namespace IsUnramifiedChar
variable (hψ : IsUnramifiedChar ψ) {x y : ℚ_[p]}
include hψ

protected theorem map_add (x y : ℚ_[p]) : ψ (x + y) = ψ x * ψ y := by
  obtain ⟨ν, h⟩ := hψ
  simp only [h, mul_add, AddChar.map_add_eq_mul]

theorem eq_one_iff : ψ x = 1 ↔ ‖x‖ ≤ 1 := by
  obtain ⟨ν, h⟩ := hψ
  simp [h, stdChar_eq_one_iff]

protected theorem map_zero : ψ 0 = 1 := hψ.eq_one_iff.2 (by simp)

theorem eq_of_sub (h : ‖x - y‖ ≤ 1) : ψ x = ψ y := by
  rw [← sub_add_cancel x y, hψ.map_add, hψ.eq_one_iff.2 h, one_mul]

protected theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.cons_induction <;> simp [hψ.map_zero, hψ.map_add, *]

theorem map_natCast_mul (k : ℕ) (x : ℚ_[p]) : ψ (k * x) = ψ x ^ k := by
  simpa using hψ.map_sum (.range k) fun _ => x

theorem isOfFinOrder (x : ℚ_[p]) : IsOfFinOrder (ψ x) := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ j, NeZero.pos _, ?_⟩
  rw [← hψ.map_natCast_mul, hψ.eq_one_iff, norm_mul, Nat.cast_pow, Padic.norm_p_pow, _root_.zpow_neg,
    zpow_natCast]
  exact inv_mul_le_one_of_le₀ hj.le (by positivity)

theorem sum_eq {Q : ℕ} [NeZero Q] (h : ‖Q * x‖ ≤ 1) :
    ∑ k : ZMod Q, ψ (k.val * x) = if ‖x‖ ≤ 1 then (Q : ℂ) else 0 := by
  simp only [hψ.map_natCast_mul]
  split_ifs with hx
  · simp [hψ.eq_one_iff.2 hx]
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne Q)
  refine (Fin.sum_univ_eq_sum_range (ψ x ^ ·) Q.succ).trans ?_
  rw [geom_sum_eq (hψ.eq_one_iff.not.2 hx), ← hψ.map_natCast_mul, hψ.eq_one_iff.2 h, sub_self, zero_div]

omit [DecidableEq n] in
theorem eq_withChar (ϑ : (n ⊕ n → ℚ_[p]) → ℂ) (y : n ⊕ n → ℚ_[p]) :
    ϑ y = ψ (splitForm y / 2) * withChar ψ ϑ (fun i => -y (.inr i)) fun i => y (.inl i) := by
  rw [withChar, ← mul_assoc, ← hψ.map_add, hψ.eq_one_iff.2, one_mul]
  · congr 1
    ext (i | i) <;> simp
  · simp [splitForm, dotProduct, mul_comm, neg_div]

end IsUnramifiedChar

omit [DecidableEq n]

def testFunction (ψ : ℚ_[p] → ℂ) (a b x : n → ℚ_[p]) : ℂ :=
  if ∀ i, ‖x i - a i‖ ≤ 1 then ψ (x ⬝ᵥ b) else 0

theorem testFunction_eq_prod (hψ : IsUnramifiedChar ψ) (a b x : n → ℚ_[p]) :
    testFunction ψ a b x = ∏ i, if ‖x i - a i‖ ≤ 1 then ψ (x i * b i) else 0 := by
  rw [Fintype.prod_ite_zero, testFunction, dotProduct, hψ.map_sum]

namespace Series

def weight (τ : Matrix n n ℂ) (v : n → awayInt p) : ℂ :=
  e ((fun i => ((v i : ℚ) : ℂ)) ⬝ᵥ τ *ᵥ (fun i => ((v i : ℚ) : ℂ)) / 2)

omit [Fintype n] in
theorem smul_mem (hτ : τ ∈ upperHalfSpace n) {c : ℝ} (hc : 0 < c) : (c : ℂ) • τ ∈ upperHalfSpace n := by
  have : ((c : ℂ) • τ).map Complex.im = c • τ.map Complex.im := by ext; simp
  exact ⟨hτ.1.smul _, this ▸ hτ.2.smul hc⟩

omit [Fintype n] in
theorem sq_smul_mem (hτ : τ ∈ upperHalfSpace n) : (p : ℂ) ^ 2 • τ ∈ upperHalfSpace n := by
  have h : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have := smul_mem hτ (pow_pos h 2)
  rwa [Complex.ofReal_pow, Complex.ofReal_natCast] at this

omit [Fintype n] in
theorem inv_sq_smul_mem (hτ : τ ∈ upperHalfSpace n) : ((p : ℂ) ^ 2)⁻¹ • τ ∈ upperHalfSpace n := by
  have h : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have := smul_mem hτ (inv_pos.2 (pow_pos h 2))
  rwa [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast] at this

theorem withChar_smul (κ : ℂ) (a b : n → ℚ_[p]) : withChar ψ (κ • ϑ) a b = κ * withChar ψ ϑ a b :=
  mul_left_comm ..

theorem descend_smul [DecidableEq n] (κ : ℂ) : descend ψ (κ • ϑ) = κ • descend ψ ϑ := by
  ext y
  simp only [descend, withChar_smul, mul_left_comm _ κ, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

theorem ascend_smul [DecidableEq n] (κ : ℂ) : ascend ψ (κ • ϑ) = κ • ascend ψ ϑ := by
  ext y
  simp only [ascend, withChar_smul, mul_left_comm _ κ, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

theorem hasSum_withChar (hψ : IsUnramifiedChar ψ) (hτ : τ ∈ upperHalfSpace n) (a b : n → ℚ_[p]) :
    HasSum (fun v : n → awayInt p => weight τ v * testFunction ψ a b fun i => (v i : ℚ))
      (withChar ψ (standardTheta ψ τ) a b) := by
  classical
  let f (m : n → ℤ) (i : n) : awayInt p :=
    ⟨m i - fract (-a i), sub_mem (intCast_mem _ _) (fract_mem _)⟩
  have hf : f.Injective := fun m m' h => funext fun i => by simpa [f] using congrFun h i
  have hm (m : n → ℤ) (i : n) : ‖((f m i : ℚ) : ℚ_[p]) - a i‖ ≤ 1 :=
    integral_of_eq (integral_add (Padic.norm_int_le_one (m i)) (norm_sub_fract (-a i)))
      (by simp only [f]; push_cast; ring)
  rw [← hf.hasSum_iff]
  · simp only [Function.comp_def, testFunction, hm, implies_true, ite_true]
    refine (Summable.hasSum_iff (.of_norm ?_)).2 ?_
    · refine (summable_gaussian hτ fun i => -fract (-a i)).congr fun m => ?_
      simp [(hψ.isOfFinOrder _).norm_eq_one, weight, f, sub_eq_add_neg]
    rw [withChar, standardTheta, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [mul_left_comm, ← hψ.map_add]
    refine congrArg (fun t => weight τ (f m) * ψ t) ?_
    simp only [dotProduct, Finset.sum_div, ← Finset.sum_add_distrib, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, f]
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine fun v hv => mul_eq_zero_of_right _ (ite_eq_right fun h => hv ?_)
    choose m hm using fun i => exists_int_of_norm_le_one (add_mem (v i).2 (fract_mem (-a i)))
      (integral_of_eq (integral_sub (h i) (norm_sub_fract (-a i))) (by push_cast; ring))
    exact ⟨m, funext fun i => Subtype.ext (by simp [f, ← hm])⟩

theorem hasSum_withChar_scale (hψ : IsUnramifiedChar ψ) (hτ : τ ∈ upperHalfSpace n) (a b : n → ℚ_[p]) :
    HasSum (fun v : n → awayInt p =>
      weight ((p : ℂ) ^ 2 • τ) v * testFunction ψ a b fun i => p * ((v i : ℚ) : ℚ_[p]))
      (withChar ψ (standardTheta ψ τ) a b) := by
  let u : (awayInt p)ˣ := .mkOfMulEqOne p ⟨_, inv_mem_awayInt (pow_one p).symm⟩
    (Subtype.ext (by simp [NeZero.ne p]))
  refine ((Equiv.piCongrRight fun _ => u.mulLeft).hasSum_iff.2
    (hasSum_withChar hψ hτ a b)).congr_fun fun v => ?_
  simp only [weight, dotProduct, mulVec, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, u,
    Function.comp_apply, Equiv.piCongrRight_apply, Pi.map_apply, Units.mulLeft_apply,
    Units.val_mkOfMulEqOne]
  push_cast
  refine congrArg (fun t => e (t / 2) * _) ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Series

end MainClauses.AnabelianReciprocity.Forms.Siegel
