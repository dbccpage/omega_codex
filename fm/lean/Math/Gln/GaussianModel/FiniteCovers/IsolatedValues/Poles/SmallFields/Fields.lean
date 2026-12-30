import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace FiniteCoverTheory.Isolation.Small
open Filter

structure Far where
  U : Ultrafilter ℕ
  le : U ≤ (atTop : Filter ℕ)

def bound (κ Λ : ℕ) : ℝ := 2 ^ Λ ^ κ

theorem bound_pos (κ Λ : ℕ) : 0 < bound κ Λ := pow_pos two_pos _

theorem bound_mono {a b Λ : ℕ} (h : 1 ≤ Λ) (l : a ≤ b) : bound a Λ ≤ bound b Λ := pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right h l)

namespace Far
variable (F : Far)

theorem ge (n : ℕ) : ∀ᶠ Λ in F.U, n ≤ Λ := F.le (eventually_ge_atTop n)

theorem two_le (κ : ℕ) : ∀ᶠ Λ in F.U, 2 ≤ bound κ Λ := (F.ge 1).mono fun _ h => by simpa [bound] using bound_mono h κ.zero_le

theorem mul_le (a b : ℕ) : ∀ᶠ Λ in F.U, bound a Λ * bound b Λ ≤ bound (a + b + 1) Λ := by
  filter_upwards [F.ge 2] with Λ h
  have p : Λ ^ a ≤ Λ ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have q : Λ ^ b ≤ Λ ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [bound, bound, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by rw [pow_succ]; linarith [Nat.mul_le_mul_left (Λ ^ (a + b)) h])

theorem slowly {X : Type} [Nonempty X] {P : ℕ → ℕ → X → Prop} (h : ∀ κ, ∀ᶠ Λ in F.U, ∃ c, ∀ j ≤ κ, P j Λ c) :
    ∃ c : ℕ → X, ∀ κ, ∀ᶠ Λ in F.U, P κ Λ (c Λ) := by
  classical
  have (Λ : ℕ) : ∃ c, ∀ κ ≤ Λ, (∃ c, ∀ j ≤ κ, P j Λ c) → P κ Λ c := by
    let G (κ) := ∃ c, ∀ j ≤ κ, P j Λ c
    exact ⟨Classical.epsilon fun c => ∀ j ≤ Nat.findGreatest G Λ, P j Λ c, fun κ l g =>
      Classical.epsilon_spec (Nat.findGreatest_spec (P := G) l g) κ (Nat.le_findGreatest l g)⟩
  choose c s using this
  exact ⟨c, fun κ => ((F.ge κ).and (h κ)).mono fun Λ h => s Λ κ h.1 h.2⟩

def moderate : Subalgebra ℝ (ℕ → ℝ) where
  carrier := {f | ∃ κ, ∀ᶠ Λ in F.U, |f Λ| ≤ bound κ Λ}
  mul_mem' := by
    rintro f g ⟨a, p⟩ ⟨b, q⟩
    use a + b + 1
    filter_upwards [p, q, F.mul_le a b] with Λ p q l
    exact (abs_mul _ _).trans_le ((mul_le_mul p q (abs_nonneg _) (bound_pos _ _).le).trans l)
  add_mem' := by
    rintro f g ⟨a, p⟩ ⟨b, q⟩
    use a + b + 1
    filter_upwards [p, q, F.mul_le a b, F.two_le a, F.two_le b] with Λ p q l u v
    exact (abs_add_le _ _).trans (by nlinarith)
  algebraMap_mem' x := by
    obtain ⟨n, l⟩ := pow_unbounded_of_one_lt |x| one_lt_two
    exact ⟨1, (F.ge n).mono fun Λ h => l.le.trans (pow_le_pow_right₀ one_le_two (by simpa))⟩

def null : Ideal F.moderate where
  carrier := {f | ∀ κ, ∀ᶠ Λ in F.U, bound κ Λ * |f.1 Λ| < 1}
  zero_mem' := by simp
  add_mem' {f g} p q κ := by
    filter_upwards [p (κ + 0 + 1), q (κ + 0 + 1), F.mul_le κ 0, F.two_le 0] with Λ p q l t
    have b := bound_pos κ Λ
    have l : bound κ Λ * 2 ≤ bound (κ + 0 + 1) Λ := by nlinarith
    refine (mul_le_mul_of_nonneg_left (abs_add_le (f.1 Λ) (g.1 Λ)) b.le).trans_lt ?_
    nlinarith [abs_nonneg (f.1 Λ), abs_nonneg (g.1 Λ)]
  smul_mem' f g q κ := by
    obtain ⟨a, p⟩ := f.2
    filter_upwards [p, q (κ + a + 1), F.mul_le κ a] with Λ p q l
    have b := bound_pos κ Λ
    change _ * |f.1 Λ * g.1 Λ| < 1
    grw [abs_mul, ← mul_assoc, p, l]
    exact q

theorem large {f : F.moderate} (h : f ∉ F.null) : ∃ κ, ∀ᶠ Λ in F.U, 1 ≤ bound κ Λ * |f.1 Λ| :=
  (not_forall.1 h).imp fun _ h => (Ultrafilter.eventually_not.2 h).mono fun _ => not_lt.1

instance : F.null.IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J f le n m => ?_⟩
  · obtain ⟨Λ, h⟩ := (h 0).exists
    simp [bound] at h
  obtain ⟨κ, h⟩ := F.large n
  have z : ∀ᶠ Λ in F.U, f.1 Λ ≠ 0 := h.mono fun Λ h z => by norm_num [z] at h
  let g : F.moderate := ⟨f.1⁻¹, κ, by
    filter_upwards [h, z] with Λ h z
    rwa [Pi.inv_apply, abs_inv, inv_le_iff_one_le_mul₀ (abs_pos.2 z)]⟩
  have : 1 - g * f ∈ F.null := fun κ => z.mono fun Λ z => by simp [g, z]
  simpa using J.add_mem (le this) (J.mul_mem_left g m)

abbrev L : Type := F.moderate ⧸ F.null

instance : Field F.L := Ideal.Quotient.field F.null

def res : F.moderate →ₐ[ℝ] F.L := Ideal.Quotient.mkₐ ℝ F.null

theorem res_eq_zero {f : F.moderate} : F.res f = 0 ↔ ∀ κ, ∀ᶠ Λ in F.U, bound κ Λ * |f.1 Λ| < 1 := Ideal.Quotient.eq_zero_iff_mem (I := F.null)

theorem res_surjective : Function.Surjective F.res := Ideal.Quotient.mk_surjective

def rep : F.L → F.moderate := Function.surjInv F.res_surjective

@[simp] theorem res_rep (x : F.L) : F.res (F.rep x) = x := Function.surjInv_eq _ x

theorem short_self (κ : ℕ) : ∀ᶠ Λ : ℕ in F.U, |(Λ : ℤ)| ^ κ ≤ 2 ^ Λ := by
  filter_upwards [F.le (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) κ one_lt_two).eventuallyLE] with Λ h
  have : (Λ : ℝ) ^ κ ≤ 2 ^ Λ := by simpa using h
  exact_mod_cast this

theorem short_mul {f g : ℕ → ℤ} (p : ∀ κ, ∀ᶠ Λ in F.U, |f Λ| ^ κ ≤ 2 ^ Λ) (q : ∀ κ, ∀ᶠ Λ in F.U, |g Λ| ^ κ ≤ 2 ^ Λ) (κ : ℕ) :
    ∀ᶠ Λ in F.U, |f Λ * g Λ| ^ κ ≤ 2 ^ Λ := by
  filter_upwards [p (κ * 2), q (κ * 2)] with Λ p q
  rw [pow_mul] at p q
  rw [abs_mul, mul_pow]
  nlinarith [sq_nonneg (|f Λ| ^ κ - |g Λ| ^ κ)]

def short : Subring (ℕ → ℤ) where
  carrier := {c | ∀ κ : ℕ, ∀ᶠ Λ in F.U, |c Λ| ^ κ ≤ 2 ^ Λ}
  mul_mem' := F.short_mul
  one_mem' κ := .of_forall fun Λ => by simpa using one_le_pow₀ one_le_two
  zero_mem' κ := (F.short_self κ).mono fun Λ h => le_trans (by gcongr ?_ ^ _; simp) h
  neg_mem' := by simp
  add_mem' {f g} p q κ := by
    filter_upwards [F.short_mul F.short_self p κ, F.short_mul F.short_self q κ, F.ge 2] with Λ p q t
    have a := abs_add_le (f Λ) (g Λ)
    rw [abs_mul, Nat.abs_cast] at p q
    rcases le_total |g Λ| |f Λ| with l | l
    · exact (pow_le_pow_left₀ (abs_nonneg _) (a.trans (by nlinarith [abs_nonneg (f Λ)])) _).trans p
    · exact (pow_le_pow_left₀ (abs_nonneg _) (a.trans (by nlinarith [abs_nonneg (g Λ)])) _).trans q

def real : F.short →+* F.moderate :=
  (((Int.castRingHom ℝ).compLeft ℕ).comp F.short.subtype).codRestrict F.moderate fun c =>
    ⟨1, (c.2 1).mono fun Λ h => by
      change |(c.1 Λ : ℝ)| ≤ 2 ^ Λ ^ 1
      rw [pow_one] at h ⊢
      exact_mod_cast h⟩

@[simp] theorem real_apply (c : F.short) (Λ : ℕ) : (F.real c).1 Λ = c.1 Λ := rfl

def int : F.short →+* F.L := F.res.toRingHom.comp F.real

@[simp] theorem res_real (c : F.short) : F.res (F.real c) = F.int c := rfl

theorem int_eq_zero {c : F.short} : F.int c = 0 ↔ ∀ᶠ Λ in F.U, c.1 Λ = 0 := by
  refine F.res_eq_zero.trans ⟨fun h => (h 0).mono fun Λ h => ?_, fun h κ => h.mono fun Λ h => by simp [h]⟩
  have : |(c.1 Λ : ℝ)| < 1 := by simp [bound] at h; linarith
  exact Int.abs_lt_one_iff.1 (mod_cast this)

def k : Subfield F.L := .closure F.int.range

theorem int_mem (c : F.short) : F.int c ∈ F.k := Subfield.subset_closure ⟨c, rfl⟩

theorem denominator {ι : Type} [Fintype ι] (a : ι → F.k) :
    ∃ (q : F.short) (c : ι → F.short), F.int q ≠ 0 ∧ ∀ i, F.int (c i) = F.int q * a i := by
  classical
  have (i : ι) : ∃ p q, F.int q ≠ 0 ∧ F.int p = F.int q * a i := by
    have := Subfield.mem_closure_iff.1 (a i).2
    rw [Subring.closure_eq] at this
    obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, e⟩ := this
    by_cases z : F.int q = 0
    · exact ⟨0, 1, by simp, by simp [← e, z]⟩
    · exact ⟨p, q, z, by rw [← e, mul_div_cancel₀ _ z]⟩
  choose p q z e using this
  refine ⟨∏ i, q i, fun i => (∏ j ∈ Finset.univ.erase i, q j) * p i, ?_, fun i => ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => z i
  · rw [map_mul, e, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

instance : Uncountable F.k := by
  let c (y : ℝ) : F.short := ⟨fun Λ => ⌊y * Λ⌋, fun κ => by
    obtain ⟨n, l⟩ := exists_nat_ge |y|
    filter_upwards [F.short_mul F.short_self F.short_self κ, F.ge n] with Λ h g
    have b := abs_le.1 (l.trans (Nat.cast_le.2 g))
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs (Int.floor_le_iff.2 ?_) (neg_le.1 (Int.le_floor.2 ?_))) _).trans h <;>
      push_cast <;> nlinarith [Λ.cast_nonneg (α := ℝ)]⟩
  refine Function.Injective.uncountable (f := fun y => ⟨_, F.int_mem (c y)⟩) fun y z e => by_contra fun n => ?_
  have e : F.int (c y - c z) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val e
  have t := (tendsto_natCast_atTop_atTop.const_mul_atTop (abs_sub_pos.2 n)).mono_left F.le
  obtain ⟨Λ, e, l⟩ := ((F.int_eq_zero.1 e).and (t.eventually_ge_atTop 1)).exists
  have := Int.abs_sub_lt_one_of_floor_eq_floor (sub_eq_zero.1 e)
  rw [← sub_mul, abs_mul, Nat.abs_cast] at this
  exact this.not_ge l

end Far
end FiniteCoverTheory.Isolation.Small
