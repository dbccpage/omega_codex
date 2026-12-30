import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.RingMaps
later_mathlib

open Set ModP ModP.DigitProfile
open scoped NNReal

noncomputable section

namespace FiltrationCone

variable {σ : Type} {a c : σ → DigitProfile} {k : σ} {i j n : ℕ} {q t μ : ℝ}
  {G : Set ℝ} {M : Multiset ℕ}

variable (a c) in
structure AddsDigitOn (G : Set ℝ) : Prop where
  interlaced : ∀ k, Interlaced (a k) (c k)
  le_add : ∀ k i, ∀ μ > (0 : ℝ), (a k i μ : ℝ) ≤ c k i μ + μ
  mem : ∀ {k i μ}, a k i μ ≠ c k i μ → μ ∈ G

theorem AddsDigitOn.le (h : AddsDigitOn a c G) : c ≤ a := fun k => (h.interlaced k).le

abbrev period (q t : ℝ) (i : ℕ) : Set ℝ := Ioc (q ^ i * t) (q * (q ^ i * t))

def periodIndex (p : ℕ) (t μ : ℝ) : ℕ := Nat.clog p ⌈μ / t⌉₊ - 1

def periodCount (p : ℕ) (t : ℝ) (M : Multiset ℕ) (μ : ℝ) : ℕ :=
  if t < μ then M.count (periodIndex p t μ) else 0

structure Frobenius (σ : Type) (p : ℕ) where
  c : Equiv.Perm σ
  one_lt : 1 < p

def Frobenius.ofMul {Γ : Type} [Group Γ] (p : ℕ) [Fact p.Prime] (ι : Type) (c : Γ) :
    Frobenius (ι × Γ) p :=
  ⟨(Equiv.refl ι).prodCongr (MulAction.toPerm c), (Fact.out : p.Prime).one_lt⟩

namespace Frobenius

variable {p : ℕ} (φ : Frobenius σ p)
include φ

theorem one_lt_cast : (1 : ℝ) < p := mod_cast φ.one_lt

theorem pow_pos (j : ℕ) : (0 : ℝ) < p ^ j := by positivity [φ.one_lt]

variable (t) in
def alongOrbits [Finite σ] (γ : σ → Profile) (k : σ) : Profile where
  val μ := γ ((φ.c ^ periodIndex p t μ) k) (μ / p ^ periodIndex p t μ)
  property.left := by
    have onPeriod (i : ℕ) : Measurable fun μ : ℝ => γ ((φ.c ^ i) k) (μ / p ^ i) := by fun_prop
    have index : Measurable fun μ => (μ, periodIndex p t μ) := by
      unfold periodIndex
      fun_prop
    exact (measurable_from_prod_countable_left
      (f := fun x : ℝ × ℕ => γ ((φ.c ^ x.2) k) (x.1 / p ^ x.2)) onPeriod).comp index
  property.right :=
    (Profile.exists_uniform_bound_of_finite γ).imp fun _ le => forall_mem_range.2 fun _ => le _ _

variable (ht : 0 < t)
include ht

theorem mem_period_iff : μ ∈ period p t i ↔ t < μ ∧ periodIndex p t μ = i := by
  have above (i : ℕ) : p ^ i * t < μ ↔ i < Nat.clog p ⌈μ / t⌉₊ := by
    simp [Nat.lt_clog_iff_pow_lt φ.one_lt, Nat.lt_ceil, lt_div_iff₀ ht]
  have first : t < μ ↔ 0 < Nat.clog p ⌈μ / t⌉₊ := by simpa using above 0
  rw [mem_Ioc, ← not_lt, ← mul_assoc, ← pow_succ', above, above, first, periodIndex]
  omega

theorem isIndicatorSum_periodCount : IsIndicatorSum p M.card (periodCount p t M) := by
  induction M using Multiset.induction with
  | empty => simpa only [show periodCount p t 0 = 0 from funext (by simp [periodCount])] using .zero
  | cons i M ih =>
    have cons : periodCount p t (i ::ₘ M) = periodCount p t M + (period p t i).indicator 1 := by
      ext μ
      by_cases lt : t < μ <;>
        simp [periodCount, Set.indicator_apply, φ.mem_period_iff ht,
          Multiset.count_cons, lt, -mem_Ioc]
    simpa only [cons, Multiset.card_cons] using ih.succ (mul_pos (φ.pow_pos i) ht)

def periodDigits (M : Multiset ℕ) : DigitProfile :=
  ofCount _ (φ.isIndicatorSum_periodCount (M := M) ht).measurable

theorem periodDigits_apply :
    φ.periodDigits ht M j μ = if t < μ ∧ j < M.count (periodIndex p t μ) then 1 else 0 := by
  grind [periodDigits, ofCount_apply, periodCount]

@[gcongr] theorem periodDigits_mono {M'} (le : M ≤ M') :
    φ.periodDigits ht M ≤ φ.periodDigits ht M' := fun j μ => by
  grind [periodDigits_apply, Multiset.count_le_of_le (periodIndex p t μ) le, zero_le]

theorem eqOneOnSupport_periodDigits (inside : ∀ k, (a k).IsSupportedIn n t (p * t))
    (le : n ≤ M.count 0) : EqOneOnSupport (φ.periodDigits ht M) a := fun k j μ ne => by
  have first := (φ.mem_period_iff ht (i := 0)).1 (by simpa using (inside k ne).2)
  simp [periodDigits_apply, first, (inside k ne).1.trans_le le]

variable [Finite σ] {γ δ : σ → Profile}

def weightedDigits (M : Multiset ℕ) : (σ → Profile) →ₗ[ℝ≥0] σ → DigitProfile where
  toFun γ k := ⟨fun j => φ.alongOrbits t γ k * φ.periodDigits ht M j,
    fun _ _ le μ => mul_le_mul_right ((φ.periodDigits ht M).antitone le μ) _⟩
  map_add' _ _ := funext fun _ => ext fun _ => add_mul (φ.alongOrbits t _ _) (φ.alongOrbits t _ _) _
  map_smul' s _ := funext fun _ => ext fun _ => Profile.ext fun _ => mul_assoc s _ _

local notation "𝐍" => φ.weightedDigits ht

theorem weightedDigits_apply : letI i := periodIndex p t μ
    𝐍 M γ k j μ = γ ((φ.c ^ i) k) (μ / p ^ i) * φ.periodDigits ht M j μ := rfl

theorem weightedDigits_one : 𝐍 M 1 = fun _ => φ.periodDigits ht M := by
  ext
  simp [weightedDigits_apply]

@[simp] theorem weightedDigits_zero : 𝐍 0 γ = 0 := by
  ext
  simp [weightedDigits_apply, periodDigits_apply]

theorem weightedDigits_mono {M'} (le : M ≤ M') (le' : γ ≤ δ) : 𝐍 M γ ≤ 𝐍 M' δ :=
  fun _ j μ => mul_le_mul' (le' _ _) (φ.periodDigits_mono ht le j μ)

variable {φ ht}

theorem weightedDigits_apply_of_mem (mem : μ ∈ period p t i) :
    𝐍 M γ k j μ = if j < M.count i then γ ((φ.c ^ i) k) (μ / p ^ i) else 0 := by
  simp [weightedDigits_apply, periodDigits_apply, (φ.mem_period_iff ht).1 mem]

theorem exists_mem_period (ne : 𝐍 M γ k j μ ≠ 0) : ∃ i, μ ∈ period p t i ∧ j < M.count i := by
  simp_all [weightedDigits_apply, periodDigits_apply, φ.mem_period_iff ht, -mem_Ioc]

theorem weightedDigits_replicate_apply :
    𝐍 (.replicate n 0) γ k j μ = if j < n ∧ μ ∈ Ioc t (p * t) then γ k μ else 0 := by
  have first : μ ∈ Ioc t (p * t) ↔ t < μ ∧ periodIndex p t μ = 0 := by
    simpa only [period, pow_zero, one_mul] using φ.mem_period_iff ht (i := 0)
  by_cases zero : periodIndex p t μ = 0 <;>
    simp [weightedDigits_apply, periodDigits_apply, Multiset.count_replicate, first, zero, and_comm,
      eq_comm (a := 0), -mem_Ioc]

theorem weightedDigits_le (small : ∀ k, ∀ μ > t, γ k μ ≤ μ) (k j μ) (pos : 0 < μ) :
    𝐍 M γ k j μ ≤ μ := by
  obtain zero | ne := eq_or_ne (𝐍 M γ k j μ) 0
  · simp [zero, pos.le]
  obtain ⟨i, mem, lt⟩ := exists_mem_period ne
  grw [weightedDigits_apply_of_mem mem, if_pos lt,
    small _ _ ((lt_div_iff₀' (φ.pow_pos i)).2 mem.1),
    div_le_self pos.le (one_le_pow₀ φ.one_lt_cast.le)]

theorem addsDigitOn_weightedDigits (small : ∀ k j, ∀ μ > 0, 𝐍 (i ::ₘ M) γ k j μ ≤ μ) (w) :
    AddsDigitOn (𝐍 (i ::ₘ M) γ + w) (𝐍 M γ + w) (period p t i) := by
  have off {k j μ} (notMem : μ ∉ period p t i) : 𝐍 (i ::ₘ M) γ k j μ = 𝐍 M γ k j μ := by
    grind [weightedDigits_apply, periodDigits_apply, φ.mem_period_iff ht, Multiset.count_cons]
  have next (k j μ) : 𝐍 (i ::ₘ M) γ k (j + 1) μ ≤ 𝐍 M γ k j μ := by
    by_cases mem : μ ∈ period p t i
    · simp [weightedDigits_apply_of_mem mem]
    · exact (off mem).trans_le ((𝐍 M γ k).antitone j.le_succ μ)
  exact
    { interlaced k := ⟨add_le_add_left (φ.weightedDigits_mono ht (M.le_cons_self i) le_rfl k) _,
        fun j μ => add_le_add (next k j μ) ((w k).antitone j.le_succ μ)⟩
      le_add k j μ pos := by
        simpa [add_right_comm _ _ μ] using le_add_of_nonneg_of_le (by positivity) (small k j μ pos)
      mem ne := by_contra fun notMem => ne (by simp [off notMem]) }

end Frobenius

end FiltrationCone
