import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Parallelogram

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tropical
open Filter Topology
open Reduction (IsFlat IsDivisible finite_range_nsmul_of_periodic)

variable {d m : ℕ} {t : (Fin d → ℚ) → ℝ}

variable (t) in
def IsPeriodic : Prop := ∀ x (n : Fin d → ℤ), t (x + Int.cast ∘ n) = t x

variable (m t) in
def divisionMax (y : Fin d → ℚ) : ℝ := ⨆ n : Fin d → ℤ, t ((m⁻¹ : ℚ) • (y + Int.cast ∘ n))

variable (m t) in
theorem isPeriodic_divisionMax : IsPeriodic (divisionMax m t) := fun x n =>
  (Equiv.addLeft n).iSup_congr fun k => congrArg t (by ext; simp [add_assoc])

theorem divisionMax_nonneg (h : ∀ x, 0 ≤ t x) (y : Fin d → ℚ) : 0 ≤ divisionMax m t y :=
  Real.iSup_nonneg fun _ => h _

theorem divisionMax_translate [NeZero m] (a y : Fin d → ℚ) :
    divisionMax m (fun x => t (x + a)) y = divisionMax m t (y + (m : ℚ) • a) :=
  iSup_congr fun _ => congrArg t (by match_scalars <;> simp [NeZero.ne])

namespace IsPeriodic
variable (h : IsPeriodic t)
include h

theorem eq {x y : Fin d → ℚ} (n : Fin d → ℤ) (H : ∀ i, x i = y i + n i) : t x = t y :=
  (congrArg t (funext H)).trans (h y n)

variable (m : ℕ) [NeZero m]

theorem finite_range (y : Fin d → ℚ) :
    (Set.range fun n : Fin d → ℤ => t ((m⁻¹ : ℚ) • (y + Int.cast ∘ n))).Finite := by
  refine (Set.finite_range fun r : Fin d → ZMod m => t fun i => (y i + ((r i).cast : ℤ)) / m).subset
    (Set.range_subset_iff.2 fun n => ⟨Int.cast ∘ n, h.eq (fun i => -(n i / m)) fun i => ?_⟩)
  have := NeZero.ne (m : ℚ)
  rw [Function.comp_apply, ZMod.coe_intCast, Int.emod_def]
  simp
  field_simp
  ring

theorem exists_eq_divisionMax (y : Fin d → ℚ) :
    ∃ n : Fin d → ℤ, t ((m⁻¹ : ℚ) • (y + Int.cast ∘ n)) = divisionMax m t y :=
  (Set.range_nonempty _).csSup_mem (h.finite_range m y)

theorem apply_division_le_divisionMax (y : Fin d → ℚ) (n : Fin d → ℤ) : t ((m⁻¹ : ℚ) • (y + Int.cast ∘ n)) ≤ divisionMax m t y :=
  le_ciSup (h.finite_range m y).bddAbove n

theorem le_divisionMax (z : Fin d → ℚ) : t z ≤ divisionMax m t ((m : ℚ) • z) := by
  simpa [NeZero.ne] using h.apply_division_le_divisionMax m ((m : ℚ) • z) 0

theorem le_divisionMax_of_mul_eq {z y : Fin d → ℚ} (n : Fin d → ℤ) (H : ∀ i, m * z i = y i + n i) :
    t z ≤ divisionMax m t y :=
  (h.le_divisionMax m z).trans_eq ((isPeriodic_divisionMax m t).eq n H)

theorem divisionMax_mul (l : ℕ) [NeZero l] (y : Fin d → ℚ) :
    divisionMax (m * l) t y = divisionMax l (divisionMax m t) y := by
  have hm := NeZero.ne (m : ℚ)
  have hl := NeZero.ne (l : ℚ)
  refine le_antisymm (ciSup_le fun n => ?_) (ciSup_le fun n => ciSup_le fun k => ?_)
  · exact (h.le_divisionMax m _).trans ((isPeriodic_divisionMax m t).le_divisionMax_of_mul_eq l n fun i => by simp; field_simp)
  · exact h.le_divisionMax_of_mul_eq _ (n + l • k) fun i => by simp; field_simp; ring

theorem divisionMax_pow (h₀ : ∀ x, 0 ≤ t x) (k : ℕ) (y : Fin d → ℚ) :
    divisionMax m (fun x => t x ^ k) y = divisionMax m t y ^ k := by
  obtain ⟨n, hn⟩ := h.exists_eq_divisionMax m y
  exact le_antisymm (ciSup_le fun n => pow_le_pow_left₀ (h₀ _) (h.apply_division_le_divisionMax m y n) k)
    (hn ▸ apply_division_le_divisionMax (t := fun x => t x ^ k) (fun x n => congrArg (· ^ k) (h x n)) m y n)

end IsPeriodic

structure IsTriadic (ν : (Fin d → ℚ) → ℝ) : Prop where
  periodic : IsPeriodic ν
  triple_le : ∀ x, ν ((3 : ℚ) • x) ≤ 9 * ν x
  exists_third : ∀ x, ∃ n : Fin d → ℤ, ν x = 9 * ν ((3⁻¹ : ℚ) • (x + Int.cast ∘ n))

namespace IsTriadic
variable {ν : (Fin d → ℚ) → ℝ}

theorem _root_.MainClauses.AnabelianReciprocity.ProP.Two.Tropical.IsPeriodic.nonneg (h : IsPeriodic ν)
    (H : ∀ x, ν ((3 : ℚ) • x) ≤ 9 * ν x) (x : Fin d → ℚ) : 0 ≤ ν x := by
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Set.exists_min_image _ id (finite_range_nsmul_of_periodic h x)
    (Set.range_nonempty _)
  simp only [Set.forall_mem_range, id] at hj
  have h₁ := hj 1
  have h₃ := hj (3 * j)
  rw [one_smul] at h₁
  rw [show (3 * j) • x = (3 : ℚ) • j • x by module] at h₃
  linarith [H (j • x)]

variable (h : IsTriadic ν)
include h

theorem nonneg (x : Fin d → ℚ) : 0 ≤ ν x := h.periodic.nonneg h.triple_le x

theorem pow_smul_le (k : ℕ) (x : Fin d → ℚ) : ν ((3 : ℚ) ^ k • x) ≤ 9 ^ k * ν x := by
  induction k with
  | zero => simp
  | succ k ih => grw [pow_succ', mul_smul, h.triple_le, ih, pow_succ', mul_assoc]

theorem exists_eq_nine_pow_mul_division (k : ℕ) (x : Fin d → ℚ) :
    ∃ n : Fin d → ℤ, ν x = 9 ^ k * ν (((3 : ℚ) ^ k)⁻¹ • (x + Int.cast ∘ n)) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨l, hl⟩ := h.exists_third (((3 : ℚ) ^ k)⁻¹ • (x + Int.cast ∘ n))
    refine ⟨fun i => n i + 3 ^ k * l i, ?_⟩
    rw [hn, hl, ← mul_assoc, ← pow_succ]
    congr 2
    ext i
    simp
    field_simp
    ring

theorem exists_lt {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (x : Fin d → ℚ) : ∃ (k : ℕ) (y : Fin d → ℚ) (n : Fin d → ℤ),
    (3 : ℚ) ^ k • y = x + Int.cast ∘ n ∧ ν x = 9 ^ k * ν y ∧ C * ν y < δ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * ν x / δ) (show (1 : ℝ) < 9 by norm_num)
  obtain ⟨n, hn⟩ := h.exists_eq_nine_pow_mul_division k x
  rw [div_lt_iff₀ hδ, hn, mul_left_comm] at hk
  exact ⟨k, _, n, smul_inv_smul₀ (by positivity) _, hn, lt_of_mul_lt_mul_left hk (by positivity)⟩

theorem translate (n : Fin d → ℤ) : IsTriadic fun x => ν (x + (2⁻¹ : ℚ) • (Int.cast ∘ n)) where
  periodic x l := h.periodic.eq l fun i => by simp; ring
  triple_le x := le_of_eq_of_le (h.periodic.eq (-n) fun i => by simp; ring) (h.triple_le _)
  exists_third x := by
    obtain ⟨l, hl⟩ := h.exists_third (x + (2⁻¹ : ℚ) • (Int.cast ∘ n))
    exact ⟨l - n, hl.trans (congrArg (9 * ν ·) (by ext; simp; ring))⟩

variable (le : ∀ x y, ν (x + y) + ν (x - y) ≤ 2 * (ν x + ν y))
include le

theorem exists_forall_le_double : ∃ δ > 0, ∀ x, ν x < δ → 4 * ν x ≤ ν ((2 : ℚ) • x) := by
  have gap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ Set.range fun n : Fin d → ℤ =>
      ν (((3 : ℕ)⁻¹ : ℚ) • (0 + Int.cast ∘ n)), 0 < r → δ < r :=
    (h.periodic.finite_range 3 0).eventually_all.2 fun r _ =>
      eventually_imp_distrib_left.2 fun hr => nhdsWithin_le_nhds (eventually_lt_nhds hr)
  obtain ⟨δ, gap, hδ : 0 < δ⟩ := (gap.and self_mem_nhdsWithin).exists
  refine ⟨δ / 4, by positivity, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := h.exists_third ((3 : ℚ) • x)
  rw [smul_add, inv_smul_smul₀ three_ne_zero] at hn
  set a : Fin d → ℚ := (3⁻¹ : ℚ) • (Int.cast ∘ n) with ha
  have zero : ν a ≤ 0 := not_lt.1 fun pos => by
    have := le (x + a) x
    rw [add_sub_cancel_left] at this
    linarith [gap _ ⟨n, by simp [ha]⟩ pos, h.nonneg (x + a + x), h.triple_le x]
  have h₁ := le (x + a) a
  have h₂ := le (x - a) a
  have h₃ := le ((2 : ℚ) • x) x
  rw [add_sub_cancel_right, show ν (x + a + a) = ν (x - a) from
    h.periodic.eq n fun i => by simp [ha]; ring] at h₁
  rw [sub_add_cancel, show ν (x - a - a) = ν (x + a) from
    h.periodic.eq (-n) fun i => by simp [ha]; ring] at h₂
  rw [show (2 : ℚ) • x + x = (3 : ℚ) • x by module, show (2 : ℚ) • x - x = x by module] at h₃
  linarith

theorem exists_half (div : IsDivisible ν 2) (x : Fin d → ℚ) :
    ∃ n : Fin d → ℤ, 4 * ν ((2⁻¹ : ℚ) • (x + Int.cast ∘ n)) ≤ ν x := by
  obtain ⟨δ, hδ, H⟩ := h.exists_forall_le_double le
  obtain ⟨C, hC⟩ := div
  obtain ⟨k, y, n, hy, hx, small⟩ := h.exists_lt hδ C x
  obtain ⟨l, hl⟩ := hC y
  have := H _ (hl.trans_lt small)
  rw [Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, h.periodic] at this
  refine ⟨fun i => n i + 3 ^ k * l i, ?_⟩
  grw [hx, ← this, mul_left_comm, ← h.pow_smul_le]
  rw [smul_comm, smul_add _ y, hy]
  exact (congrArg (4 * ν ·) (by ext; simp; ring)).le

theorem isFlat (zero : ν 0 = 0) (div : IsDivisible ν 2) : IsFlat ν := by
  refine ⟨h.nonneg, zero, h.periodic, le, fun x y => ?_⟩
  obtain ⟨m, hm⟩ := h.exists_half le div (x + y)
  obtain ⟨n, hn⟩ := h.exists_half le div (x - y)
  refine ⟨m + n, le_antisymm (le_of_eq_of_le ?_ (le _ _)) ?_⟩
  · rw [← h.periodic (x + y) (m + n)]
    congr 2 <;> module
  · have := le ((2⁻¹ : ℚ) • (x + y + Int.cast ∘ m)) ((2⁻¹ : ℚ) • (x - y + Int.cast ∘ n))
    rw [h.periodic.eq (y := x + (2⁻¹ : ℚ) • (Int.cast ∘ (m + n))) (x := _ + _) 0,
      h.periodic.eq (y := y + (2⁻¹ : ℚ) • (Int.cast ∘ (m + n))) (x := _ - _) (-n)] at this
    · linarith
    all_goals intro i; simp; ring

end IsTriadic
end MainClauses.AnabelianReciprocity.ProP.Two.Tropical
