import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.Defs
import Gln.ForMathlib.Circuit.Arithmetic
later_mathlib

open Finset Circuit
open Fintype (card)

namespace PlaneNet

open scoped Fin.CommRing

variable {k c ℓ w : ℕ} {σ : GrowthScale}

theorem exists_forall_iff_eq_sum {A : Type} [AddCommMonoid A] {n : ℕ} [NeZero n] (t : Fin n → A) :
    ∃ s₀, ∀ (s : Fin n → A) m, (∀ j, if j = 0 then s j = t j ∧ m = s (j + -1)
      else s j = t j + s (j + -1)) ↔ s = s₀ ∧ m = ∑ j, t j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  refine ⟨fun j => ∑ i ≤ j, t i, fun s m => ?_⟩
  have before (i : Fin n) : i.succ + -1 = i.castSucc := by simp [← Fin.coeSucc_eq_succ]
  have last : (0 + -1 : Fin (n + 1)) = ⊤ := add_neg_eq_of_eq_add (Fin.last_add_one n).symm
  have next (i : Fin n) : Iic i.succ = cons i.succ (Iic i.castSucc) (by simp) := by grind
  simp only [Fin.forall_fin_succ, before, last, Fin.succ_ne_zero, ↓reduceIte]
  constructor
  · rintro ⟨⟨first, rfl⟩, step⟩
    have sums : ∀ j, s j = ∑ i ≤ j, t i :=
      Fin.induction (by simpa) fun i ih => by rw [step, ih, next, sum_cons]
    simp [funext sums]
  · rintro ⟨rfl, rfl⟩
    simp [next]

variable {α Ω : Type} [HasCode α] [HasCode Ω] (hk : k ≤ σ 0) (le : 2 ^ k * σ 70 ≤ 2 ^ (4 * k))
include hk le

theorem exists_sum_share_eq {q : Ω → Residue k} (easy : HasCircuitOfLevel ℓ σ 900 q)
    (bounded : ∀ ω, (q ω).1 ≤ 2 ^ k * σ 70) : ∃ share : Node k × Ω → Fin (σ 70 + 1),
      (∀ i, HasCircuitOfLevel ℓ σ 999 (share · = i)) ∧ ∀ ω, ∑ j, (share (j, ω)).1 = q ω := by
  let share (y : Node k × Ω) : Fin (σ 70 + 1) :=
    ⟨((q y.2).1 + y.1) / 2 ^ k, Nat.div_lt_of_lt_mul (by grind [bounded y.2])⟩
  have total (ω) : ∑ j, (share (j, ω)).1 = q ω := by
    exact_mod_cast (sum_range _).symm.trans (Int.sum_range_add_ediv (q ω) k.two_pow_pos)
  have nodes : 2 ^ k ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨number, numbers, val⟩ : ∃ number : Node k → Residue k,
      HasCircuitOfLevel ℓ σ 10 number ∧ ∀ j, (number j).1 = j :=
    ⟨.castLE (by grind), .of_testBit (fun i _ => .testBit .id i) (by level), fun _ => rfl⟩
  let Between (n : Residue k) (i : Fin (σ 70 + 1)) := ¬n.1 < i * 2 ^ k ∧ n.1 < (i + 1) * 2 ^ k
  have between (y i) : share y = i ↔ Between (q y.2 + number y.1) i := by
    have sum : (q y.2 + number y.1).1 = (q y.2).1 + y.1 := by
      rw [Fin.val_add_eq_of_add_lt (by grind [bounded y.2]), val]
    simp only [Between, sum, share, Fin.ext_iff, ← Nat.div_lt_iff_lt_mul k.two_pow_pos]
    omega
  refine ⟨share, fun i => ?_, total⟩
  simp only [between]
  first_order [easy, numbers]

omit le in
open Classical in
theorem TermCode.exists_read_eq (hc : c ≤ σ 0) (cap : Exponent c) :
    ∃ q : TermCode k c → Residue k, HasCircuitOfLevel ℓ σ 800 q ∧
      ∀ m, (q m).1 ≤ (cap 0).toNat ∧ m.read cap = (((-2) ^ (q m).1)⁻¹ : ℝ) := by
  let Within (m : TermCode k c) := ∀ v, (m v).1 < (min (cap v + 1) (2 ^ (4 * k + 1))).toNat
  refine ⟨fun m => if Within m then m 0 else 0, by first_order, fun m => ⟨by grind, ?_⟩⟩
  have caps : (fun v => Int.bmod (m v).1 (2 ^ (4 * k + 2))) ∈ Set.Icc 0 cap ↔ Within m := by
    simp only [Within, Set.mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply]
    refine forall_congr' fun v => ?_
    rw [Int.bmod_def, Int.emod_eq_of_lt (by positivity) (mod_cast (m v).2)]
    grind
  rw [read, Weight.read_dyadic, caps]
  by_cases within : Within m
  · have first : Int.bmod (m 0).1 (2 ^ (4 * k + 2)) = (m 0).1 :=
      Int.bmod_eq_of_le (by omega) (by grind [within 0])
    simp [within, first]
  · simp [within, AddCircle.coe_period]

open Classical in
theorem isLocalValue_read [Fintype Ω] (short : size Ω ≤ σ 800) {w'}
    {T : (Node k → α × Ω) → _} (test : IsLocal ℓ σ 950 w' (σ 38) T) (hw : w' + σ 10 ≤ w)
    {t : Ω → TermCode k c} (ht : HasCircuitOfLevel ℓ σ 300 t) (hc : c ≤ σ 0)
    {cap : Exponent c} (halves : cap 0 ≤ (2 ^ k * σ 70 : ℕ)) :
    IsLocalValue ℓ σ w fun x => ∑ ω with ∀ j, T (Function.prod x ω) j,
      TermCode.read cap (∑ j, t (ω j)) + (1 / 4 : ℝ) := by
  let Sums := TermCode k c × TermCode k c × Bool
  have sums_le : size Sums ≤ σ 10 := by
    unfold Sums
    level
  let Allowed (flag : Bool) (ω : Ω) (passes : Prop) :=
    if flag then ω = Classical.arbitrary Ω else passes
  let R := fun ((j, (_, ω, s, m, flag), (s', shared), passes) :
      Node k × (α × Ω × Sums) × Sums × Prop) =>
    shared = (m, flag) ∧ (if j = 0 then s = t ω ∧ m = s' else s = t ω + s') ∧ Allowed flag ω passes
  have checks : HasCircuitOfLevel ℓ σ 990 R := by first_order [ht]
  have tested : IsLocal ℓ σ 1000 w (σ 39) fun z j =>
      R (j, z j, (z (j + -1)).2.2, T (fun i => ((z i).1, (z i).2.1)) j) :=
    test.extend (r := fun (_, a, ω, _) => (a, ω)) (by first_order) (.snd (.snd .id)) checks
      (by grw [sums_le, hw]) (-1)
  obtain ⟨power, finds, reads⟩ := TermCode.exists_read_eq (ℓ := ℓ) hk hc cap
  let q : TermCode k c × Bool → Residue k := fun (m, flag) =>
    if flag then ⟨2, by grind [Nat.one_le_two_pow]⟩ else power m
  have easy : HasCircuitOfLevel ℓ σ 900 q := by first_order [finds]
  have bounded (z) : (q z).1 ≤ 2 ^ k * σ 70 := by
    grind [le_mul_of_one_le_of_le k.two_pow_pos (σ.two_le 70)]
  obtain ⟨share, takes, shares : ∀ z, ∑ j, (share (j, z)).1 = q z⟩ :=
    exists_sum_share_eq hk le easy bounded
  refine ⟨Ω × Sums, _, inferInstance, _, fun (j, y) => share (j, y.2.2), by level, tested,
    fun i => (takes i).comp (by first_order), fun x => ?_⟩
  choose sums unique using fun ω : Node k → Ω => exists_forall_iff_eq_sum fun j => t (ω j)
  let run : Bool × (Node k → Ω) → Node k → Ω × Sums := fun (flag, ω) j =>
    (ω j, sums ω j, ∑ i, t (ω i), flag)
  have injective : run.Injective := by
    simp +contextual [Function.Injective, run, Sums, funext_iff, forall_and]
  let allowed : Finset (Bool × (Node k → Ω)) :=
    {z | ∀ j, Allowed z.1 (z.2 j) (T (Function.prod x z.2) j)}
  let Passes (y : Node k → Ω × Sums) :=
    ∀ j, R (j, (x j, y j), (y (j + -1)).2, T (Function.prod x (Prod.fst ∘ y)) j)
  have passing : univ.filter Passes = allowed.image run := by
    ext y
    simp only [allowed, mem_image, mem_filter_univ]
    constructor
    case mpr =>
      rintro ⟨z, ok, rfl⟩ j
      exact ⟨rfl, (unique z.2 _ _).2 ⟨rfl, rfl⟩ j, ok j⟩
    intro passes
    obtain ⟨ω, s, shared, rfl⟩ : ∃ ω s shared, y = Function.prod ω (Function.prod s shared) :=
      ⟨_, _, _, rfl⟩
    choose agree adds ok using passes
    have periodic : shared.Periodic (-1) := agree
    obtain ⟨⟨m, flag⟩, rfl⟩ : ∃ z, shared = fun _ => z :=
      ⟨shared 0, funext fun j => by simpa using periodic.neg.nat_mul_eq j⟩
    obtain ⟨rfl, rfl⟩ : s = sums ω ∧ m = ∑ j, t (ω j) := (unique ω s m).1 adds
    exact ⟨(flag, ω), ok, rfl⟩
  let exponent (z : Bool × (Node k → Ω)) : ℕ := q (∑ j, t (z.2 j), z.1)
  let weight (y : Node k → Ω × Sums) : ℝ := ∏ j, ((-2) ^ (share (j, (y j).2.2)).1)⁻¹
  calc ∑ ω with ∀ j, T (Function.prod x ω) j, TermCode.read cap (∑ j, t (ω j)) + (1 / 4 : ℝ)
    _ = (∑ z ∈ allowed, ((-2) ^ exponent z)⁻¹ : ℝ) := by
        simp only [allowed, exponent, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num [Allowed, q, reads, ← funext_iff, apply_ite, add_comm]
    _ = (∑ z ∈ allowed, weight (run z) : ℝ) := by
        simp [weight, exponent, run, prod_pow_eq_pow_sum, shares]
    _ = (∑ y with Passes y, weight y : ℝ) := by rw [passing, sum_image injective.injOn]
    _ = _ := by congr!

end PlaneNet
