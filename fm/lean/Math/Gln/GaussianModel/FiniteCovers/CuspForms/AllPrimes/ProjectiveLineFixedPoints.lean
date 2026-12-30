import Gln.GaussianModel.FiniteCovers.Statement.UnramifiedPrimes
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open MulAction Finset Matrix Projectivization
open scoped Classical LinearAlgebra.Projectivization

theorem orbits_small {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] (two : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (pole : ∀ x : X, stabilizer G x ≠ ⊥) (x : X) : Nat.card (stabilizer G x) ≤ 5 ∨ (stabilizer G x).index ≤ 2 := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have burnside := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have total := (Nat.card_congr (selfEquivSigmaOrbits' G X)).trans Nat.card_sigma
  simp only [← Nat.card_eq_fintype_card] at burnside
  rw [← add_sum_erase _ _ (mem_univ 1), sum_const_nat fun g m => two g (ne_of_mem_erase m), fixedBy_one_eq_univ, Nat.card_univ, card_erase_of_mem (mem_univ _),
    card_univ, ← Nat.card_eq_fintype_card] at burnside
  have orb (x : X) : Nat.card (orbitRel.Quotient.orbit (G := G) (.mk'' x)) = (stabilizer G x).index := (index_stabilizer G x).symm
  have mul (x : X) := (stabilizer G x).card_mul_index
  have pos := Nat.card_pos (α := G)
  generalize Nat.card G = N at *
  have sum : ∑ ω : orbitRel.Quotient G X, (N - Nat.card ω.orbit : ℤ) = 2 * N - 2 := by
    rw [sum_sub_distrib, sum_const, card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_sum, ← total, nsmul_eq_mul, ← Nat.cast_mul]; unfold orbitRel.Quotient; omega
  rw [← add_sum_erase _ _ (mem_univ (.mk'' x)), orb] at sum
  have := sum_induction (s := univ.erase (.mk'' x)) (fun ω : orbitRel.Quotient G X => (N - Nat.card ω.orbit : ℤ))
    (fun s => s = 0 ∨ 2 * s = N ∨ 2 * N ≤ 3 * s ∧ s ≤ N ∨ 7 * N ≤ 6 * s) (by omega) (.inl rfl) (Quotient.ind' fun y _ => by
      have e := mul y
      rw [orb]
      obtain l | l := ((stabilizer G y).one_lt_card_iff_ne_bot.2 (pole y)).nat_succ_le.eq_or_lt
      · rw [← l] at e; omega
      · have := Nat.mul_le_mul_right (stabilizer G y).index l; omega)
  by_contra! l
  have := (Nat.mul_le_mul_right _ l.1).trans_eq (mul x)
  omega

theorem stabilizer_small {G X : Type} [Group G] [Finite G] [MulAction G X] (two : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2) (x : X) :
    Nat.card (stabilizer G x) ≤ 5 ∨ (stabilizer G x).index ≤ 2 := by
  by_cases n : stabilizer G x = ⊥
  · rw [n]; simp
  let Y : SubMulAction G X := ⟨{x | ∃ g : G, g ≠ 1 ∧ g • x = x}, fun h _ ⟨g, n, e⟩ => ⟨h * g * h⁻¹, by simpa, by simpa [mul_smul]⟩⟩
  have mem (x) : x ∈ Y ↔ stabilizer G x ≠ ⊥ := by simp only [Ne, Subgroup.eq_bot_iff_forall, not_forall, exists_prop]; exact exists_congr fun _ => and_comm
  have : Finite Y := (Set.toFinite {g : G | g ≠ 1}).biUnion (t := fixedBy X) (fun g n => Nat.finite_of_card_ne_zero ((two g n).trans_ne two_ne_zero)) |>.subset
    fun _ ⟨_, n, e⟩ => Set.mem_biUnion n e
  have e {g : G} (n : g ≠ 1) : fixedBy Y g ≃ fixedBy X g := ⟨fun x => ⟨x.1, congrArg Subtype.val x.2⟩, fun x => ⟨⟨x, g, n, x.2⟩, Subtype.ext x.2⟩, fun _ => rfl, fun _ => rfl⟩
  simpa only [SubMulAction.stabilizer_of_subMul] using orbits_small (fun g n => (Nat.card_congr (e n)).trans (two g n))
    (fun y => by rw [SubMulAction.stabilizer_of_subMul, ← mem]; exact y.2) ⟨x, (mem x).2 n⟩

local notation "𝐏" => ℙ ℂ (Fin 2 → ℂ)
variable {A : GL (Fin 2) ℂ} {α β : ℂ} {x y : Fin 2 → ℂ}

theorem trace_pow {A : Matrix (Fin 2) (Fin 2) ℂ} (t : A.trace = α + β) (d : A.det = α * β) : ∀ k : ℕ, (A ^ k).trace = α ^ k + β ^ k
  | 0 => by norm_num
  | 1 => by simpa
  | k + 2 => by
    have e (B : Matrix (Fin 2) (Fin 2) ℂ) : (B * A * A).trace = A.trace * (B * A).trace - A.det * B.trace := by simp [Matrix.mul_apply, trace_fin_two, det_fin_two]; ring
    rw [pow_succ A, pow_succ A, e, ← pow_succ, trace_pow t d k, trace_pow t d (k + 1), t, d]; ring

theorem fixes_iff (n : x ≠ 0) : A • Projectivization.mk ℂ x n = .mk ℂ x n ↔ ∃ c : ℂ, c • x = A.1 *ᵥ x := mk_eq_mk_iff' ..

def wedge (x y : Fin 2 → ℂ) : ℂ := x 0 * y 1 - x 1 * y 0

theorem wedge_ne {a : x ≠ 0} {b : y ≠ 0} (n : Projectivization.mk ℂ x a ≠ .mk ℂ y b) : wedge x y ≠ 0 := fun e => n <| by
  obtain ⟨i, (k : y i ≠ 0)⟩ := Function.ne_iff.1 b
  refine (mk_eq_mk_iff' ..).2 ⟨x i / y i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff k]
  fin_cases i <;> fin_cases j <;> simp [sub_eq_zero.1 e]

theorem trace_wedge (A : Matrix (Fin 2) (Fin 2) ℂ) : A.trace * wedge x y = wedge (A *ᵥ x) y + wedge x (A *ᵥ y) := by
  simp [wedge, trace_fin_two, mulVec, dotProduct]; ring

theorem card_fixed (t : A.1.trace = α + β) (d : A.1.det = α * β) (n : α ≠ β) : Nat.card (fixedBy 𝐏 A) = 2 := by
  have vector (c) (h : (c - α) * (c - β) = 0) : ∃ x ≠ 0, c • x = A.1 *ᵥ x := by
    have e : (c • 1 - A.1).det = 0 := by simp [trace_fin_two, det_fin_two] at t d ⊢; linear_combination h - c * t + d
    simpa only [sub_mulVec, smul_mulVec, sub_eq_zero, one_mulVec] using exists_mulVec_eq_zero_iff.2 e
  obtain ⟨x, a, p⟩ := vector α (by simp)
  obtain ⟨y, b, q⟩ := vector β (by simp)
  have sum {x y} {c e : ℂ} {a b} (p : c • x = A.1 *ᵥ x) (q : e • y = A.1 *ᵥ y) (n : Projectivization.mk ℂ x a ≠ .mk ℂ y b) : α + β = c + e :=
    mul_right_cancel₀ (wedge_ne n) (by rw [← t, trace_wedge, ← p, ← q]; simp [wedge]; ring)
  refine Set.ncard_eq_two.2 ⟨.mk ℂ x a, .mk ℂ y b, fun e => ?_, subset_antisymm (fun z m => ?_)
    (Set.pair_subset ((fixes_iff a).2 ⟨_, p⟩) ((fixes_iff b).2 ⟨_, q⟩))⟩
  · obtain ⟨c, rfl⟩ := (mk_eq_mk_iff' ..).1 e
    rw [mulVec_smul, ← q, smul_comm c] at p
    exact n (smul_left_injective ℂ a p)
  induction z with | h z c
  obtain ⟨_, r⟩ := (fixes_iff c).1 m
  exact by_contra fun k => n (by linear_combination sum r q (not_or.1 k).2 - sum r p (not_or.1 k).1)

theorem exists_roots (t d : ℂ) : ∃ α β, t = α + β ∧ d = α * β :=
  have ⟨r, e⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 / 4 - d)
  ⟨t / 2 + r, t / 2 - r, by ring, by linear_combination -e⟩

theorem fixes_or_two (h : IsOfFinOrder A) : (∀ x : 𝐏, A • x = x) ∨ Nat.card (fixedBy 𝐏 A) = 2 := by
  obtain ⟨α, β, t, d⟩ := exists_roots A.1.trace A.1.det
  refine (eq_or_ne α β).imp (fun e => Projectivization.ind fun x z => (fixes_iff z).2 ?_) (card_fixed t d)
  subst e
  have square : A.1 *ᵥ A.1 *ᵥ x = A.1.trace • A.1 *ᵥ x - A.1.det • x := by ext i; fin_cases i <;> simp [trace_fin_two, det_fin_two, mulVec, dotProduct] <;> ring
  have pow (n : ℕ) : (A.1 ^ (n + 1)) *ᵥ x = ((n + 1) * α ^ n) • A.1 *ᵥ x - (n * α ^ (n + 1)) • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' A.1, ← mulVec_mulVec, ih, mulVec_sub, mulVec_smul, mulVec_smul, square, t, d]; module
  obtain ⟨_ | n, p, e⟩ := h.exists_pow_eq_one
  · omega
  replace pow := eq_sub_iff_add_eq.1 (pow n)
  rw [← Units.val_pow_eq_pow_val, e, Units.val_one, one_mulVec,
    ← inv_smul_eq_iff₀ (mul_ne_zero n.cast_add_one_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul (d ▸ A.det_ne_zero))))] at pow
  exact ⟨((n + 1) * α ^ n)⁻¹ * (1 + n * α ^ (n + 1)), by rw [← pow, mul_smul, add_smul, one_smul]⟩

variable {G : Type} [Group G] [Finite G] {ρ : G →* GL (Fin 2) ℂ}

theorem dihedral_or_small (irr : Statement.IsIrreducible ρ) : (∃ H : Subgroup G, H.index = 2 ∧ ∀ g ∉ H, (ρ g).1.trace = 0) ∨
    ∀ g α β, (ρ g).1.trace = α + β → (ρ g).1.det = α * β → ∃ n ∈ Icc 1 5, α ^ n = β ^ n := by
  let π := (toPermHom (GL (Fin 2) ℂ) 𝐏).comp ρ
  have : Finite π.range := Set.finite_range π
  have two : ∀ g : π.range, g ≠ 1 → Nat.card (fixedBy 𝐏 g) = 2 := π.rangeRestrict_surjective.forall.2 fun g n =>
    (fixes_or_two (ρ.isOfFinOrder (isOfFinOrder_of_finite g))).resolve_left fun e => n (Subtype.ext (Equiv.ext e))
  by_cases! h : ∃ x : 𝐏, (stabilizer π.range x).index ≤ 2
  · obtain ⟨x, l⟩ := h
    induction x with | h x z
    rw [← Subgroup.index_comap_of_surjective _ π.rangeRestrict_surjective] at l
    set H := (stabilizer π.range (Projectivization.mk ℂ x z)).comap π.rangeRestrict
    have index : H.index = 2 := l.antisymm (Subgroup.one_lt_index_of_ne_top fun e => by
      obtain k | k := irr (ℂ ∙ x) fun g y m => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
        rw [mulVec_smul]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ((fixes_iff z).1 (e.ge (Subgroup.mem_top g))))
      · simp [z] at k
      · have := finrank_span_singleton (K := ℂ) z; rw [k] at this; simp at this)
    refine .inl ⟨H, index, fun g n => ?_⟩
    obtain ⟨c, e⟩ := (fixes_iff (A := ρ (g * g)) z).1 (H.mul_self_mem_of_index_two index g)
    refine eq_zero_of_ne_zero_of_mul_right_eq_zero (wedge_ne (x := (ρ g).1 *ᵥ x) n) ?_
    rw [trace_wedge, mulVec_mulVec, ← Units.val_mul, ← map_mul, ← e]; simp only [wedge, Pi.smul_apply, smul_eq_mul]; ring
  refine .inr fun g α β t d => ⟨orderOf (π.rangeRestrict g), mem_Icc.2 ⟨orderOf_pos _, ?_⟩, by_contra fun n => ?_⟩
  · by_cases n : π.rangeRestrict g = 1
    · simp [n]
    obtain ⟨x, m⟩ := (Nat.card_ne_zero.1 ((two _ n).trans_ne two_ne_zero)).1
    exact ((stabilizer _ x).orderOf_le_card (Set.toFinite _) m).trans ((stabilizer_small two x).resolve_right (h x).not_ge)
  have one := pow_orderOf_eq_one (π.rangeRestrict g)
  generalize orderOf (π.rangeRestrict g) = k at one n
  rw [← map_pow] at one
  have : Infinite 𝐏 := .of_injective (fun t : ℂ => .mk ℂ ![1, t] (by simp)) fun _ _ => by simp [mk_eq_mk_iff', eq_comm]
  have e := card_fixed (A := ρ (g ^ k)) (by simpa using trace_pow t d k) (by simp [d, mul_pow]) n
  rw [Set.eq_univ_of_forall (s := fixedBy 𝐏 (ρ (g ^ k))) fun x => congr(($one).1 x)] at e
  simp at e

theorem six_sizes (a : ‖α‖ = 1) (b : ‖β‖ = 1) {n : ℕ} (m : n ∈ Icc 1 5) (e : α ^ n = β ^ n) :
    ‖α + β‖ ^ 2 ∈ ({0, 1, 2, 4, (3 + √5) / 2, (3 - √5) / 2} : Set ℝ) := by
  have ne : β ≠ 0 := norm_ne_zero_iff.1 (by simp [b])
  obtain ⟨z, rfl⟩ := mul_right_surjective₀ ne α
  simp only [mul_pow, mul_eq_right₀ (pow_ne_zero n ne), ← add_one_mul, norm_mul, b, mul_one] at a e ⊢
  have h : (‖z + 1‖ ^ 2 : ℝ) * z = (z + 1) ^ 2 := by
    have := z.mul_conj'
    rw [a] at this
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one]; push_cast at this; linear_combination (z + 1) * this
  generalize ‖z + 1‖ ^ 2 = t at h
  have : (t * (t - 1) * (t - 2) * (t - 4) * (t ^ 2 - 3 * t + 1) : ℂ) = 0 := by obtain ⟨_, _⟩ := mem_Icc.1 m; clear a b ne m; interval_cases n <;> grobner
  norm_cast at this
  rw [show t ^ 2 - 3 * t + 1 = (t - (3 + √5) / 2) * (t - (3 - √5) / 2) by linear_combination Real.sq_sqrt (x := 5) (by simp) / 4] at this
  simpa [sub_eq_zero, or_assoc] using this

end FiniteCoverTheory.Forms.AllPrimesCuspForms
