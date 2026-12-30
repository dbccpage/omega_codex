import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Defs

open NumberField
noncomputable section
namespace MumfordTateTateForms.LU

section
variable {p : ℕ} [Fact p.Prime] {k : IntermediateField ℚ_[p] ℂ_[p]} {r : ℕ} {V : Subring ℂ_[p]}
  {O : Type} [CommRing O] {π : V →+* O}

theorem norm_le_one_of_reduction (h : Red k r V π) (x : V) : ‖x.1‖ ≤ 1 := ((h.mem x.1).1 x.2).2

theorem norm_coe_mul₂ (x y : V) : ‖(x * y).1‖ = ‖x.1‖ * ‖y.1‖ := norm_mul x.1 y.1

theorem norm_coe_add_le_of_le (x y : V) (C : ℝ) (hx : ‖x.1‖ ≤ C) (hy : ‖y.1‖ ≤ C) : ‖(x + y).1‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max x.1 y.1).trans (max_le hx hy)

theorem norm_coe_sub_le_of_le (x y : V) (C : ℝ) (hx : ‖x.1‖ ≤ C) (hy : ‖y.1‖ ≤ C) : ‖(x - y).1‖ ≤ C := by
  have := norm_coe_add_le_of_le x (-y) C hx (by show ‖-(y.1)‖ ≤ C; rwa [norm_neg])
  rwa [sub_eq_add_neg]

theorem padicComplex_norm_p₂ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← Padic.norm_p (p := p), ← PadicComplex.norm_extends' p]
  congr 1
  simp

theorem exists_eq_mul_of_norm_le (h : Red k r V π) (x d : V) (hd : d.1 ≠ 0) (hle : ‖x.1‖ ≤ ‖d.1‖) :
    ∃ z : V, x = d * z := by
  have hx := (h.mem x.1).1 x.2
  have hk := (h.mem d.1).1 d.2
  refine ⟨⟨x.1 / d.1, (h.mem _).2 ⟨div_mem hx.1 hk.1, ?_⟩⟩, Subtype.ext ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.2 hd)]; exact hle
  · show x.1 = d.1 * (x.1 / d.1)
    field_simp

theorem exists_norm_pow_succ_sub_one_le (h : Red k r V π) [Finite O] (x : V) (hx : ‖x.1‖ = 1) :
    ∃ m : ℕ, ‖(x ^ (m + 1) - 1).1‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
  have hx0 : x.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx
  have hk := (h.mem x.1).1 x.2
  let y : V := ⟨x.1⁻¹, (h.mem _).2 ⟨inv_mem hk.1, by rw [norm_inv, hx, inv_one]⟩⟩
  have hxy : x * y = 1 := Subtype.ext (by show x.1 * x.1⁻¹ = 1; exact mul_inv_cancel₀ hx0)
  have hu : π x * π y = 1 := by rw [← map_mul, hxy, map_one]
  let u : Oˣ := ⟨π x, π y, hu, by rw [mul_comm]; exact hu⟩
  haveI : Finite Oˣ := Finite.of_injective (fun w : Oˣ => (w : O)) fun _ _ hw => Units.ext hw
  have hpos : 0 < orderOf u := (isOfFinOrder_of_finite u).orderOf_pos
  obtain ⟨m, hm⟩ : ∃ m, orderOf u = m + 1 := ⟨orderOf u - 1, by omega⟩
  refine ⟨m, (h.ker _).1 ?_⟩
  have h1 : u ^ (m + 1) = 1 := by rw [← hm]; exact pow_orderOf_eq_one u
  have h2 : π x ^ (m + 1) = 1 := by
    have := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at this
  rw [map_sub, map_pow, h2, map_one, sub_self]

def independentModuloNorm {R : Type} [CommRing R] (f : R →+* V) (ν : ℝ) {n : ℕ} (β : Fin n → V) : Prop :=
  ∀ a : Fin n → R, ‖(∑ i, f (a i) * β i).1‖ ≤ ν → ∀ i, ‖(f (a i)).1‖ < 1

theorem le_card_of_independentModuloNorm (h : Red k r V π) [Finite O] {R : Type} [CommRing R] (f : R →+* V) {ν : ℝ}
    (hεν : ((p : ℝ) ^ r)⁻¹ ≤ ν) {n : ℕ} (β : Fin n → V) (hb : independentModuloNorm f ν β) :
    n ≤ Nat.card O := by
  classical
  have hinj : Function.Injective (fun i => π (β i)) := by
    intro i j hij
    by_contra hne
    let a : Fin n → R := fun l => if l = i then 1 else if l = j then -1 else 0
    have hs : ∑ l, f (a l) * β l = β i - β j := by
      rw [Fintype.sum_eq_add i j hne]
      · simp [a, Ne.symm hne, sub_eq_add_neg]
      · intro l hl; simp [a, hl.1, hl.2]
    have hker : π (β i - β j) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hij
    have := hb a (by rw [hs]; exact ((h.ker _).1 hker).trans hεν) i
    simp [a] at this
  simpa using Nat.card_le_card_of_injective _ hinj

theorem independentModuloNorm_cons (h : Red k r V π) [Finite O] {R : Type} [CommRing R] (f : R →+* V) {ν : ℝ}
    (hεν : ((p : ℝ) ^ r)⁻¹ ≤ ν) (mx : ∀ a, ‖(f a).1‖ < 1 → ‖(f a).1‖ ≤ ν) {n : ℕ}
    (β : Fin n → V) (hb : independentModuloNorm f ν β) (y : V)
    (hy : ∀ a : Fin n → R, ν < ‖(y - ∑ i, f (a i) * β i).1‖) :
    independentModuloNorm f ν (Fin.cons y β : Fin (n + 1) → V) := by
  intro a ha
  rw [Fin.sum_univ_succ] at ha
  simp only [Fin.cons_zero, Fin.cons_succ] at ha
  rcases lt_or_eq_of_le (norm_le_one_of_reduction h (f (a 0))) with h0 | h0
  · have h1 : ‖(f (a 0) * y).1‖ ≤ ν := by
      rw [norm_coe_mul₂]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_reduction h y)).trans (mx _ h0)
    have h2 : ‖(∑ i, f (a i.succ) * β i).1‖ ≤ ν := by
      have := norm_coe_sub_le_of_le _ _ ν ha h1
      rwa [add_sub_cancel_left] at this
    have h3 := hb (fun i => a i.succ) h2
    intro i
    refine Fin.cases ?_ ?_ i
    · exact h0
    · exact fun j => h3 j
  · exfalso
    obtain ⟨m, hm⟩ := exists_norm_pow_succ_sub_one_le h (f (a 0)) h0
    have e : y - ∑ i, f (-(a 0 ^ m * a i.succ)) * β i =
        -(f (a 0) ^ (m + 1) - 1) * y + f (a 0) ^ m * (f (a 0) * y + ∑ i, f (a i.succ) * β i) := by
      have : ∑ i, f (-(a 0 ^ m * a i.succ)) * β i = -(f (a 0) ^ m * ∑ i, f (a i.succ) * β i) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_neg, map_mul, map_pow]; ring
      rw [this]; ring
    have hlt : ν < ‖(y - ∑ i, f (-(a 0 ^ m * a i.succ)) * β i).1‖ := hy _
    rw [e] at hlt
    have t1 : ‖(-(f (a 0) ^ (m + 1) - 1) * y).1‖ ≤ ν := by
      rw [norm_coe_mul₂]
      have : ‖(-(f (a 0) ^ (m + 1) - 1)).1‖ ≤ ν := by
        rw [show (-(f (a 0) ^ (m + 1) - 1)).1 = -((f (a 0) ^ (m + 1) - 1).1) from rfl, norm_neg]
        exact hm.trans hεν
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_reduction h y)).trans this
    have t2 : ‖(f (a 0) ^ m * (f (a 0) * y + ∑ i, f (a i.succ) * β i)).1‖ ≤ ν := by
      rw [norm_coe_mul₂]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_reduction h _)).trans ha
    exact not_lt.2 (norm_coe_add_le_of_le _ _ ν t1 t2) hlt

theorem exists_norm_sub_sum_le_pow (h : Red k r V π) {R : Type} [CommRing R] (f : R →+* V) (t : R)
    (ht0 : (f t).1 ≠ 0) {n : ℕ} (β : Fin n → V)
    (hsp : ∀ y : V, ∃ a : Fin n → R, ‖(y - ∑ i, f (a i) * β i).1‖ ≤ ‖(f t).1‖) :
    ∀ j : ℕ, ∀ y : V, ∃ a : Fin n → R, ‖(y - ∑ i, f (a i) * β i).1‖ ≤ ‖(f t).1‖ ^ (j + 1) := by
  intro j
  induction j with
  | zero => simpa using hsp
  | succ j ih =>
    intro y
    obtain ⟨a, ha⟩ := ih y
    have hT : ‖(f (t ^ (j + 1))).1‖ = ‖(f t).1‖ ^ (j + 1) := by
      rw [map_pow, SubmonoidClass.coe_pow, norm_pow]
    have hT0 : (f (t ^ (j + 1))).1 ≠ 0 := by
      rw [map_pow, SubmonoidClass.coe_pow]; exact pow_ne_zero _ ht0
    obtain ⟨z, hz⟩ := exists_eq_mul_of_norm_le h _ _ hT0 (ha.trans hT.ge)
    obtain ⟨a', ha'⟩ := hsp z
    refine ⟨fun i => a i + t ^ (j + 1) * a' i, ?_⟩
    have s1 : ∑ i, f (a i + t ^ (j + 1) * a' i) * β i =
        ∑ i, f (a i) * β i + f (t ^ (j + 1)) * ∑ i, f (a' i) * β i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_mul]; ring
    have e : y - ∑ i, f (a i + t ^ (j + 1) * a' i) * β i =
        f (t ^ (j + 1)) * (z - ∑ i, f (a' i) * β i) := by
      rw [s1]; linear_combination hz
    rw [e, norm_coe_mul₂, hT, pow_succ _ (j + 1)]
    exact mul_le_mul_of_nonneg_left ha' (pow_nonneg (norm_nonneg _) _)

theorem eq_zero_of_independentModuloNorm (h : Red k r V π) {R : Type} [CommRing R] (f : R →+* V) {ν : ℝ}
    (mx : ∀ a, ‖(f a).1‖ < 1 → ‖(f a).1‖ ≤ ν)
    (dv : ∀ a a', ‖(f a).1‖ ≤ ‖(f a').1‖ → ∃ s c, ‖(f s).1‖ = 1 ∧ s * a = a' * c)
    (hpr : ‖(f ((p : R) ^ r)).1‖ = ((p : ℝ) ^ r)⁻¹) {n : ℕ} (β : Fin n → V)
    (hb : independentModuloNorm f ν β) (a : Fin n → R) (ha : ∑ i, π (f (a i)) * π (β i) = 0) (i : Fin n) :
    π (f (a i)) = 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hε0 : (0 : ℝ) < ((p : ℝ) ^ r)⁻¹ := inv_pos.2 (pow_pos hp r)
  have hs : ‖(∑ l, f (a l) * β l).1‖ ≤ ((p : ℝ) ^ r)⁻¹ :=
    (h.ker _).1 (by rw [map_sum]; simpa [map_mul] using ha)
  by_contra hne
  have hi : ((p : ℝ) ^ r)⁻¹ < ‖(f (a i)).1‖ := lt_of_not_ge (fun hh => hne ((h.ker _).2 hh))
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun l => ‖(f (a l)).1‖)
  have hμ : ((p : ℝ) ^ r)⁻¹ < ‖(f (a i0)).1‖ := hi.trans_le (hi0 i)
  have hμ0 : 0 < ‖(f (a i0)).1‖ := hε0.trans hμ
  choose s c hs1 hsc using fun l => dv (a l) (a i0) (hi0 l)
  let c' : Fin n → R := fun l => c l * ∏ m ∈ Finset.univ.erase l, s m
  have hSc : ∀ l, (∏ m, s m) * a l = a i0 * c' l := by
    intro l
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ l)]
    calc s l * (∏ m ∈ Finset.univ.erase l, s m) * a l
        = (s l * a l) * ∏ m ∈ Finset.univ.erase l, s m := by ring
      _ = a i0 * c' l := by rw [hsc l]; simp only [c']; ring
  have hS1 : ‖(f (∏ m, s m)).1‖ = 1 := by
    rw [map_prod, SubmonoidClass.coe_finset_prod, norm_prod]
    exact Finset.prod_eq_one fun l _ => hs1 l
  have hX : f (∏ m, s m) * ∑ l, f (a l) * β l = f (a i0) * ∑ l, f (c' l) * β l := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, ← map_mul, hSc l, map_mul, mul_assoc]
  have hn1 : ‖(f (a i0)).1‖ * ‖(∑ l, f (c' l) * β l).1‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
    rw [← norm_coe_mul₂, ← hX, norm_coe_mul₂, hS1, one_mul]; exact hs
  obtain ⟨s', c0, hs'1, hs'c⟩ := dv ((p : R) ^ r) (a i0) (by rw [hpr]; exact hμ.le)
  have hc0 : ‖(f (a i0)).1‖ * ‖(f c0).1‖ = ((p : ℝ) ^ r)⁻¹ := by
    rw [← norm_coe_mul₂, ← map_mul, ← hs'c, map_mul, norm_coe_mul₂, hs'1, one_mul, hpr]
  have hc01 : ‖(f c0).1‖ < 1 := by
    by_contra hh
    push_neg at hh
    have := mul_le_mul_of_nonneg_left hh hμ0.le
    rw [mul_one, hc0] at this
    linarith
  have hXle : ‖(∑ l, f (c' l) * β l).1‖ ≤ ν :=
    (le_of_mul_le_mul_left (hn1.trans hc0.ge) hμ0).trans (mx _ hc01)
  have hlt := hb c' hXle i0
  have heq : (f (c' i0)).1 = (f (∏ m, s m)).1 := by
    have h2 : (f (∏ m, s m)).1 * (f (a i0)).1 = (f (a i0)).1 * (f (c' i0)).1 := by
      have h1 := congrArg (fun w => (f w).1) (hSc i0)
      simp only [map_mul] at h1; exact h1
    rw [mul_comm] at h2
    exact (mul_left_cancel₀ (norm_pos_iff.1 hμ0) h2).symm
  rw [heq, hS1] at hlt
  exact lt_irrefl _ hlt

end

theorem exists_spanning_independent_residue_family {p : ℕ} [Fact p.Prime] {k : IntermediateField ℚ_[p] ℂ_[p]} {r : ℕ} {V : Subring ℂ_[p]} {O : Type} [CommRing O] [Finite O] {π : V →+* O}
    (h : Red k r V π) {R : Type} [CommRing R] (f : R →+* V) (t : R) (t1 : ‖(f t).1‖ < 1) (mx : ∀ a, ‖(f a).1‖ < 1 → ‖(f a).1‖ ≤ ‖(f t).1‖)
    (dv : ∀ a a', ‖(f a).1‖ ≤ ‖(f a').1‖ → ∃ s c, ‖(f s).1‖ = 1 ∧ s * a = a' * c) :
    ∃ (n : ℕ) (b : Fin n → O), (∀ y, ∃ a : Fin n → R, y = ∑ i, π (f (a i)) * b i) ∧
      ∀ a : Fin n → R, ∑ i, π (f (a i)) * b i = 0 → ∀ i, π (f (a i)) = 0 := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hfp : ‖(f (p : R)).1‖ = (p : ℝ)⁻¹ := by
    rw [map_natCast, show ((p : V) : ℂ_[p]) = (p : ℂ_[p]) from map_natCast V.subtype p, padicComplex_norm_p₂]
  have hpr : ‖(f ((p : R) ^ r)).1‖ = ((p : ℝ) ^ r)⁻¹ := by
    rw [map_pow, SubmonoidClass.coe_pow, norm_pow, hfp, inv_pow]
  have hν : (p : ℝ)⁻¹ ≤ ‖(f t).1‖ := hfp ▸ mx _ (by rw [hfp]; exact inv_lt_one_of_one_lt₀ hp1)
  have ht0 : (f t).1 ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hp).trans_le hν)
  have hεν : ((p : ℝ) ^ r)⁻¹ ≤ ‖(f t).1‖ :=
    le_trans (inv_anti₀ hp (le_self_pow₀ hp1.le h.pos.ne')) hν
  let P : ℕ → Prop := fun n => ∃ β : Fin n → V, independentModuloNorm f ‖(f t).1‖ β
  have hP0 : P 0 := ⟨Fin.elim0, fun a _ i => i.elim0⟩
  obtain ⟨N, ⟨β, hβ⟩, hmax⟩ : ∃ N, P N ∧ ¬ P (N + 1) :=
    ⟨_, Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0, fun h1 =>
      Nat.findGreatest_is_greatest (Nat.lt_succ_self _)
        (by obtain ⟨β', hβ'⟩ := h1; exact le_card_of_independentModuloNorm h f hεν β' hβ') h1⟩
  have hsp : ∀ y : V, ∃ a : Fin N → R, ‖(y - ∑ i, f (a i) * β i).1‖ ≤ ‖(f t).1‖ := by
    intro y
    by_contra hc
    push_neg at hc
    exact hmax ⟨_, independentModuloNorm_cons h f hεν mx β hβ y hc⟩
  have hspan := exists_norm_sub_sum_le_pow h f t ht0 β hsp
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (pow_pos hp r)) t1
  refine ⟨N, fun i => π (β i), ?_, fun a ha i => eq_zero_of_independentModuloNorm h f mx dv hpr β hβ a ha i⟩
  intro y
  obtain ⟨y', rfl⟩ := h.surj y
  obtain ⟨a, ha⟩ := hspan j y'
  refine ⟨a, ?_⟩
  have hle : ‖(f t).1‖ ^ (j + 1) ≤ ‖(f t).1‖ ^ j :=
    pow_le_pow_of_le_one (norm_nonneg _) t1.le (Nat.le_succ j)
  have h0 : π (y' - ∑ i, f (a i) * β i) = 0 := (h.ker _).2 ((ha.trans hle).trans hj.le)
  rw [map_sub, sub_eq_zero, map_sum] at h0
  rw [h0]
  exact Finset.sum_congr rfl fun i _ => map_mul _ _ _

end MumfordTateTateForms.LU
