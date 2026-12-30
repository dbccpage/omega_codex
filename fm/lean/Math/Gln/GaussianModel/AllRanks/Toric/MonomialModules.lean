import Gln.GaussianModel.AllRanks.Toric.Exactness

noncomputable section

namespace Grand.Toric

open Finset GaussianFoundations Filter Topology

variable (E : Type) [AddCommGroup E] (α : Type*) [Lattice α] [OrderBot α] [RankLattice α] (d : ℕ)

structure Monomials where
  Γ : (Val E → ℝ) → α
  act : E → α ≃o α
  rk_act (φ : E) (X : α) : rk (act φ X) = rk X
  act_eq {P : Val E → ℝ} (φ : E) : IsPolytope P → act φ (Γ P) = Γ (P + lin φ)
  cover {ι : Type} {s : Finset ι} {P : Val E → ℝ} {Q : ι → Val E → ℝ} : IsPolytope P → (∀ i, IsPolytope (Q i)) →
    (∀ ψ ∈ points P, ∃ i ∈ s, ψ ∈ points (Q i)) → Γ P ≤ s.sup fun i => Γ (Q i)
  double {P : Val E → ℝ} : IsPolytope P → rk (Γ (2 • P)) = 2 ^ d * rk (Γ P)
  near {P R : Val E → ℝ} {ε : ℝ} : IsPolytope P → IsPolytope R → 0 < ε → ∃ n : ℕ, ∀ Q, IsPolytope Q → 2 ^ n • Q ≤ R → rk (Γ (P + Q)) ≤ rk (Γ P) + ε
  pure {ι : Type} [Fintype ι] {X : α} {B : Val E → ℝ} {P A : ι → Val E → ℝ} : X ≠ ⊥ → IsPolytope B → (∀ i, IsPolytope (P i)) → (∀ i, IsPolytope (A i)) →
    (∀ i, X ≤ Γ (P i)) → (∀ i, P i + A i ≤ B) → rk (univ.sup fun i => Γ (A i)) ≤ rk (Γ B)

variable {E α d} {ι : Type} [Fintype ι] {D D' P Q R A B : Val E → ℝ} {X Y : α} (χ : ι → E)

def box : (ι → ℕ) →+ Val E → ℝ := (Fintype.linearCombination ℕ fun i => seg (χ i)).toAddMonoidHom

def pt : (ι → ℕ) →+ E := (Fintype.linearCombination ℕ χ).toAddMonoidHom

theorem box_eq (c) : box χ c = ∑ i, c i • seg (χ i) := rfl

theorem pt_eq (c) : pt χ c = ∑ i, c i • χ i := rfl

theorem box_apply (c G) : box χ c G = ∑ i, c i * seg (χ i) G := by simp [box_eq]

theorem apply_pt (c) (G : Val E) : G (pt χ c) = ∑ i, c i * G (χ i) := by simp [pt_eq]

@[simp] theorem box_single [DecidableEq ι] (i n) : box χ (Pi.single i n) = n • seg (χ i) := Fintype.linearCombination_apply_single ..

@[simp] theorem pt_single [DecidableEq ι] (i n) : pt χ (Pi.single i n) = n • χ i := Fintype.linearCombination_apply_single ..

theorem isZonotope_box (c) : IsZonotope (box χ c) := .sum fun _ _ => .nsmul (.seg _) _

@[simp, fun_prop] theorem isPolytope_box (c) : IsPolytope (box χ c) := (isZonotope_box χ c).polytope

@[gcongr] theorem box_mono {a b} (h : a ≤ b) : box χ a ≤ box χ b := sum_le_sum fun i _ => nsmul_le_nsmul_left (seg_nonneg _) (h i)

theorem box_nonneg (c) : 0 ≤ box χ c := by simpa using box_mono χ (zero_le (a := c))

theorem pt_le_box {a b} (h : a ≤ b) : lin (pt χ a) ≤ box χ b :=
  le_trans (by rw [pt_eq, box_eq, map_sum]; gcongr; rw [map_nsmul]; gcongr; exact lin_le_seg _) (box_mono χ h)

theorem double_induction [DecidableEq ι] {p : ℕ → (ι → ℕ) → Prop} {s : Finset ι} {c : ι → ℕ} (z : ∀ i ∉ s, c i = 0) (base : p 0 c)
    (step : ∀ n c, (∀ i ∉ s, c i = 0) → ∀ i ∈ s, p n c → p (n + 1) (c + Pi.single i (c i))) : p #s (2 • c) := by
  have key t (l : t ⊆ s) : p #t fun i => if i ∈ t then 2 * c i else c i := by
    induction t using Finset.induction with
    | empty => exact base
    | insert i t n ih =>
      rw [insert_subset_iff] at l
      convert step _ _ (by simp +contextual [z]) i l.1 (ih l.2) using 1
      · exact card_insert_of_notMem n
      · ext j; by_cases e : j = i <;> simp [e, n, two_mul]
  convert key s subset_rfl using 2 with i
  by_cases m : i ∈ s <;> simp [m, z]

namespace Monomials

variable (M : Monomials E α d)

theorem mono (l : P ≤ Q) (p : IsPolytope P := by fun_prop) (q : IsPolytope Q := by fun_prop) : M.Γ P ≤ M.Γ Q := by
  simpa using M.cover (s := {()}) p (fun _ => q) fun _ m => ⟨(), by simp, points_mono l m⟩

theorem rk_add_lin (p : IsPolytope P) (φ : E) : rk (M.Γ (P + lin φ)) = rk (M.Γ P) := by rw [← M.act_eq φ p, M.rk_act]

theorem rk_pow (p : IsPolytope P) (n : ℕ) : rk (M.Γ (2 ^ n • P)) = (2 ^ n) ^ d * rk (M.Γ P) := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ', mul_smul, M.double (p.nsmul _), h]; ring

def Sec (D : Val E → ℝ) (X : α) : Prop := ∃ s : Finset (Val E → ℝ), (∀ P ∈ s, IsPolytope P ∧ X ≤ M.Γ P) ∧ ∀ G, ∃ P ∈ s, P G ≤ D G

variable {M}

theorem Sec.act (h : M.Sec D X) (φ : E) : M.Sec (D + lin φ) (M.act φ X) :=
  have ⟨s, a, b⟩ := h
  ⟨s.map (addRightEmbedding (lin φ)), forall_mem_map.2 fun P m => ⟨(a P m).1.add (by simp), ((M.act φ).monotone (a P m).2).trans (M.act_eq φ (a P m).1).le⟩, by simpa⟩

theorem Sec.inf (h : M.Sec D X) (k : M.Sec D' Y) (l : ∀ G, D G ≤ A G ∨ D' G ≤ A G) : M.Sec A (X ⊓ Y) := by
  classical
  obtain ⟨s, a, b⟩ := h
  obtain ⟨t, c, e⟩ := k
  exact ⟨s ∪ t, forall_mem_union.2 ⟨fun P m => (a P m).imp_right inf_le_of_left_le, fun P m => (c P m).imp_right inf_le_of_right_le⟩, fun G =>
    (l G).elim (fun l => (b G).imp fun _ h => ⟨mem_union_left _ h.1, h.2.trans l⟩) fun l => (e G).imp fun _ h => ⟨mem_union_right _ h.1, h.2.trans l⟩⟩

variable (M) [Module ℚ E]

theorem span (p : IsPolytope P) (φ : E) : M.Γ (P + seg φ + seg φ) = M.Γ (P + seg φ) ⊔ M.Γ (P + seg φ + lin φ) := by
  refine le_antisymm ((M.cover (s := univ) (Q := ![P + seg φ, P + seg φ + lin φ]) (by fun_prop) (by simp; constructor <;> fun_prop) fun ψ m => ?_).trans (by simp))
    (sup_le (M.mono (by simp [seg_nonneg])) (M.mono (by simp [lin_le_seg])))
  rw [add_assoc, ← two_nsmul, ← seg_nsmul, points_add p (by simp)] at m
  obtain ⟨a, m, _, n, rfl⟩ := m
  obtain ⟨t, ⟨u, v⟩, rfl⟩ := mem_points_seg.1 n
  rcases le_total (2 * t) 1 with l | l
  · exact ⟨0, mem_univ _, add_mem_points m (mem_points_seg.2 ⟨2 * t, ⟨by linarith, l⟩, by module⟩)⟩
  · refine ⟨1, mem_univ _, Set.mem_of_eq_of_mem ?_ (add_mem_points (add_mem_points m (mem_points_seg.2 ⟨2 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩)) (mem_points.2 le_rfl))⟩
    module

theorem rk_double_add (p : IsPolytope P) (φ : E) : rk (M.Γ (P + seg φ + seg φ)) + rk (M.Γ P) ≤ 2 * rk (M.Γ (P + seg φ)) := by
  have : M.Γ (P + lin φ) ≤ M.Γ (P + seg φ) ⊓ M.Γ (P + seg φ + lin φ) := le_inf (M.mono (by simp [lin_le_seg])) (M.mono (by simp [seg_nonneg]))
  grw [M.span p, ← M.rk_add_lin p φ, this, rk_sup_add_inf, M.rk_add_lin (by fun_prop), two_mul]

theorem rk_box_double {s : Finset ι} {c : ι → ℕ} (z : ∀ i ∉ s, c i = 0) : rk (M.Γ (box χ (2 • c))) ≤ 2 ^ #s * rk (M.Γ (box χ c)) := by
  classical
  refine double_induction (p := fun n b => rk (M.Γ (box χ b)) ≤ 2 ^ n * rk (M.Γ (box χ c))) z (by simp) fun n b _ i _ h => ?_
  have := M.rk_double_add (isPolytope_box χ (Function.update b i 0)) (b i • χ i)
  rw [seg_nsmul, ← box_single, ← map_add, ← map_add, show Function.update b i 0 + Pi.single i (b i) = b by ext j; by_cases e : j = i <;> simp [e]] at this
  rw [pow_succ]; linarith [rk_nonneg (M.Γ (box χ (Function.update b i 0)))]

theorem rk_box_eq_zero {s : Finset ι} {c : ι → ℕ} (z : ∀ i ∉ s, c i = 0) (l : #s < d) : rk (M.Γ (box χ c)) ≤ 0 := by
  have := M.rk_box_double χ z
  rw [map_nsmul, M.double (by simp)] at this
  nlinarith [pow_lt_pow_right₀ (one_lt_two (α := ℝ)) l]

theorem le_rk {c : ℝ} (p : IsPolytope P) (r : IsPolytope R) (h : ∀ n : ℕ, (2 ^ n) ^ d * c ≤ rk (M.Γ (R + 2 ^ n • P))) : c ≤ rk (M.Γ P) := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨n, l⟩ := M.near p r e
  have q := r.div_natCast (2 ^ n)
  have e : (2 ^ n • fun G => R G / (2 ^ n : ℕ)) = R := by ext; simp [mul_div_cancel₀]
  refine le_trans (le_of_mul_le_mul_left ((h n).trans ?_) (by positivity)) (l _ q e.le)
  rw [← M.rk_pow (p.add q), smul_add, e, add_comm]

theorem Sec.rk_le {M : Monomials E α d} (h : M.Sec (B - A) X) (n : X ≠ ⊥) (a : IsPolytope A) (b : IsPolytope B) : rk (M.Γ A) ≤ rk (M.Γ B) := by
  obtain ⟨s, u, v⟩ := h
  have t (P : s) := (u P P.2).1.toric.sub (b.toric.sub a.toric)
  obtain ⟨Z, z, c⟩ := exists_cover t fun G => let ⟨P, m, l⟩ := v G; ⟨⟨P, m⟩, sub_nonpos.2 l⟩
  obtain ⟨H, h, dom⟩ := exists_dominates t
  replace z := z.polytope
  have key C (p : IsPolytope C) : rk (M.Γ (Z + H + C + A)) ≤ rk (M.Γ (Z + H + C + B)) := by
    have q P := ((z.add p).add a).add (dom P).2
    refine (rk_mono (M.cover (by fun_prop) q fun ψ m => ?_)).trans (M.pure n (by fun_prop) (fun P : s => (u P P.2).1) q (fun P => (u P P.2).2) fun P => le_of_eq (by ring))
    exact (c (H + C + A) (by fun_prop) ψ (by simpa only [add_assoc] using m)).imp fun P l => ⟨mem_univ _, mem_points.2 (by linear_combination l)⟩
  have (k : ℕ) : ∀ C, IsPolytope C → rk (M.Γ (Z + H + C + k • A)) ≤ rk (M.Γ (Z + H + C + k • B)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun C p => le_trans (le_of_eq ?_) ((key (C + k • A) (by fun_prop)).trans (le_trans (le_of_eq ?_) ((ih _ (p.add b)).trans_eq ?_))) <;>
        congr 2 <;> module
  exact M.le_rk b ((z.add h).sub_lin (z.add h).nonempty.some) fun n => by
    grw [← M.rk_pow a, sub_add_eq_add_sub, sub_eq_add_neg, ← map_neg, M.rk_add_lin (by fun_prop)]
    refine le_trans ?_ ((this (2 ^ n) 0 .zero).trans (by simp))
    rw [← M.rk_add_lin (a.nsmul _) (z.add h).nonempty.some]
    exact rk_mono (M.mono (by linear_combination mem_points.1 (z.add h).nonempty.some_mem))

theorem exists_bound (p : IsPolytope P) : ∃ C, ∀ t : ℚ, 0 < t → rk (M.Γ ((t : ℝ) • P)) ≤ C * t ^ d := by
  refine ⟨2 ^ d * rk (M.Γ (P ⊔ 0)), fun t z => ?_⟩
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (t : ℝ)⁻¹ one_lt_two
  obtain ⟨m, a, b⟩ := exists_nat_pow_near ((inv_le_iff_one_le_mul₀ (mod_cast z)).1 l.le) one_lt_two
  have q := p.ratCast_smul z.le
  have := rk_mono (M.mono (P := 2 ^ n • (t : ℝ) • P) (Q := 2 ^ (m + 1) • (P ⊔ 0)) fun G => by
    simp only [Pi.smul_apply]; push_cast [nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by positivity)).trans (mul_le_mul_of_nonneg_right b.le (le_max_right ..)))
  have := rk_nonneg (M.Γ (P ⊔ 0))
  rename_i h
  grw [M.rk_pow q, M.rk_pow (p.sup .zero), pow_succ, a] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (by positivity)

end Monomials

end Grand.Toric
