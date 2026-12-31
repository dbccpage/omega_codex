import Gln.GaussianModel.AllRanks.Toric.SegmentSums

noncomputable section
namespace FormsAsCovers.Powers.Vol
open Finset GaussianFoundations Filter Topology Grand
open Grand.Toric hiding Monomials

variable (E : Type) [AddCommGroup E] (α : Type*) [Lattice α] [OrderBot α] [RankLattice α] (d : ℝ)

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

namespace Monomials

variable (M : Monomials E α d)

theorem mono (l : P ≤ Q) (p : IsPolytope P := by fun_prop) (q : IsPolytope Q := by fun_prop) : M.Γ P ≤ M.Γ Q := by
  simpa using M.cover (s := {()}) p (fun _ => q) fun _ m => ⟨(), by simp, points_mono l m⟩

theorem rk_add_lin (p : IsPolytope P) (φ : E) : rk (M.Γ (P + lin φ)) = rk (M.Γ P) := by rw [← M.act_eq φ p, M.rk_act]

theorem rk_pow (p : IsPolytope P) (n : ℕ) : rk (M.Γ (2 ^ n • P)) = (2 ^ d) ^ n * rk (M.Γ P) := by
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
  nlinarith [Real.rpow_natCast 2 #s ▸ Real.rpow_lt_rpow_of_exponent_lt one_lt_two l]

theorem le_rk {c : ℝ} (p : IsPolytope P) (r : IsPolytope R) (h : ∀ n : ℕ, (2 ^ d) ^ n * c ≤ rk (M.Γ (R + 2 ^ n • P))) : c ≤ rk (M.Γ P) := by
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


omit [Module ℚ E]
variable [DecidableEq ι]

def erosion (P : Val E → ℝ) (b : ι → ℕ) : α := (Iic b).inf' nonempty_Iic fun k => M.Γ (P - lin (pt χ k))

theorem le_erosion {b} : X ≤ M.erosion χ P b ↔ ∀ k ≤ b, X ≤ M.Γ (P - lin (pt χ k)) := by simp [erosion]

theorem erosion_le (b) : M.erosion χ P b ≤ M.Γ P := by simpa using (M.le_erosion χ).1 le_rfl 0 zero_le

theorem sec_erosion (p : IsPolytope P) (b) : M.Sec (P - box χ b) (M.erosion χ P b) := by
  classical
  refine ⟨(Iic b).image fun k => P - lin (pt χ k), forall_mem_image.2 fun k m => ⟨by fun_prop, inf'_le _ m⟩, fun G =>
    exists_mem_image.2 ⟨fun i => if 0 ≤ G (χ i) then b i else 0, mem_Iic.2 fun i => by dsimp; split_ifs <;> omega, ?_⟩⟩
  simp only [Pi.sub_apply, lin_apply, apply_pt, box_apply]
  gcongr _ - ∑ i, ?_ with i
  split_ifs with h; exacts [by simp [seg, h], by simp [seg, le_of_not_ge h]]

theorem erosion_succ (p : IsPolytope P) (b i) : M.erosion χ P (b + Pi.single i 1) = M.erosion χ P b ⊓ M.act (-χ i) (M.erosion χ P b) := by
  refine eq_of_forall_le_iff fun X => ?_
  have e k : P - lin (pt χ k) + lin (-χ i) = P - lin (pt χ (k + Pi.single i 1)) := by simp; ring
  simp only [erosion, map_finset_inf', le_inf_iff, le_inf'_iff, mem_Iic, Function.comp, M.act_eq _ (p.sub_lin _), e]
  refine ⟨fun h => ⟨fun k l => h k (l.trans le_self_add), fun k l => h _ (by gcongr)⟩, fun h k l => ?_⟩
  by_cases z : k i = 0
  · exact h.1 k fun j => by by_cases e : j = i; exacts [by simp [e, z], by simpa [e] using l j]
  · obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 (show Pi.single i 1 ≤ k from fun j => by by_cases e : j = i <;> simp [e]; omega)
    exact h.2 k (le_of_add_le_add_right l)

theorem erosion_convex (p : IsPolytope P) (b i) :
    2 * rk (M.erosion χ P (b + Pi.single i 1)) ≤ rk (M.erosion χ P b) + rk (M.erosion χ P (b + Pi.single i 1 + Pi.single i 1)) := by
  have ⟨u, v⟩ := le_inf_iff.1 (M.erosion_succ χ p b i).le
  have := rk_mono (sup_le v ((M.act _).monotone u))
  grw [M.erosion_succ χ p (b + _), ← M.rk_act (-χ i) (M.erosion χ P b), ← this, rk_sup_add_inf, M.rk_act, two_mul]


variable [Module ℚ E]

theorem rk_box_le {e : ℕ} (lo : e < d) (hi : d < e + 1) (a : ι → ℕ) : rk (M.Γ (box χ a)) ≤ 0 := by
  let f (c : ι → ℕ) : ℝ := ∑ J ∈ powersetCard (e + 1) univ, ∏ j ∈ J, (c j : ℝ)
  have affine (c : ι → ℕ) i : 2 * f (c + Pi.single i 1) = f c + f (c + Pi.single i 1 + Pi.single i 1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    have e (J : Finset ι) (n : i ∉ J) (c : ι → ℕ) : ∏ j ∈ J, ((c + Pi.single i 1 : ι → ℕ) j : ℝ) = ∏ j ∈ J, (c j : ℝ) :=
      prod_congr rfl fun j m => by simp [ne_of_mem_of_not_mem m n]
    by_cases m : i ∈ J
    · simp only [← mul_prod_erase J _ m, e _ (notMem_erase i J)]; simp; ring
    · simp only [e J m, two_mul]
  have ratio : (2 : ℝ) ^ d / 2 ^ (e + 1) < 1 := (div_lt_one (by positivity)).2 <| by
    rw [← Real.rpow_natCast]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mod_cast hi)
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ratio).const_mul (rk (M.Γ (box χ 1)))).mul_const (f (a + 1))
  rw [mul_zero, zero_mul] at lim
  obtain ⟨N, big⟩ := Finite.exists_le (a + 1)
  refine ge_of_tendsto lim ((eventually_ge_atTop N).mono fun n l => ?_)
  have big : a + 1 ≤ 2 ^ n • 1 := fun i => (big i).trans (l.trans (by simpa using n.lt_two_pow_self.le))
  obtain ⟨b, T⟩ := le_iff_exists_add.1 big
  have p := isPolytope_box χ (a + b)
  have := le_of_corners (T := 2 ^ n • 1) (F := fun c => rk (M.erosion χ (box χ (a + b)) (2 ^ n • 1 - c)) - rk (M.Γ (box χ 1)) * (2 ^ d / 2 ^ (e + 1)) ^ n * f c)
    (fun c i l => ?_) (fun c l z => ?_) big
  · simp only [T, add_tsub_cancel_left] at this
    have h : M.Γ (box χ a) ≤ M.erosion χ (box χ (a + b)) b := (M.le_erosion χ).2 fun k l => M.mono (by rw [map_add]; linear_combination pt_le_box χ l)
    linarith [rk_mono h]
  · obtain ⟨r, h⟩ := le_iff_exists_add.1 l
    have u := M.erosion_convex χ p r i
    rw [h, add_tsub_cancel_left, show c + Pi.single i 1 + Pi.single i 1 + r - c = r + Pi.single i 1 + Pi.single i 1 by ext; dsimp; omega,
      show c + Pi.single i 1 + Pi.single i 1 + r - (c + Pi.single i 1) = r + Pi.single i 1 by ext; dsimp; omega]
    linear_combination u - rk (M.Γ (box χ 1)) * (2 ^ d / 2 ^ (e + 1)) ^ n * affine c i
  · have sec := M.sec_erosion χ p (2 ^ n • 1 - c)
    rw [show box χ (a + b) - box χ (2 ^ n • 1 - c) = box χ c - box χ 1 by
      rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, add_tsub_cancel_of_le l, T, add_right_comm]] at sec
    have le := rk_mono ((M.erosion_le χ (2 ^ n • 1 - c)).trans (M.mono (box_mono χ (show a + b ≤ 2 ^ n • 1 by rw [T]; simp))))
    rw [map_nsmul, M.rk_pow (by simp)] at le
    let s : Finset ι := {i | c i ≠ 0}
    have v1 := rk_nonneg (M.Γ (box χ 1))
    have : 0 ≤ rk (M.Γ (box χ 1)) * (2 ^ d / 2 ^ (e + 1)) ^ n * f c := by positivity
    rcases le_or_gt #s e with k | k
    · by_cases ne : M.erosion χ (box χ (a + b)) (2 ^ n • 1 - c) = ⊥
      · rw [ne, rk_bot]; linarith
      grw [sec.rk_le ne (by simp) (by simp), M.rk_box_eq_zero χ (s := s) (by simp [s]) ((Nat.cast_le.2 k).trans_lt lo)] at le
      linarith
    obtain ⟨J, sub, card⟩ := exists_subset_card_eq k
    have : (2 ^ n) ^ (e + 1) ≤ f c := le_trans (by rw [prod_eq_pow_card (b := 2 ^ n) fun j m => by simp [z j (by simpa [s] using sub m)], card])
      (single_le_sum (f := fun J => ∏ j ∈ J, (c j : ℝ)) (fun _ _ => by positivity) (mem_powersetCard_univ.2 card))
    grw [← this, le, div_pow, pow_right_comm (2 : ℝ) n]
    exact le_of_eq (by field_simp; ring)

omit [Fintype ι] [DecidableEq ι] in
theorem exists_nat (z : 0 ≤ d) (p : IsPolytope P) (pos : 0 < rk (M.Γ P)) : ∃ e : ℕ, d = e := by
  refine ⟨⌊d⌋₊, (Nat.floor_le z).antisymm' (not_lt.1 fun lo => pos.not_ge ?_)⟩
  obtain ⟨Q, q, h⟩ := p.exists_zonotope
  obtain ⟨ψ, n, χ, e⟩ := h.exists_sum
  obtain ⟨w, m⟩ := q.nonempty
  refine le_trans ?_ (M.rk_box_le χ lo (Nat.lt_floor_add_one d) 1)
  rw [← M.rk_add_lin p w, ← M.rk_add_lin (isPolytope_box χ 1) ψ]
  exact rk_mono (M.mono (by simp only [box_eq, Pi.one_apply, one_smul]; linear_combination e + mem_points.1 m))

end Monomials
end FormsAsCovers.Powers.Vol
