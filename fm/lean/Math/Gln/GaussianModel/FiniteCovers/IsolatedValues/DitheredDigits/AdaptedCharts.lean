import Gln.GaussianModel.FiniteCovers.Entropy.Defs
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Set Function

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] {size stage : ι → ℕ} {k k' : ι → Ω → ℤ}

def part (k : ι → Ω → ℤ) (S : Set ι) (x : Ω) (l : S) : ℤ := k l x

omit [Fintype Ω] [Fintype ι] in
theorem part_eq {S : Set ι} {x y} : part k S x = part k S y ↔ ∀ l ∈ S, k l x = k l y := by simp [funext_iff, part]

structure IsChart (size : ι → ℕ) (k : ι → Ω → ℤ) : Prop where
  mem (l x) : k l x ∈ Ico 0 (size l : ℤ)
  inj {x y} : (∀ l, k l x = k l y) → x = y
  card : Fintype.card Ω = ∏ l, size l

structure Adapted (size stage : ι → ℕ) (k k' : ι → Ω → ℤ) : Prop where
  mem (l x) : k' l x ∈ Ico 0 (size l : ℤ)
  iff {l x y} : (∀ l', stage l < stage l' → k l' x = k l' y) → (k' l x = k' l y ↔ k l x = k l y)

omit [Fintype Ω] in
theorem Adapted.agree (a : Adapted size stage k k') {S : Set ι} (up : ∀ l ∈ S, ∀ l', stage l < stage l' → l' ∈ S) {x y} :
    (∀ l ∈ S, k' l x = k' l y) ↔ ∀ l ∈ S, k l x = k l y := by
  refine ⟨fun h => ?_, fun h l m => (a.iff fun l' s => h l' (up l m l' s)).2 (h l m)⟩
  by_contra! n
  obtain ⟨l, ⟨m, ne⟩, top⟩ := exists_max_image {l ∈ S | k l x ≠ k l y} stage (toFinite _) n
  exact ne ((a.iff fun l' s => by_contra fun e => (top l' ⟨up l m l' s, e⟩).not_gt s).1 (h l m))

namespace IsChart
variable (h : IsChart size k)
include h

theorem adapted (a : Adapted size stage k k') : IsChart size k' :=
  ⟨a.mem, fun e => h.inj fun l => (a.agree (S := univ) (by simp)).1 (fun l _ => e l) l trivial, h.card⟩

theorem exists_equiv : ∃ e : Ω ≃ ∀ l, Ico 0 (size l : ℤ), ∀ x l, e x l = k l x := by
  classical
  refine ⟨.ofBijective (fun x l => ⟨k l x, h.mem l x⟩) ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ?_⟩), fun _ _ => rfl⟩
  · exact h.inj fun l => congrArg Subtype.val (congrFun e l)
  · simp [h.card]

theorem ent_eq [Nonempty Ω] (l) : ent (k l) = Real.logb 2 (size l) := by
  classical
  obtain ⟨e, he⟩ := h.exists_equiv
  have := ((Lens.ofEquiv e).trans (.apply l)).uniform.ent_self
  rw [ent_congr (k' := k l) (by simp [← he, Subtype.ext_iff])] at this
  simpa using this

end IsChart

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {M : Model G Ω}

structure Flags (M : Model G Ω) (k : ι → Ω → ℤ) where
  q : (ι → ℝ) → L.SubspaceFlag
  const (c) : (q c).In (C ·)
  onSites (c) : (q c).In (On G.sites ·)
  mean (c) : (q c).mean = 0
  add (c c') : q (c + c') = q c + q c'
  pair_eq (c c') : pair (q c) (q c') = ∑ l, c l * c' l * ent (k l)
  smul (c) {t : ℝ} : 0 ≤ t → q (t • c) = t • q c
  flag (S : Set ι) : q (S.indicator 1) = M.flag (part k S)
  neg (S : Set ι) : q (-S.indicator 1) = M.neg (part k Sᶜ)

theorem IsChart.nonempty_flags (h : IsChart size k) (M : Model G Ω) : Nonempty (Flags M k) := by
  obtain ⟨e, he⟩ := h.exists_equiv
  obtain ⟨q, a, b, c, d⟩ := M.exists_chart e
  have same (S : Set ι) (x y) : S.domRestrict (e x) = S.domRestrict (e y) ↔ part k S x = part k S y := by
    rw [part_eq]; simp [funext_iff, ← he, Subtype.ext_iff]
  refine ⟨q, fun c => (a c).1, fun c => (a c).2.1, fun c => by simp [Flag.mean, (a c).2.2], fun c c' => (b c c').1, fun c c' => ?_, fun x t => c x t,
    fun S => (d S).1.trans (M.flag_congr (same S)), fun S => ?_⟩
  · rw [(b c c').2]; congr! 2; exact ent_congr (by simp [← he, Subtype.ext_iff])
  · simpa using (d Sᶜ).2.trans (M.neg_congr (same _))

namespace Flags
variable (F : Flags M k) {A : L.SubspaceFlag} {R c c' : ι → ℝ} {κ κ' : ℝ}

theorem exists_gate_smul_eq_of_monotone (h : IsChart size k) (a : Adapted size stage k k') : ∃ g : Aut L, (∀ S, g • M.neg (part k S) = M.neg (part k' S)) ∧
    ∀ c : ι → ℕ, (∀ l l', stage l < stage l' → c l ≤ c l') → g • F.q (c ·) = F.q (c ·) := by
  obtain ⟨e, he⟩ := h.exists_equiv
  obtain ⟨e', he'⟩ := (h.adapted a).exists_equiv
  have same (S) : (fun x => part k S ((e.trans e'.symm).symm x)) = part k' S := by ext; simp [part, ← he, ← he']
  have fix (S : Set ι) (up : ∀ l ∈ S, ∀ l', stage l < stage l' → l' ∈ S) : M.gate (e.trans e'.symm) • F.q (S.indicator 1) = F.q (S.indicator 1) := by
    rw [F.flag, M.gate_smul_flag_eq_flag_comp_symm, same]; exact M.flag_congr fun x y => by simp only [part_eq, a.agree up]
  refine ⟨M.gate (e.trans e'.symm), fun S => by rw [M.gate_smul_neg, same], fun c mono => ?_⟩
  have (t : ℕ) : M.gate (e.trans e'.symm) • F.q (fun l => (min (c l) t : ℕ)) = F.q fun l => (min (c l) t : ℕ) := by
    induction t with
    | zero => simpa using fix ∅ (by simp)
    | succ t ih =>
      have : (fun l => ((min (c l) (t + 1) : ℕ) : ℝ)) = (fun l => ((min (c l) t : ℕ) : ℝ)) + {l | t < c l}.indicator 1 := by
        ext l; simp only [Pi.add_apply, indicator_apply, mem_ofPred_eq, Pi.one_apply]; split_ifs <;> norm_cast <;> omega
      rw [this, F.add, Aut.smul_add, ih, fix _ fun l m l' s => m.trans_le (mono l l' s)]
  simpa only [min_eq_left (Finset.le_sup (f := c) (Finset.mem_univ _))] using this (Finset.univ.sup c)

theorem add_neg (h : IsChart size k) (a : Adapted size stage k k') {B : ℕ} (b : 1 < B) (T : Set ι) :
    F.q (fun l => B ^ stage l) + M.neg (part k' Tᶜ) = F.q ((fun l => (B : ℝ) ^ stage l) - T.indicator 1) := by
  classical
  obtain ⟨g, move, fix⟩ := F.exists_gate_smul_eq_of_monotone h a
  have one (l) : 1 ≤ B ^ stage l := Nat.one_le_pow _ _ (by omega)
  have x := fix (fun l => B ^ stage l) fun l l' s => (Nat.pow_lt_pow_right b s).le
  have y := fix (fun l => B ^ stage l - if l ∈ T then 1 else 0) fun l l' s => by have := Nat.pow_lt_pow_right b s; split_ifs <;> omega
  rw [show (fun l => ((B ^ stage l - if l ∈ T then 1 else 0 : ℕ) : ℝ)) = (fun l => (B : ℝ) ^ stage l) - T.indicator 1 by
    ext l; by_cases m : l ∈ T <;> simp [m, one]] at y
  push_cast at x
  rw [← y, sub_eq_add_neg, F.add, Aut.smul_add, x, F.neg, move]

include F in
theorem given_id [Nonempty Ω] (h : IsChart size k) (T : Finset ι) : given id (part k (↑T)ᶜ) = ∑ l ∈ T, Real.logb 2 (size l) := by
  classical
  rw [← Real.sq_sqrt (given_nonneg _ _), ← M.norm_neg, ← F.neg, ← pair_self, F.pair_eq]
  simp [indicator_apply, h.ent_eq]

theorem norm_neg (c) : ‖F.q (-c)‖ = ‖F.q c‖ := by
  rw [← sq_eq_sq₀ (by simp) (by simp), ← pair_self, ← pair_self, F.pair_eq, F.pair_eq]; simp

theorem le_pair (A : L.SubspaceFlag) (c c') : pair A (F.q c) + pair A (F.q c') ≤ pair A (F.q (c + c')) := F.add c c' ▸ le_pair_add_right ..

theorem pair_le (A : L.SubspaceFlag) (c c') : pair A (F.q c) ≤ pair A (F.q (c + c')) + ‖A‖ * ‖F.q c'‖ := by
  linarith [F.le_pair A c c', (abs_le.1 (abs_pair_le A (F.q c'))).1]

def Falls (A : L.SubspaceFlag) (R c : ι → ℝ) (κ : ℝ) : Prop := ∃ t ≥ (0 : ℝ), t * pair A (F.q R) ≤ pair A (F.q (t • R - c)) + κ

theorem falls_norm (A R c) : F.Falls A R c (‖A‖ * ‖F.q c‖) :=
  ⟨0, le_rfl, by have := (abs_le.1 (abs_pair_le A (F.q (-c)))).1; simp [F.norm_neg] at this ⊢; linarith⟩

variable {F}

theorem Falls.mono (h : F.Falls A R c κ) (l : κ ≤ κ') : F.Falls A R c κ' := h.imp fun _ h => ⟨h.1, by linarith [h.2]⟩

theorem Falls.add : F.Falls A R c κ → F.Falls A R c' κ' → F.Falls A R (c + c') (κ + κ') := fun ⟨s, p, h⟩ ⟨t, p', h'⟩ => ⟨s + t, by positivity, by
  rw [add_smul, add_sub_add_comm]; linarith [F.le_pair A (s • R - c) (t • R - c')]⟩

theorem Falls.sum {α : Type*} {s : Finset α} {c : α → ι → ℝ} {κ : α → ℝ} (h : ∀ a ∈ s, F.Falls A R (c a) (κ a)) :
    F.Falls A R (∑ a ∈ s, c a) (∑ a ∈ s, κ a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, zero_le_one, by simp⟩
  | cons a s _ ih => simp only [Finset.sum_cons, Finset.forall_mem_cons] at h ⊢; exact h.1.add (ih h.2)

theorem Falls.pair_le (h : F.Falls A R c κ) : pair A (F.q c) ≤ κ := by
  obtain ⟨t, p, h⟩ := h
  have := F.le_pair A (t • R - c) c
  rw [sub_add_cancel, F.smul _ p, pair_smul_right _ _ p] at this
  linarith

variable (F) [DecidableEq ι]

theorem single (l) : F.q (Pi.single l 1) = M.flag (k l) := by
  rw [show (Pi.single l 1 : ι → ℝ) = ({l} : Set ι).indicator 1 by ext; simp [Pi.single_apply], F.flag]
  exact M.flag_congr (by simp [part_eq])

theorem norm_single (l) {t : ℝ} (p : 0 ≤ t) : ‖F.q (Pi.single l t)‖ = t * √(ent (k l)) := by
  rw [← M.norm_flag, ← F.single, ← Flag.norm_smul _ p, ← F.smul _ p, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem falls_offset {l l' : ι} (ne : l ≠ l') {α : Type} {ρ : Ω → α} (blind : 0 ≤ pair A (M.neg ρ)) (free : info (k l) ρ = 0)
    (all : ∀ x y, ρ x = ρ y → k l x = k l y → x = y) (rest : ∀ m, m ≠ l → m ≠ l' → (k m).FactorsThrough ρ) (pos : ∀ m, 0 < R m) :
    F.Falls A R (Pi.single l 1) (2 * ‖A‖ * (R l' / R l * √(ent (k l')))) := by
  set c : ι → ℝ := fun m => if m = l ∨ m = l' then 0 else R m / R l
  have p (m) : 0 ≤ R m / R l := (div_pos (pos m) (pos l)).le
  have t : 0 ≤ (R l)⁻¹ := inv_nonneg.2 (pos l).le
  have small : ‖M.neg ρ‖ ^ 2 ≤ ent (k l) := by rw [M.norm_neg, Real.sq_sqrt (given_nonneg ..)]; exact given_le_of_carry _ all
  have opp : F.q (Pi.single l 1) + M.neg ρ = 0 := by
    rw [add_eq_zero_iff_pair, F.single, M.pair_flag_neg, M.norm_flag, Real.sq_sqrt (ent_nonneg _)]; linarith [M.pair_flag_le (k l) ρ]
  have low : 0 ≤ pair (M.neg ρ) (F.q c) := by
    rw [← Finset.univ_sum_single c]
    have zero : F.q 0 = 0 := by simpa using F.smul 0 le_rfl
    refine Finset.sum_induction _ (fun c => 0 ≤ pair (M.neg ρ) (F.q c)) (fun a b x y => (add_nonneg x y).trans (F.le_pair ..)) (by simp [zero]) fun m _ => ?_
    simp only [c]; split_ifs with e
    · simp [zero]
    · rw [← mul_one (R m / R l), ← smul_eq_mul, Pi.single_smul, F.smul _ (p m), pair_smul_right _ _ (p m), F.single, Flag.pair_comm, M.pair_flag_neg,
        M.pair_flag_of_factors (rest m (by tauto) (by tauto))]
      simp
  have e1 : pair (F.q (Pi.single l 1)) (F.q (c + Pi.single l 1)) = ent (k l) := by simp [F.pair_eq, Pi.single_apply, c]
  have e2 : pair (F.q c) (F.q (Pi.single l 1)) = 0 := by simp [F.pair_eq, Pi.single_apply, c]
  have key : F.q (c + Pi.single l 1) + M.neg ρ = F.q c := by
    apply eq_of_le_pair
    have a := pair_add_pair_nonpos opp (F.q (c + Pi.single l 1))
    have b := le_pair_add_left (F.q (c + Pi.single l 1)) (M.neg ρ) (F.q c)
    rw [e1, Flag.pair_comm] at a
    rw [Flag.norm_add_sq]; rw [F.add] at a b ⊢
    rw [pair_add_self] at b; rw [Flag.norm_add_sq, F.norm_single _ zero_le_one, one_mul, Real.sq_sqrt (ent_nonneg _)]; linarith
  have main := le_pair_add_right A (F.q (c + Pi.single l 1)) (M.neg ρ)
  set s : ι → ℝ := Pi.single l' (R l' / R l)
  have split : (R l)⁻¹ • R = c + s + Pi.single l 1 := by
    ext m; have := (pos l).ne'
    by_cases a : m = l
    · simp [c, s, a, ne, this]
    · by_cases b : m = l' <;> simp [c, s, a, b, ne.symm, div_eq_inv_mul]
  refine ⟨_, t, ?_⟩
  have x := F.pair_le A (c + s + Pi.single l 1) (-s)
  rw [F.norm_neg, show c + s + Pi.single l 1 + -s = c + Pi.single l 1 by abel] at x
  rw [← pair_smul_right _ _ t, ← F.smul _ t, split, add_sub_cancel_right, ← F.norm_single _ (p l')]
  rw [key] at main
  linarith [F.pair_le A c s]

end Flags
end FiniteCoverTheory.Isolation.Dither
