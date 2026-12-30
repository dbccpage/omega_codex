import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows

open Matrix
namespace MumfordTateTateForms.LG.LevelRing.Q
variable {R κ : Type} [CommRing R] {n g : ℕ}

theorem stab (δ : Derivation ℤ R R) {s : Set R} {T : Subring R} (h : Subring.closure s ≤ T) (h' : ∀ x ∈ s, δ x ∈ T) :
    ∀ x ∈ Subring.closure s, δ x ∈ T := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact h' x hx
  | zero => simp
  | one => simp
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | neg x _ a => rw [map_neg]; exact neg_mem a
  | mul x y hx hy a b => rw [δ.leibniz]; exact add_mem (mul_mem (h hx) b) (mul_mem (h hy) a)
theorem zw (k l : Fin g) : zi k ≠ wi l := fun h => by have := congrArg Fin.val h; simp at this; omega

def Gen1 (X : Dat R n g κ) : Prop := ∀ s, X.B s = chB X.L X.u s ∧ X.G s = chG (X.B s) X.ph s
variable {X : Dat R n g κ}
theorem Gen1.base_le_chartRing_of_generated (h : Gen1 X) (s) : X.L ≤ X.B s := fun _ hx => (h s).1 ▸ Subring.subset_closure (.inl hx)
theorem Gen1.chartRing_le_largeRing_of_generated (h : Gen1 X) (s) : X.B s ≤ X.G s := fun _ hx => (h s).2 ▸ Subring.subset_closure (.inl hx)
theorem Gen1.u (h : Gen1 X) {s i} (hi : i ∈ s) (j) : X.u i j ∈ X.B s := (h s).1 ▸ Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩)
theorem Gen1.ph (h : Gen1 X) {s i} (hi : i ∈ s) (k) : X.ph i k ∈ X.G s := (h s).2 ▸ Subring.subset_closure (.inr ⟨i, hi, k, rfl⟩)
theorem Gen1.dB (h : Gen1 X) (δ : Derivation ℤ R R) {s} {T : Subring R} (le : X.B s ≤ T) (a : ∀ x ∈ X.L, δ x ∈ T)
    (b : ∀ i ∈ s, ∀ j, δ (X.u i j) ∈ T) : ∀ x ∈ X.B s, δ x ∈ T := by
  rw [(h s).1] at le ⊢
  refine stab δ le ?_
  rintro x (hx | ⟨i, hi, j, rfl⟩)
  exacts [a x hx, b i hi j]
theorem Gen1.dG (h : Gen1 X) (δ : Derivation ℤ R R) {s} (a : ∀ x ∈ X.L, δ x ∈ X.G s)
    (b : ∀ i ∈ s, ∀ j, δ (X.u i j) ∈ X.G s) (c : ∀ i ∈ s, ∀ k, δ (X.ph i k) ∈ X.G s) : ∀ x ∈ X.G s, δ x ∈ X.G s := by
  intro x hx
  rw [(h s).2] at hx
  refine stab δ (h s).2.ge ?_ x hx
  rintro x (hx | ⟨i, hi, j, rfl⟩)
  exacts [h.dB δ (h.chartRing_le_largeRing_of_generated s) a b x hx, c i hi j]
theorem Gen1.monoB (h : Gen1 X) {s t} (st : s ⊆ t) : X.B s ≤ X.B t := by
  rw [(h s).1]
  refine Subring.closure_le.2 ?_
  rintro x (hx | ⟨i, hi, j, rfl⟩)
  exacts [h.base_le_chartRing_of_generated t hx, h.u (st hi) j]
theorem Gen1.monoG (h : Gen1 X) {s t} (st : s ⊆ t) : X.G s ≤ X.G t := by
  rw [(h s).2]
  refine Subring.closure_le.2 ?_
  rintro x (hx | ⟨i, hi, j, rfl⟩)
  exacts [h.chartRing_le_largeRing_of_generated t (h.monoB st hx), h.ph (st hi) j]

variable [Fintype κ]
structure Src (X : Dat R n g κ) (F : κ → R) (F2 : κ → Fin g → Fin g → R) (ω : Fin (g + g) → R) (hf : R) : Prop where
  gen : Gen1 X
  ne : Nonempty κ
  com : (∀ s t x, X.d s (X.d t x) = X.d t (X.d s x)) ∧ (∀ s t x, X.D s (X.D t x) = X.D t (X.D s x)) ∧
    ∀ ν s x, X.D ν (X.d s x) = X.d s (X.D ν x) - ∑ t, X.c ν t s * X.d t x
  base : (∀ s, ∀ x ∈ X.L, X.d s x = 0) ∧ ∀ ν, (∀ x ∈ X.L, X.D ν x ∈ X.L) ∧ (∀ s t, X.c ν s t ∈ X.L) ∧ X.y ν ∈ X.L ∧ ∀ μ, X.D ν (X.y μ) = if ν = μ then 1 else 0
  unit : ∀ i, IsUnit (F i)
  h2 : hf + hf = 1
  hu : ∀ i j, F i * X.u i j = F j
  dω : ∀ s t, X.d s (ω t) = if s = t then hf else 0
  Dω : ∀ ν s, X.D ν (ω s) = ∑ t, X.c ν s t * ω t
  dz : ∀ i k, X.d (zi k) (F i) = F i * (X.ph i k + ω (wi k))
  dw : ∀ i k, X.d (wi k) (F i) = -(F i * ω (zi k))
  d2 : ∀ i k l, X.d (zi k) (F i * X.ph i l) = ω (wi k) * (F i * X.ph i l) + F2 i k l
  wr : ∀ k i j, ∃ a : κ × κ → X.L, F i * X.ph i k * F j - F i * (F j * X.ph j k) = ∑ p, a p * (F p.1 * F p.2)
  hs : ∀ k l i, ∃ a : κ × κ → X.L, F i * F2 i k l - F i * X.ph i k * (F i * X.ph i l) = ∑ p, a p * (F p.1 * F p.2)
  heat : ∀ ν, ∃ (α : Fin g × Fin g → X.L) (c : X.L), ∀ i, X.D ν (F i) = c * F i + ∑ s, α s * F2 i s.1 s.2
  sp : ∀ ν k l, X.c ν (wi k) (wi l) = -X.c ν (zi l) (zi k) ∧ X.c ν (wi k) (zi l) = X.c ν (wi l) (zi k)

variable {F : κ → R} {F2 : κ → Fin g → Fin g → R} {ω : Fin (g + g) → R} {hf : R} (h : Src X F F2 ω hf)
include h
namespace Src
theorem quad {i x} {a : κ × κ → X.L} (e : F i * F i * x = ∑ p, a p * (F p.1 * F p.2)) : x ∈ X.B {i} := by
  have : x = ∑ p, a p * (X.u i p.1 * X.u i p.2) := by
    refine ((h.unit i).mul (h.unit i)).mul_left_cancel ?_
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← h.hu i p.1, ← h.hu i p.2]; ring
  rw [this]
  exact sum_mem fun p _ => mul_mem (h.gen.base_le_chartRing_of_generated _ (a p).2) (mul_mem (h.gen.u (Set.mem_singleton _) _) (h.gen.u (Set.mem_singleton _) _))
theorem derivation_transition_eq_mul_sub (δ : Derivation ℤ R R) (H : κ → R) (e : ∀ i, δ (F i) = F i * H i) (i j) : δ (X.u i j) = X.u i j * (H j - H i) := by
  have := congrArg δ (h.hu i j)
  rw [δ.leibniz, e, e, smul_eq_mul, smul_eq_mul] at this
  refine (h.unit i).mul_left_cancel ?_
  linear_combination this - H j * h.hu i j
theorem uw (i j k) : X.d (wi k) (X.u i j) = 0 := by
  rw [h.derivation_transition_eq_mul_sub _ (fun _ => -ω (zi k)) fun i => by rw [h.dw]; ring]; ring
theorem uz (i j k) : X.d (zi k) (X.u i j) = X.u i j * (X.ph j k - X.ph i k) := by
  rw [h.derivation_transition_eq_mul_sub _ _ fun i => h.dz i k]; ring
theorem uB (i j k) : X.d (zi k) (X.u i j) ∈ X.B {i} := by
  obtain ⟨a, e⟩ := h.wr k j i
  refine h.quad (a := a) ?_
  rw [← e, h.uz, ← h.hu i j]; ring
theorem f2 (i k l) : F2 i k l = F i * (X.d (zi k) (X.ph i l) + X.ph i k * X.ph i l) := by
  have := h.d2 i k l
  rw [Derivation.leibniz, h.dz, smul_eq_mul, smul_eq_mul] at this
  linear_combination -this
theorem pB (i k l) : X.d (zi k) (X.ph i l) ∈ X.B {i} := by
  obtain ⟨a, e⟩ := h.hs k l i
  refine h.quad (a := a) ?_
  rw [← e, h.f2]; ring
theorem pw (i k l) : X.d (wi k) (X.ph i l) = if k = l then -1 else 0 := by
  have := h.com.1 (wi k) (zi l) (F i)
  simp only [h.dz, h.dw, map_neg, Derivation.leibniz, smul_eq_mul, map_add, h.dω, Fin.castAdd_inj, Fin.natAdd_inj] at this
  refine (h.unit i).mul_left_cancel ?_
  by_cases e : k = l
  · subst e
    simp only [if_true] at this ⊢
    linear_combination this - F i * h.h2
  · simp only [e, Ne.symm e, if_false] at this ⊢
    linear_combination this
theorem pz (i k l) : X.d (zi k) (X.ph i l) = X.d (zi l) (X.ph i k) := by
  have := h.com.1 (zi k) (zi l) (F i)
  simp only [h.dz, Derivation.leibniz, smul_eq_mul, map_add, h.dω, zw, if_false] at this
  refine (h.unit i).mul_left_cancel ?_
  linear_combination this
theorem rules : X.Rules := by
  have g := h.gen
  refine ⟨⟨h.ne, fun i => (h.unit i).mul_left_cancel (by rw [h.hu, mul_one]), fun i j k => (h.unit i).mul_left_cancel
    (by rw [← mul_assoc, h.hu, h.hu, h.hu])⟩, h.com, h.base, fun i j k => ⟨h.uw .., h.uz .., h.uB ..⟩,
    fun i k l => ⟨h.pw .., h.pz .., h.pB ..⟩, fun ν i => ?_⟩
  obtain ⟨α, c, e⟩ := h.heat ν
  have e' : ∀ i, X.D ν (F i) = F i * (c + ∑ s, α s * (X.d (zi s.1) (X.ph i s.2) + X.ph i s.1 * X.ph i s.2)) := fun i => by
    simp only [e, h.f2, mul_add (F i) c, Finset.mul_sum, mul_comm (F i) c, mul_left_comm (F i)]
  have z0 : ∀ s T, ∀ x ∈ X.L, X.d s x ∈ (T : Subring R) := fun s T x hx => h.base.1 s x hx ▸ zero_mem _
  refine ⟨fun k => ?_, fun j => ?_⟩
  · have := h.com.2.2 ν (zi k) (F i)
    rw [e', h.dz] at this
    generalize hH : (c + ∑ s, α s * (X.d (zi s.1) (X.ph i s.2) + X.ph i s.1 * X.ph i s.2) : R) = H at this
    have m : H ∈ X.G {i} := hH ▸ add_mem (g.chartRing_le_largeRing_of_generated _ (g.base_le_chartRing_of_generated _ c.2)) (sum_mem fun s _ => mul_mem (g.chartRing_le_largeRing_of_generated _ (g.base_le_chartRing_of_generated _ (α s).2))
      (add_mem (g.chartRing_le_largeRing_of_generated _ (h.pB ..)) (mul_mem (g.ph (Set.mem_singleton _) _) (g.ph (Set.mem_singleton _) _))))
    have : X.D ν (X.ph i k) = X.d (zi k) H - ∑ l, X.c ν (zi l) (zi k) * X.ph i l := by
      refine (h.unit i).mul_left_cancel ?_
      simp only [Derivation.leibniz, smul_eq_mul, map_add, h.Dω, e', hH, Fin.sum_univ_add, h.dz, h.dw, (h.sp ν k _).1, (h.sp ν k _).2,
        mul_left_comm _ (F i), mul_neg, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_add (X.c ν _ _), Finset.sum_add_distrib] at this
      linear_combination this
    rw [this]
    refine sub_mem (g.dG _ (z0 _ _) ?_ ?_ _ m) (sum_mem fun l _ => mul_mem (g.chartRing_le_largeRing_of_generated _ (g.base_le_chartRing_of_generated _ ((h.base.2 ν).2.1 ..))) (g.ph (Set.mem_singleton _) _))
    · rintro _ rfl j; exact g.chartRing_le_largeRing_of_generated _ (h.uB ..)
    · rintro _ rfl j; exact g.chartRing_le_largeRing_of_generated _ (h.pB ..)
  · have a : X.D ν (X.u i j) = ∑ s, α s * X.d (zi s.1) (X.d (zi s.2) (X.u i j)) +
        ∑ l, X.ph i l * ∑ k, (α (k, l) + α (l, k)) * X.d (zi k) (X.u i j) := by
      rw [h.derivation_transition_eq_mul_sub _ _ e', add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [add_mul, Finset.sum_add_distrib, mul_add (X.ph i _), Finset.mul_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm (f := fun l k => X.ph i l * (α (k, l) * X.d (zi k) (X.u i j)))]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [h.uz, Derivation.leibniz, smul_eq_mul, map_sub]
      ring
    have b : ∀ l, ∑ k, X.c ν (zi k) (wi l) * X.d (zi k) (X.u i j) = -∑ k, (α (k, l) + α (l, k)) * X.d (zi k) (X.u i j) := fun l => by
      have := h.com.2.2 ν (wi l) (X.u i j)
      rw [a] at this
      simp only [Fin.sum_univ_add, h.uw, map_zero, map_add, map_sum, Derivation.leibniz, smul_eq_mul, h.com.1 (wi l) (zi _),
        h.base.1 _ _ (α _).2, mul_zero, add_zero, zero_add, Finset.sum_const_zero, h.pw, mul_ite, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
      linear_combination this
    have : ∑ k, ∑ l, X.c ν (zi k) (wi l) * X.ph i l * X.d (zi k) (X.u i j) = -∑ l, X.ph i l * ∑ k, (α (k, l) + α (l, k)) * X.d (zi k) (X.u i j) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_neg, ← b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, a, add_neg_cancel_right]
    refine sum_mem fun s _ => mul_mem (g.base_le_chartRing_of_generated _ (α s).2) (g.dB _ le_rfl (z0 _ _) ?_ _ (h.uB ..))
    rintro _ rfl j; exact h.uB ..
end Src
end MumfordTateTateForms.LG.LevelRing.Q
