import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma.ElementaryMatrices
noncomputable section
namespace ArtinSoluble.Jacquet
set_option linter.unusedSectionVars false
variable {n K C M : Type} [Fintype n] [DecidableEq n] [NormedField K] [Field C] [AddCommGroup M] [Module C M]
  (ρ : Representation C (GL n K) M) (ϑ : n → Kˣ →* C)

def fix (r : n → n → ℝ) : Submodule C M where
  carrier := {v | (∀ t : n → Kˣ, (∀ k, ‖(t k : K)‖ = 1) → ρ (diag t) v = (∏ k, ϑ k (t k)) • v) ∧
    ∀ k l, k ≠ l → ∀ b : K, ‖b‖ ≤ r k l → ρ (el k l b) v = v}
  zero_mem' := by simp
  add_mem' a b := ⟨fun t h => by rw [map_add, a.1 t h, b.1 t h, smul_add], fun k l h c hc => by rw [map_add, a.2 k l h c hc, b.2 k l h c hc]⟩
  smul_mem' _ _ a := ⟨fun t h => by rw [map_smul, a.1 t h, smul_comm], fun k l h c hc => by rw [map_smul, a.2 k l h c hc]⟩

def root (i j : n) (r : ℝ) : Set (GL n K) := el i j '' {b | ‖b‖ ≤ r}

structure Digits (D : Finset K) : Prop where
  zero : 0 ∈ D
  le : ∀ d ∈ D, ‖d‖ ≤ 1
  sep : ∀ a ∈ D, ∀ b ∈ D, ‖a - b‖ < 1 → a = b
  ex : ∀ a : K, ‖a‖ ≤ 1 → ∃ d ∈ D, ‖a - d‖ < 1

structure Step (r r' : n → n → ℝ) (i j : n) (β : K) : Prop where
  ne : i ≠ j
  ne0 : β ≠ 0
  same : ∀ k l, s(k, l) ≠ s(i, j) → r k l = r' k l
  top : r' i j = ‖β‖
  small : ∀ b : K, ‖b‖ < 1 → ‖β * b‖ ≤ r i j
  le : r' j i ≤ r j i
  conc : ∀ k l m, r' k l * r' l m ≤ r' k m
  lt : ‖β‖ * r' j i < 1
  agree : ∀ s : Kˣ, ‖(s : K) - 1‖ ≤ ‖β‖ * r' j i → ϑ i s = ϑ j s

def FixedByOtherRootGroups (r : n → n → ℝ) (i j : n) (v : M) : Prop := ∀ k l, k ≠ l → s(k, l) ≠ s(i, j) → ∀ b : K, ‖b‖ ≤ r k l → ρ (el k l b) v = v

def Small (i j : n) (β : K) (v : M) : Prop := ∀ b : K, ‖b‖ < 1 → ρ (el i j (β * b)) v = v

variable {ρ ϑ} {r r' : n → n → ℝ} {i j : n} {β : K} {v : M} {D : Finset K}

theorem FixedByOtherRootGroups.apply (h : FixedByOtherRootGroups ρ r i j v) (ne : i ≠ j) (conc : ∀ k l m, r k l * r l m ≤ r k m) {b : K} (hb : ‖b‖ ≤ r i j) :
    FixedByOtherRootGroups ρ r i j (ρ (el i j b) v) := fun k l kl o c hc => by
  have e := h k l kl o c hc
  simp only [FixedByOtherRootGroups, Ne, Sym2.eq_iff] at h o
  rw [← rep_mul]
  rcases eq_or_ne k j with rfl | a
  · rw [elementary_commutator_right ne kl (by grind), rep_mul, h i l (by grind) (by grind) _ (by rw [norm_neg]; exact (norm_mul_le_of_le hb hc).trans (conc _ _ _)),
      rep_mul, e]
  rcases eq_or_ne l i with rfl | a'
  · rw [elementary_commutator_left ne kl a, rep_mul, h k j a (by grind) _ ((norm_mul_le_of_le hc hb).trans (conc _ _ _)), rep_mul, e]
  · rw [elementary_comm ne kl a a', rep_mul, e]

theorem low (hv : v ∈ fix ρ ϑ r) (ne : i ≠ j) {b c : K} {s : Kˣ} (e : s = 1 + β * b * c) (hs : ‖(s : K)‖ = 1) (hc : ‖c‖ ≤ r j i) :
    ρ (el j i c) (ρ (el i j (β * b)) v) = (ϑ j s / ϑ i s) • ρ (el i j (β * (b / s))) v := by
  have key k (s : Kˣ) (hs : ‖(s : K)‖ = 1) : ρ (dg k s) v = ϑ k s • v := by
    rw [dg, hv.1 _ fun l => by by_cases e : l = k <;> simp [e, hs], Fintype.prod_eq_single k fun l e => by simp [e]]; simp
  rw [← rep_mul, elementary_mul_elementary_opposite ne e, rep_mul, hv.2 _ _ ne.symm _ (by simpa [hs]), rep_mul, key _ _ hs, map_smul, rep_mul,
    key _ _ (by simpa), map_smul, smul_smul, map_inv, mul_div_assoc, ← div_eq_mul_inv]

theorem Small.congr (h : Small ρ i j β v) {a b : K} (e : ‖a - b‖ < 1) : ρ (el i j (β * a)) v = ρ (el i j (β * b)) v := by
  rw [← add_sub_cancel b a, mul_add, elementary_add, rep_mul, h _ e]

theorem Digits.norm (hD : Digits D) {d : K} (h : d ∈ D) (h0 : d ≠ 0) : ‖d‖ = 1 :=
  (hD.le d h).eq_of_not_lt fun c => h0 (hD.sep d h 0 hD.zero (by simpa))

theorem Small.sum (h : Small ρ i j β v) (hD : Digits D) (m : K → K) (le : ∀ d ∈ D, ‖m d‖ ≤ 1)
    (sep : ∀ a ∈ D, ∀ b ∈ D, ‖m a - m b‖ = ‖a - b‖) [IsUltrametricDist K] :
    ∑ d ∈ D, ρ (el i j (β * m d)) v = ∑ d ∈ D, ρ (el i j (β * d)) v := by
  choose f hf near using fun d hd => hD.ex _ (le d hd)
  have inj a ha b hb (e : f a ha = f b hb) : a = b := hD.sep a ha b hb <| by
    rw [← sep a ha b hb, ← sub_add_sub_cancel _ (f a ha)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (near a ha) (by rw [e, norm_sub_rev]; exact near b hb))
  refine Finset.sum_bij f hf inj (fun b hb => ?_) fun a ha => h.congr (near a ha)
  obtain ⟨a, ha, e⟩ := Finset.surj_on_of_inj_on_of_card_le f hf (fun a b ha hb => inj a ha b hb) le_rfl b hb
  exact ⟨a, ha, e.symm⟩

variable [IsUltrametricDist K]

theorem norm_eq_one {s : K} (h : ‖s - 1‖ < 1) : ‖s‖ = 1 := by
  rw [← sub_add_cancel s 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h.ne), norm_one, max_eq_right h.le]

theorem Small.sum_div (h : Small ρ i j β v) (hD : Digits D) {s : K} (hs : ‖s‖ = 1) :
    ∑ d ∈ D, ρ (el i j (β * (d / s))) v = ∑ d ∈ D, ρ (el i j (β * d)) v :=
  h.sum hD (· / s) (by simpa [hs] using hD.le) (by simp [← sub_div, hs])

theorem exists_mul (h0 : β ≠ 0) (b : K) : ∃ a, b = β * a := ⟨b / β, by field_simp⟩

theorem Small.fixed (h : Small ρ i j β v) (hD : Digits D) {a : K} (ha : ‖a‖ ≤ 1) :
    ρ (el i j (β * a)) (∑ d ∈ D, ρ (el i j (β * d)) v) = ∑ d ∈ D, ρ (el i j (β * d)) v := by
  simp only [map_sum, ← rep_mul, ← elementary_add, ← mul_add]
  exact h.sum hD (a + ·) (fun d hd => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (hD.le d hd))) (by simp)

theorem Digits.mem_root (hD : Digits D) {d : K} (h : d ∈ D) : el i j (β * d) ∈ root i j ‖β‖ :=
  ⟨_, (norm_mul_le_of_le le_rfl (hD.le d h)).trans_eq (mul_one _), rfl⟩

namespace Step
variable (S : Step ϑ r r' i j β)
include S

theorem mem (eig : ∀ t : n → Kˣ, (∀ k, ‖(t k : K)‖ = 1) → ρ (diag t) v = (∏ k, ϑ k (t k)) • v) (o : FixedByOtherRootGroups ρ r' i j v)
    (up : ∀ a : K, ‖a‖ ≤ 1 → ρ (el i j (β * a)) v = v) (down : ∀ c : K, ‖c‖ ≤ r' j i → ρ (el j i c) v = v) : v ∈ fix ρ ϑ r' := by
  refine ⟨eig, fun k l h b hb => ?_⟩
  rcases ne_or_eq s(k, l) s(i, j) with e | e
  · exact o k l h e b hb
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := exists_mul S.ne0 b
    exact up a (by simpa [S.top, S.ne0] using hb)
  · exact down b hb

variable (hv : v ∈ fix ρ ϑ r)
include hv

theorem isSmall : Small ρ i j β v := fun b hb => hv.2 _ _ S.ne _ (S.small b hb)
theorem oth : FixedByOtherRootGroups ρ r' i j v := fun k l h e => S.same k l e ▸ hv.2 k l h

variable (hD : Digits D)
include hD

theorem sum_mem : ∑ d ∈ D, ρ (el i j (β * d)) v ∈ fix ρ ϑ r' := by
  have le d (hd : d ∈ D) : ‖β * d‖ ≤ ‖β‖ := (norm_mul_le_of_le le_rfl (hD.le d hd)).trans_eq (mul_one _)
  refine S.mem (fun t ht => ?_) (fun k l h e b hb => ?_) (fun a => (S.isSmall hv).fixed hD) fun c hc => ?_ <;> rw [map_sum]
  · rw [← (S.isSmall hv).sum_div hD (s := t j / t i) (by simp [ht]), Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [← rep_mul, diag_mul_elementary S.ne, rep_mul, hv.1 t ht, map_smul, mul_div_assoc]
  · exact Finset.sum_congr rfl fun d hd => (S.oth hv).apply S.ne S.conc (S.top ▸ le d hd) k l h e b hb
  · refine Finset.sum_congr rfl fun d hd => ?_
    have a : ‖1 + β * d * c - 1‖ ≤ ‖β‖ * r' j i := by rw [add_sub_cancel_left]; exact norm_mul_le_of_le (le d hd) hc
    have b := norm_eq_one (a.trans_lt S.lt)
    obtain ⟨s, e⟩ := (norm_ne_zero_iff.1 (b.trans_ne one_ne_zero)).isUnit
    rw [← e] at a b
    rw [low hv S.ne e b (hc.trans S.le), S.agree s a, ← map_div, div_self', map_one, one_smul]
    refine (S.isSmall hv).congr ?_
    rw [show d / s - d = -(d * (s - 1) / s) by field_simp; ring, norm_neg, norm_div, b, div_one]
    exact (norm_mul_le_of_le (hD.le d hd) a).trans_lt (by simpa using S.lt)

theorem transfer [CharZero C] : ∃ w ∈ fix ρ ϑ r', w - v ∈ co ρ (root i j ‖β‖) :=
  ⟨_, Submodule.smul_mem _ _ (S.sum_mem hv hD), mean_sub_mem ⟨0, hD.zero⟩ fun _ hd => sub_mem_co (hD.mem_root hd) v⟩

theorem ramified {s : Kˣ} (h1 : ‖(s : K)‖ = 1) (h2 : ‖(s : K) - 1‖ ≤ ‖β‖ * r j i) (h3 : ϑ i s ≠ ϑ j s) :
    ∑ d ∈ D, ρ (el i j (β * d)) v - v ∈ co ρ (root j i (r j i)) := by
  classical
  have : ∑ d ∈ D.erase 0, ((ϑ j s / ϑ i s) • ρ (el i j (β * (d / s))) v - ρ (el i j (β * d)) v) ∈ co ρ (root j i (r j i)) := by
    refine Submodule.sum_mem _ fun d hd => ?_
    obtain ⟨d0, hd⟩ := Finset.mem_erase.1 hd
    have b0 := S.ne0
    have hc : ‖(s - 1) / (β * d)‖ ≤ r j i := by rwa [norm_div, norm_mul, hD.norm hd d0, mul_one, div_le_iff₀' (norm_pos_iff.2 b0)]
    rw [← low hv S.ne (by field_simp; ring) h1 hc]
    exact sub_mem_co (S := root j i (r j i)) ⟨_, hc, rfl⟩ _
  rw [Finset.sum_erase_eq_sub hD.zero, Finset.sum_sub_distrib, ← Finset.smul_sum, (S.isSmall hv).sum_div hD h1] at this
  simp only [zero_div, mul_zero, elementary_zero₂, map_one, Module.End.one_apply] at this
  refine (Submodule.smul_mem_iff _ (sub_ne_zero.2 (div_ne_one_of_ne h3.symm))).1 ?_
  convert this using 1
  module

theorem unramified [CharZero C] (conc : ∀ k l m, r k l * r l m ≤ r k m) (h1 : r j i = ‖β⁻¹‖) (h2 : ∀ s : Kˣ, ‖(s : K)‖ = 1 → ϑ i s = ϑ j s) :
    (∑ d ∈ D, ρ (el i j (β * d)) v = 0 → v = 0) ∧ ∃ w ∈ fix ρ ϑ r', w - v ∈ co ρ (root j i (r j i)) := by
  have b0 := S.ne0
  have le {a : K} (ha : ‖a‖ ≤ 1) : ‖β⁻¹ * a‖ ≤ r j i := (norm_mul_le_of_le h1.ge ha).trans_eq (mul_one _)
  have down {a : K} (ha : ‖a‖ ≤ 1) := hv.2 _ _ S.ne.symm _ (le ha)
  have sm : Small ρ j i β⁻¹ (ρ (refl i j β) v) := fun b hb => by rw [← rep_mul, elementary_swap_mul_reflection S.ne b0, rep_mul, S.isSmall hv _ (by simpa)]
  have mem : ρ (refl i j β) v ∈ fix ρ ϑ r' := by
    refine S.mem (fun t ht => ?_) ?_ (fun a ha => ?_) fun c hc => ?_
    · rw [← rep_mul, diag_refl S.ne b0, rep_mul, hv.1 (t ∘ _) fun _ => ht _, map_smul, ← Equiv.prod_comp (Equiv.swap i j)]
      congr 2 with k
      have := h2 _ (ht k)
      rw [Function.comp, Equiv.swap_apply_self, Equiv.swap_apply_def]
      split_ifs with a a <;> first | rfl | (subst a; rw [this])
    · have e w : FixedByOtherRootGroups ρ r' i j w ↔ FixedByOtherRootGroups ρ r j i w := forall₃_congr fun k l _ => by
        rw [Sym2.eq_swap (a := j)]; exact forall_congr' fun h => by rw [S.same k l h]
      have key w (h : FixedByOtherRootGroups ρ r' i j w) := (e _).2 (((e w).1 h).apply S.ne.symm conc (b := -β⁻¹) (by simp [h1]))
      rw [refl, rep_mul, rep_mul]
      exact key _ ((key _ (S.oth hv)).apply S.ne S.conc S.top.ge)
    · rw [← rep_mul, elementary_mul_reflection S.ne b0, rep_mul, down (by simpa)]
    · simpa [b0] using sm (β * c) ((norm_mul_le_of_le le_rfl hc).trans_lt S.lt)
  have key : ∑ d ∈ D, ρ (el j i (β⁻¹ * d)) (ρ (refl i j β) v) - ∑ d ∈ D, ρ (el i j (β * d)) v = ρ (refl i j β) v - v := by
    have inv d (hd : d ∈ D) : ‖d‖⁻¹ = ‖d‖ := by by_cases h : d = 0; simp [h]; simp [hD.norm hd h]
    rw [← (S.isSmall hv).sum hD (·⁻¹), ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem 0 hD.zero]
    · simp
    · intro d hd d0
      rw [refl, rep_mul, hv.2 _ _ S.ne.symm _ (by simp [h1]), rep_mul, ← rep_mul (el j i _) (el j i _), ← elementary_add, ← mul_neg_one β⁻¹, ← mul_add]
      have := low hv S.ne (β := β) (b := 1) (c := β⁻¹ * (d + -1)) (s := .mk0 d d0) (by simp [b0]) (hD.norm hd d0)
        (le ((IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hD.le d hd])))
      rw [mul_one, h2 (.mk0 d d0) (hD.norm hd d0), ← map_div] at this
      simp [this]
    · intro d hd; rw [norm_inv, inv d hd]; exact hD.le d hd
    · intro a ha b hb
      by_cases a0 : a = 0; simp [a0, inv b hb]
      by_cases b0 : b = 0; simp [b0, inv a ha]
      simp [inv_sub_inv a0 b0, hD.norm ha a0, hD.norm hb b0, norm_sub_rev]
  refine ⟨fun z => ?_, _, add_mem (S.sum_mem hv hD) (sub_mem mem (nsmul_mem mem D.card)), ?_⟩
  · rw [z, sub_zero] at key
    rw [Finset.sum_eq_card_nsmul (b := v), ← Nat.cast_smul_eq_nsmul C] at z
    · exact (smul_eq_zero.1 z).resolve_left (by simpa using Finset.ne_empty_of_mem hD.zero)
    intro d hd
    have l : ‖-d‖ ≤ 1 := by simpa using hD.le d hd
    have := sm.fixed hD l
    rw [key, map_sub, down l, sub_left_inj, ← rep_mul, elementary_swap_mul_reflection S.ne b0, rep_mul, neg_neg] at this
    exact (ρ.apply_bijective _).1 this
  · have := Submodule.sum_mem _ fun d (hd : d ∈ D) => sub_mem_co (σ := ρ) (hD.mem_root (i := j) (j := i) (β := β⁻¹) hd) (ρ (refl i j β) v)
    rw [Finset.sum_sub_distrib, eq_add_of_sub_eq key, Finset.sum_const, ← h1] at this
    convert this using 1
    abel

end Step
end ArtinSoluble.Jacquet
