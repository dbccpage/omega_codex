import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.BipartiteFlowLeaves

variable {E V V' : Type} [Fintype E] [Fintype V] [Fintype V']

def HasLeaf (a : E → V) (a' : E → V') : Prop :=
  ∀ F : Finset E, F.Nonempty → ∃ e0 ∈ F, (∀ e ∈ F, a e = a e0 → e = e0) ∨ (∀ e ∈ F, a' e = a' e0 → e = e0)

theorem cut (a : E → V) (a' : E → V') (hL : HasLeaf a a') (A : Type) [AddCommGroup A] (s : E → A) :
    ∃ (c : V → A) (c' : V' → A), ∀ e, s e = c (a e) + c' (a' e) := by
  suffices H : ∀ F : Finset E, ∃ (c : V → A) (c' : V' → A), ∀ e ∈ F, s e = c (a e) + c' (a' e) by
    obtain ⟨c, c', h⟩ := H Finset.univ
    exact ⟨c, c', fun e => h e (Finset.mem_univ e)⟩
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · exact ⟨0, 0, by simp⟩
    obtain ⟨e0, he0, hl | hl⟩ := hL F hF
    · obtain ⟨c, c', hc⟩ := ih (F.erase e0) (Finset.erase_ssubset he0)
      refine ⟨Function.update c (a e0) (s e0 - c' (a' e0)), c', fun e he => ?_⟩
      by_cases h : e = e0
      · subst h; simp
      · have hne : a e ≠ a e0 := fun h' => h (hl e he h')
        simp only [Function.update_apply, hne, if_false]
        exact hc e (Finset.mem_erase.mpr ⟨h, he⟩)
    · obtain ⟨c, c', hc⟩ := ih (F.erase e0) (Finset.erase_ssubset he0)
      refine ⟨c, Function.update c' (a' e0) (s e0 - c (a e0)), fun e he => ?_⟩
      by_cases h : e = e0
      · subst h; simp
      · have hne : a' e ≠ a' e0 := fun h' => h (hl e he h')
        simp only [Function.update_apply, hne, if_false]
        exact hc e (Finset.mem_erase.mpr ⟨h, he⟩)

theorem flow_eq_zero_of_hasLeaf (a : E → V) (a' : E → V') (hL : HasLeaf a a') (A : Type) [AddCommGroup A] (s : E → A)
    (h1 : ∀ v, ∑ e with a e = v, s e = 0) (h2 : ∀ v, ∑ e with a' e = v, s e = 0) : s = 0 := by
  suffices H : ∀ F : Finset E, (∀ e ∉ F, s e = 0) → s = 0 from H Finset.univ (by simp)
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hs
    rcases F.eq_empty_or_nonempty with rfl | hF
    · funext e; exact hs e (by simp)
    obtain ⟨e0, he0, hl | hl⟩ := hL F hF
    · have hz : s e0 = 0 := by
        rw [← h1 (a e0), Finset.sum_eq_single e0]
        · intro e he hne
          have hae : a e = a e0 := (Finset.mem_filter.mp he).2
          by_cases heF : e ∈ F
          · exact absurd (hl e heF hae) hne
          · exact hs e heF
        · intro h; simp at h
      refine ih (F.erase e0) (Finset.erase_ssubset he0) (fun e he => ?_)
      by_cases h : e = e0
      · subst h; exact hz
      · exact hs e (fun heF => he (Finset.mem_erase.mpr ⟨h, heF⟩))
    · have hz : s e0 = 0 := by
        rw [← h2 (a' e0), Finset.sum_eq_single e0]
        · intro e he hne
          have hae : a' e = a' e0 := (Finset.mem_filter.mp he).2
          by_cases heF : e ∈ F
          · exact absurd (hl e heF hae) hne
          · exact hs e heF
        · intro h; simp at h
      refine ih (F.erase e0) (Finset.erase_ssubset he0) (fun e he => ?_)
      by_cases h : e = e0
      · subst h; exact hz
      · exact hs e (fun heF => he (Finset.mem_erase.mpr ⟨h, heF⟩))


theorem extSum {K : Type} [AddCommMonoid K] (F : Finset E) (s : F → K) (P : E → Prop) :
    ∑ e with P e, (if h : e ∈ F then s ⟨e, h⟩ else 0) = ∑ e : F with P e.1, s e := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h1 : ∑ e : F, (if P e.1 then s e else 0) =
      ∑ e : F, (fun x => if P x then (if h : x ∈ F then s ⟨x, h⟩ else 0) else 0) e.1 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [e.2]
  rw [h1, Finset.sum_coe_sort F (fun x => if P x then (if h : x ∈ F then s ⟨x, h⟩ else 0) else 0)]
  exact (Finset.sum_subset (Finset.subset_univ F) (fun x _ hx => by simp [hx])).symm

theorem twoLe {X : Type} (b : E → X) (F : Finset E)
    (h : ∀ e0 ∈ F, ∃ e ∈ F, b e = b e0 ∧ e ≠ e0) : 2 * (F.image b).card ≤ F.card := by
  rw [Finset.card_eq_sum_card_image b F]
  have := Finset.card_nsmul_le_sum (F.image b) (fun x => ({e ∈ F | b e = x} : Finset E).card) 2 (by
    intro x hx
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, heF, hbe, hne⟩ := h e0 he0
    exact Finset.one_lt_card.mpr ⟨e, by simp [heF, hbe], e0, by simp [he0], hne⟩)
  simpa [smul_eq_mul, mul_comm] using this


theorem hasLeaf (p : ℕ) [Fact p.Prime] (a : E → V) (a' : E → V')
    (hfl : ∀ s : E → ZMod p, (∀ v, ∑ e with a e = v, s e = 0) → (∀ v, ∑ e with a' e = v, s e = 0) → s = 0) :
    HasLeaf a a' := by
  intro F hF
  by_contra hcon
  push_neg at hcon
  have hA : ∀ e0 ∈ F, ∃ e ∈ F, a e = a e0 ∧ e ≠ e0 := fun e0 he0 => by
    obtain ⟨⟨e, he, h1, h2⟩, -⟩ := hcon e0 he0; exact ⟨e, he, h1, h2⟩
  have hB : ∀ e0 ∈ F, ∃ e ∈ F, a' e = a' e0 ∧ e ≠ e0 := fun e0 he0 => by
    obtain ⟨-, ⟨e, he, h1, h2⟩⟩ := hcon e0 he0; exact ⟨e, he, h1, h2⟩
  have cA := twoLe a F hA
  have cB := twoLe a' F hB
  obtain ⟨e1, he1⟩ := hF
  set v1 := a' e1
  have hv1 : v1 ∈ F.image a' := Finset.mem_image_of_mem a' he1
  set T1 := F.image a
  set T2 := (F.image a').erase v1
  let ψ : (F → ZMod p) →ₗ[ZMod p] (T1 → ZMod p) × (T2 → ZMod p) :=
    { toFun := fun s => (fun v => ∑ e : F with a e.1 = v.1, s e, fun v => ∑ e : F with a' e.1 = v.1, s e)
      map_add' := fun x y => by ext <;> simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by ext <;> simp [Finset.mul_sum] }
  have hdim : Module.finrank (ZMod p) ((T1 → ZMod p) × (T2 → ZMod p)) < Module.finrank (ZMod p) (F → ZMod p) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      Finset.card_erase_of_mem hv1]
    have : 0 < (F.image a').card := Finset.card_pos.mpr ⟨v1, hv1⟩
    omega
  obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := ψ) hdim)
  have hs' := LinearMap.mem_ker.mp hs
  set t : E → ZMod p := fun e => if h : e ∈ F then s ⟨e, h⟩ else 0 with ht
  have h1 : ∀ v, ∑ e with a e = v, t e = 0 := by
    intro v
    by_cases hv : v ∈ T1
    · rw [ht, extSum F s (fun e => a e = v)]
      exact congrFun (congrArg Prod.fst hs') ⟨v, hv⟩
    · refine Finset.sum_eq_zero fun e he => ?_
      have hae : a e = v := (Finset.mem_filter.mp he).2
      have heF : e ∉ F := fun heF => hv (hae ▸ Finset.mem_image_of_mem a heF)
      simp [ht, heF]
  have h2' : ∀ v, v ≠ v1 → ∑ e with a' e = v, t e = 0 := by
    intro v hne
    by_cases hv : v ∈ F.image a'
    · rw [ht, extSum F s (fun e => a' e = v)]
      exact congrFun (congrArg Prod.snd hs') ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩⟩
    · refine Finset.sum_eq_zero fun e he => ?_
      have hae : a' e = v := (Finset.mem_filter.mp he).2
      have heF : e ∉ F := fun heF => hv (hae ▸ Finset.mem_image_of_mem a' heF)
      simp [ht, heF]
  have h2 : ∀ v, ∑ e with a' e = v, t e = 0 := by
    intro v
    by_cases hne : v = v1
    · subst hne
      have hsum1 := Finset.sum_fiberwise Finset.univ a t
      have hsum2 := Finset.sum_fiberwise Finset.univ a' t
      rw [Finset.sum_eq_zero (fun v _ => h1 v)] at hsum1
      rw [Finset.sum_eq_single v1 (fun v _ hv => h2' v hv) (fun h => absurd (Finset.mem_univ _) h)] at hsum2
      rw [hsum2, ← hsum1]
    · exact h2' v hne
  have htz := hfl t h1 h2
  apply hs0
  funext e
  have := congrFun htz e.1
  simpa [ht, e.2] using this

end PadicSections.G.BipartiteFlowLeaves
