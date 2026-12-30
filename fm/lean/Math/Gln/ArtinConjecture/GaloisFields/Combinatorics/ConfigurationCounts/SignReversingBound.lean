import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Comb
open ArtinGalois.LabelledConfigurationBounds ArtinGalois.LabelledConfigurationBounds.Dg
variable {m r n : ℕ}

instance finite_diagram : Finite (Dg m r n) :=
  Finite.of_injective (fun d : Dg m r n => (d.s, d.g, d.cL, d.cM, d.Edges₂, d.MarkedVertices))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

variable {d : Dg m r n} {l l' : Fin r}

theorem comp_self (d : Dg m r n) (a : Fin m) : a ∈ d.comp a := SimpleGraph.Reachable.refl a

theorem comp_eq {a b : Fin m} (h : b ∈ d.comp a) : d.comp b = d.comp a := by
  ext c
  exact ⟨fun hc => SimpleGraph.Reachable.trans h hc,
    fun hc => (SimpleGraph.Reachable.symm h).trans hc⟩

structure IsLoneIndex (d : Dg m r n) (l : Fin r) : Prop where
  src : ∀ b ∈ d.comp (d.cL l), b ∉ d.MarkedVertices
  one : d.legs (d.cL l) ≤ 1
  grp : ∀ b ∈ d.comp (d.cL l), d.g b = if l ∈ d.s then some l else none
  whole : ∀ b, d.g b = some l → b ∈ d.comp (d.cL l)

theorem leg_unique {a : Fin m} (h : d.legs a ≤ 1) (h₁ : d.cL l ∈ d.comp a)
    (h₂ : d.cL l' ∈ d.comp a) : l = l' := by
  have h' : {x | d.cL x ∈ d.comp a}.ncard ≤ 1 := le_trans (Nat.le_add_right _ _) h
  exact (Set.ncard_le_one (Set.toFinite _)).1 h' _ h₁ _ h₂

def toggleLeg (d : Dg m r n) (l : Fin r) : Dg m r n :=
  {d with s := if l ∈ d.s then d.s.erase l else insert l d.s
          g := fun b => if b ∈ d.comp (d.cL l) then (if l ∈ d.s then none else some l) else d.g b}

theorem mem_toggle₂ : l' ∈ (toggleLeg d l).s ↔ if l' = l then l ∉ d.s else l' ∈ d.s := by
  unfold toggleLeg
  by_cases h : l ∈ d.s <;> by_cases e : l' = l <;> simp [h, e]

theorem valid_tog (hv : d.Valid) (hl : IsLoneIndex d l) : (toggleLeg d l).Valid := by
  refine ⟨fun a k hk => ?_, fun k hk => ?_, hv.2.2⟩
  · rw [mem_toggle₂]
    change (if a ∈ d.comp (d.cL l) then (if l ∈ d.s then none else some l) else d.g a) = some k at hk
    split_ifs at hk with ha hs
    · cases hk
      simp [hs]
    · have hne : k ≠ l := fun e => ha (hl.whole a (e ▸ hk))
      rw [if_neg hne]
      exact hv.1 a k hk
  · rw [mem_toggle₂] at hk
    change (if d.cL k ∈ d.comp (d.cL l) then (if l ∈ d.s then none else some l) else d.g (d.cL k)) = some k
    by_cases e : k = l
    · subst e
      rw [if_pos rfl] at hk
      simp [comp_self, hk]
    · rw [if_neg e] at hk
      rw [if_neg (fun h => e (leg_unique hl.one h (comp_self d _)))]
      exact hv.2.1 k hk

theorem toggle_toggle₃ (hl : IsLoneIndex d l) : toggleLeg (toggleLeg d l) l = d := by
  obtain ⟨s, g, cL, cM, Ed, Se⟩ := d
  have hg := hl.grp
  unfold toggleLeg
  simp only [Dg.mk.injEq, and_true]
  refine ⟨?_, funext fun b => ?_⟩
  · by_cases h : l ∈ s <;> simp [h]
  · change (if b ∈ comp ⟨s, g, cL, cM, Ed, Se⟩ (cL l) then _
      else if b ∈ comp ⟨s, g, cL, cM, Ed, Se⟩ (cL l) then _ else g b) = g b
    by_cases hb : b ∈ comp ⟨s, g, cL, cM, Ed, Se⟩ (cL l)
    · rw [if_pos hb, show g b = _ from hg b hb]
      by_cases h : l ∈ s <;> simp [h]
    · simp [hb]

theorem lone_toggle (hl : IsLoneIndex d l) (hl' : IsLoneIndex d l') : IsLoneIndex (toggleLeg d l) l' := by
  by_cases e : l' = l
  · subst e
    refine ⟨hl.src, hl.one, fun b hb => ?_, fun b hb => ?_⟩
    · change (if b ∈ d.comp (d.cL l') then (if l' ∈ d.s then none else some l') else d.g b) = _
      rw [if_pos (show b ∈ d.comp (d.cL l') from hb)]
      by_cases h : l' ∈ d.s <;> simp [mem_toggle₂, h]
    · change (if b ∈ d.comp (d.cL l') then (if l' ∈ d.s then none else some l') else d.g b) = _ at hb
      split_ifs at hb with h₁ h₂
      · exact h₁
      · exact hl.whole b hb
  · have hdis : ∀ b ∈ d.comp (d.cL l'), b ∉ d.comp (d.cL l) := fun b hb hb' => by
      have h := comp_self d (d.cL l')
      rw [← comp_eq hb, comp_eq hb'] at h
      exact e (leg_unique hl.one h (comp_self d _))
    refine ⟨hl'.src, hl'.one, fun b hb => ?_, fun b hb => ?_⟩
    · change (if b ∈ d.comp (d.cL l) then (if l ∈ d.s then none else some l) else d.g b) = _
      rw [if_neg (hdis b hb), hl'.grp b hb]
      simp [mem_toggle₂, e]
    · change (if b ∈ d.comp (d.cL l) then (if l ∈ d.s then none else some l) else d.g b) = _ at hb
      split_ifs at hb with h₁ h₂
      · exact absurd (Option.some.inj hb).symm e
      · exact hl'.whole b hb

theorem lone_toggle_iff (hl : IsLoneIndex d l) : IsLoneIndex (toggleLeg d l) l' ↔ IsLoneIndex d l' := by
  refine ⟨fun h => ?_, lone_toggle hl⟩
  simpa only [toggle_toggle₃ hl] using lone_toggle (lone_toggle hl hl) h

def loneLegs (d : Dg m r n) : Finset (Fin r) := Finset.univ.filter fun l => IsLoneIndex d l

def inv (d : Dg m r n) : Dg m r n :=
  if h : d.Valid ∧ (loneLegs d).Nonempty then toggleLeg d ((loneLegs d).min' h.2) else d

theorem inv_inv : Function.Involutive (inv (m := m) (r := r) (n := n)) := fun d => by
  by_cases h : d.Valid ∧ (loneLegs d).Nonempty
  · have hl : IsLoneIndex d ((loneLegs d).min' h.2) := (Finset.mem_filter.1 ((loneLegs d).min'_mem h.2)).2
    have he : loneLegs (toggleLeg d ((loneLegs d).min' h.2)) = loneLegs d := by
      ext k
      exact ⟨fun hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, (lone_toggle_iff hl).1 (Finset.mem_filter.1 hk).2⟩,
        fun hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, (lone_toggle_iff hl).2 (Finset.mem_filter.1 hk).2⟩⟩
    have h' : (toggleLeg d ((loneLegs d).min' h.2)).Valid ∧ (loneLegs (toggleLeg d ((loneLegs d).min' h.2))).Nonempty :=
      ⟨valid_tog h.1 hl, he.symm ▸ h.2⟩
    have hi : inv d = toggleLeg d ((loneLegs d).min' h.2) := dif_pos h
    rw [hi, inv, dif_pos h']
    simp only [he]
    exact toggle_toggle₃ hl
  · have hi : inv d = d := dif_neg h
    rw [hi, hi]

theorem flip_eq (h : l ∉ d.s) : d.flip l = toggleLeg d l := by
  unfold Dg.flip toggleLeg
  simp [h]

theorem loneTrue (hl : IsLoneIndex d l) (h : l ∉ d.s) : d.LoneTrue l :=
  ⟨h, fun b hb => ⟨by simpa [h] using hl.grp b hb, hl.src b hb⟩, hl.one⟩

theorem exists_lone_of_valid (hv : d.Valid) (hi : ¬ ∃ a, d.IsInactiveVertex a) (hr : ¬ d.Rest) :
    ∃ l, IsLoneIndex d l := by
  unfold Dg.Rest at hr
  push Not at hr
  obtain ⟨a, hse, hlegs⟩ := hr
  have hlegs : d.legs a ≤ 1 := by omega
  push Not at hi
  have key : ∀ b k, d.g b = some k → d.cL k ∈ d.comp b := fun b k hk => by
    by_contra hc
    exact hi b (Or.inl ⟨k, hk, fun hp => hc hp.1⟩)
  have hnone : ∀ b ∈ d.comp a, d.g b = none → ∃ k, k ∉ d.s ∧ d.cL k ∈ d.comp a := fun b hb hg => by
    by_contra hc
    push Not at hc
    have hp : d.piece b ⊆ d.comp a := fun x hx => comp_eq hb ▸ hx.1
    refine hi b (Or.inr ⟨hg, fun x hx => hse x (hp hx), fun k hk => ?_, ?_⟩)
    · refine hc k (fun hs => ?_) (hp hk)
      have h₂ := hk.2
      rw [hg, hv.2.1 k hs] at h₂
      exact Option.some_ne_none k h₂
    · refine le_trans ?_ hlegs
      refine le_trans (Set.ncard_le_ncard (fun x hx => hp hx) (Set.toFinite _)) ?_
      exact Nat.le_add_left _ _
  obtain ⟨l, hla⟩ : ∃ l, d.cL l ∈ d.comp a := by
    rcases hga : d.g a with _ | k
    · obtain ⟨k, -, hk⟩ := hnone a (comp_self d a) hga
      exact ⟨k, hk⟩
    · exact ⟨k, key a k hga⟩
  have hc : d.comp (d.cL l) = d.comp a := comp_eq hla
  have hlegs' : d.legs (d.cL l) ≤ 1 := by
    unfold Dg.legs
    rw [hc]
    exact hlegs
  refine ⟨l, fun b hb => hse b (hc ▸ hb), hlegs', fun b hb => ?_, fun b hb => ?_⟩
  · rw [hc] at hb
    rcases hgb : d.g b with _ | k
    · obtain ⟨k, hks, hk⟩ := hnone b hb hgb
      obtain rfl := leg_unique hlegs hla hk
      simp [hks]
    · obtain rfl := leg_unique hlegs hla (comp_eq hb ▸ key b k hgb)
      simp [hv.1 b l hgb]
  · rw [comp_eq (key b l hb)]
    exact comp_self d b

theorem card_sign : (-1 : ℂ) ^ (toggleLeg d l).s.card = -(-1) ^ d.s.card := by
  unfold toggleLeg
  by_cases h : l ∈ d.s
  · simp only [if_pos h]
    rw [← Finset.card_erase_add_one h, pow_succ]
    ring
  · simp only [if_neg h]
    rw [Finset.card_insert_of_notMem h, pow_succ]
    ring

theorem pair_bound (F : Dg m r n → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (h₁ : ∀ d, d.Valid → (∃ a, d.IsInactiveVertex a) → ‖F d‖ ≤ b)
    (h₂ : ∀ d l, d.Valid → d.LoneTrue l → ‖F d - F (d.flip l)‖ ≤ b)
    (h₃ : ∀ d, d.Valid → d.Rest → ‖F d‖ ≤ b) (d : Dg m r n) :
    ‖(if d.Valid then (-1 : ℂ) ^ d.s.card * F d else 0) +
      (if (inv d).Valid then (-1 : ℂ) ^ (inv d).s.card * F (inv d) else 0)‖ ≤ 2 * b := by
  by_cases h : d.Valid ∧ (loneLegs d).Nonempty
  · have hl : IsLoneIndex d ((loneLegs d).min' h.2) := (Finset.mem_filter.1 ((loneLegs d).min'_mem h.2)).2
    have hi : inv d = toggleLeg d ((loneLegs d).min' h.2) := dif_pos h
    rw [hi, if_pos h.1, if_pos (valid_tog h.1 hl), card_sign]
    generalize (loneLegs d).min' h.2 = l at hl ⊢
    have hd : ‖F d - F (toggleLeg d l)‖ ≤ b := by
      by_cases hs : l ∈ d.s
      · have hns : l ∉ (toggleLeg d l).s := by simp [mem_toggle₂, hs]
        have := h₂ _ l (valid_tog h.1 hl) (loneTrue (lone_toggle hl hl) hns)
        rw [flip_eq hns, toggle_toggle₃ hl, norm_sub_rev] at this
        exact this
      · simpa [flip_eq hs] using h₂ d l h.1 (loneTrue hl hs)
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    linarith
  · have hi : inv d = d := dif_neg h
    rw [hi]
    by_cases hv : d.Valid
    · have hF : ‖F d‖ ≤ b := by
        by_cases hid : ∃ a, d.IsInactiveVertex a
        · exact h₁ d hv hid
        · by_cases hr : d.Rest
          · exact h₃ d hv hr
          · obtain ⟨l, hl⟩ := exists_lone_of_valid hv hid hr
            exact absurd ⟨hv, l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩ h
      rw [if_pos hv]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      linarith
    · simp [hv, hb]

end ArtinGaloisProofs.A6Comb

namespace ArtinGalois.MeanValueTheory
open ArtinGaloisProofs.A6Comb

theorem comb_holds : ArtinGalois.MeanValueTheory.Comb := by
  intro m r n
  let := Fintype.ofFinite (ArtinGalois.LabelledConfigurationBounds.Dg m r n)
  refine ⟨Fintype.card (ArtinGalois.LabelledConfigurationBounds.Dg m r n), fun F b hb h₁ h₂ h₃ => ?_⟩
  let f : ArtinGalois.LabelledConfigurationBounds.Dg m r n → ℂ := fun d => if d.Valid then (-1 : ℂ) ^ d.s.card * F d else 0
  have hs : ∑ᶠ (d : ArtinGalois.LabelledConfigurationBounds.Dg m r n) (_ : d.Valid), (-1 : ℂ) ^ d.s.card * F d = ∑ d, f d := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun d _ => finsum_eq_if
  rw [hs]
  have hσ : ∑ d, f (inv d) = ∑ d, f d := Equiv.sum_comp inv_inv.toPerm f
  have h2 : ‖2 * ∑ d, f d‖ ≤ ∑ _d : ArtinGalois.LabelledConfigurationBounds.Dg m r n, 2 * b := by
    rw [two_mul]
    nth_rewrite 2 [← hσ]
    rw [← Finset.sum_add_distrib]
    exact norm_sum_le_of_le _ fun d _ => pair_bound F b hb h₁ h₂ h₃ d
  rw [norm_mul, Finset.sum_const, nsmul_eq_mul, Complex.norm_ofNat, Finset.card_univ] at h2
  linarith

end ArtinGalois.MeanValueTheory
