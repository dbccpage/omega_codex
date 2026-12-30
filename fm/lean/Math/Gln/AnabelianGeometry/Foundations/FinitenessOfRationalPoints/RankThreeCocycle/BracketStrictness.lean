import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeightStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace B
namespace BracketStrictness

variable {E : Type}

theorem mapDomain_cons_apply [DecidableEq E] {R : Type} [AddCommMonoid R] (e : E) (f : List E →₀ R) (l : List E) :
    (f.mapDomain (fun m => e :: m)) l = if l.head? = some e then f l.tail else 0 := by
  cases l with
  | nil =>
    rw [Finsupp.mapDomain_of_notMem_range]
    · simp
    · rintro ⟨m, hm⟩; exact List.cons_ne_nil _ _ hm
  | cons a t =>
    by_cases h : a = e
    · subst h
      rw [show (fun m : List E => a :: m) = List.cons a from rfl,
        Finsupp.mapDomain_apply_of_injective List.cons_injective]
      simp
    · rw [Finsupp.mapDomain_of_notMem_range]
      · simp; exact fun h' => absurd h' h
      · rintro ⟨m, hm⟩; exact h (List.cons.inj hm).1.symm

theorem mapDomain_append_singleton_apply [DecidableEq E] {R : Type} [AddCommMonoid R] (e : E) (f : List E →₀ R) (l : List E) :
    (f.mapDomain (fun m => m ++ [e])) l =
      if l.getLast? = some e then f l.dropLast else 0 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨t, a, rfl⟩
  · rw [Finsupp.mapDomain_of_notMem_range]
    · simp
    · rintro ⟨m, hm⟩; simp at hm
  · rw [List.concat_eq_append]
    by_cases h : a = e
    · subst h
      have hi : Function.Injective (fun m : List E => m ++ [a]) :=
        fun x y hxy => List.append_cancel_right hxy
      rw [Finsupp.mapDomain_apply_of_injective hi]
      simp
    · rw [Finsupp.mapDomain_of_notMem_range]
      · simp; exact fun h' => absurd h' h
      · rintro ⟨m, hm⟩
        have h2 := congrArg List.getLast? hm
        simp at h2
        exact h h2.symm

theorem adWord_apply [DecidableEq E] {R : Type} [Ring R] (x : Fin 3 → E) (u : Fin 3 → R) (f : List E →₀ R)
    (l : List E) :
    wordBracket₂ x u f l = ∑ k, u k * ((if l.head? = some (x k) then f l.tail else 0) -
      (if l.getLast? = some (x k) then f l.dropLast else 0)) := by
  simp only [wordBracket₂, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.sub_apply, mapDomain_cons_apply,
    mapDomain_append_singleton_apply, smul_eq_mul]

theorem wordWeight_eq_add_tail (wt : E → ℕ) {e : E} {l : List E} (h : l.head? = some e) :
    wordWeight wt l = wt e + wordWeight wt l.tail ∧ l.length = l.tail.length + 1 := by
  cases l with
  | nil => simp at h
  | cons a t => simp at h; subst h; simp [wordWeight]

theorem wordWeight_eq_dropLast_add (wt : E → ℕ) {e : E} {l : List E} (h : l.getLast? = some e) :
    wordWeight wt l = wordWeight wt l.dropLast + wt e ∧ l.length = l.dropLast.length + 1 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨t, a, rfl⟩
  · simp at h
  · simp at h; subst h; simp [wordWeight]

theorem red_apply (p : ℕ) (f : WordCombination₃ E) (l : List E) : red p f l = (f l : ZMod p) := by
  simp [red]

theorem red_adWord [DecidableEq E] (p : ℕ) (x : Fin 3 → E) (u : Fin 3 → ℤ) (f : WordCombination₃ E) :
    red p (wordBracket₂ x u f) = wordBracket₂ x (fun k => (u k : ZMod p)) (red p f) := by
  ext l
  simp only [adWord_apply, red_apply, Int.cast_sum, Int.cast_mul, Int.cast_sub]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

end BracketStrictness

open BracketStrictness in
theorem bracketStrictness_holds : BracketWeightStrict := by
  intro p _ w₁ Λ u k hk n f hfP hfk hf hadw
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hfl : ∀ l, (p : ℤ) ^ (n - wordWeight Λ.wt l) ∣ f l := hf
  have hadl : ∀ l, (p : ℤ) ^ (n + w₁ + 1 - wordWeight Λ.wt l) ∣ wordBracket₂ Λ.x u f l := hadw
  have hz : ∀ a : ℤ, (a : ZMod p) = 0 ↔ (p : ℤ) ∣ a := fun a => CharP.intCast_eq_zero_iff (ZMod p) p a
  show ∀ l, (p : ℤ) ^ (n + 1 - wordWeight Λ.wt l) ∣ f l
  intro l
  by_cases hwl : n + 1 ≤ wordWeight Λ.wt l
  · rw [Nat.sub_eq_zero_of_le hwl, pow_zero]; exact one_dvd _
  by_cases hl0 : l = []
  · subst hl0; rw [Λ.P_nil f hfP]; exact dvd_zero _
  obtain ⟨w, hw⟩ : ∃ w, wordWeight Λ.wt l = w := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, l.length = d := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (p : ℤ) ^ (n - w) := ⟨_, rfl⟩
  rw [hw] at hwl
  have hc0 : c ≠ 0 := by rw [hc]; exact pow_ne_zero _ hp0
  let q : ℤ → ℤ := fun v => if h : c ∣ v then Classical.choose h else 0
  have hq : ∀ v, c ∣ v → v = c * q v := fun v h => by
    simp only [q, dif_pos h]; exact Classical.choose_spec h
  have hq0 : q 0 = 0 := by
    have := hq 0 (dvd_zero _)
    exact (mul_eq_zero.mp this.symm).resolve_left hc0
  obtain ⟨g, hg⟩ : ∃ g : WordCombination₃ Λ.E, g = prj d (wordWeightPart₂ Λ.wt w f) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : WordCombination₃ Λ.E, G = Finsupp.mapRange q hq0 g := ⟨_, rfl⟩
  have hgapp : ∀ m, g m = if m.length = d ∧ wordWeight Λ.wt m = w then f m else 0 := by
    intro m; rw [hg]; simp only [prj, wordWeightPart₂, Finsupp.filter_apply]
    split_ifs <;> first | rfl | (exfalso; tauto)
  have hGapp : ∀ m, G m = if m.length = d ∧ wordWeight Λ.wt m = w then q (f m) else 0 := by
    intro m; rw [hG, Finsupp.mapRange_apply, hgapp]; split_ifs <;> simp [hq0]
  have hcf : ∀ m, wordWeight Λ.wt m = w → c ∣ f m := by
    intro m h; have := hfl m; rwa [h, ← hc] at this
  have hfG : ∀ m, m.length = d → wordWeight Λ.wt m = w → f m = c * G m := by
    intro m h1 h2; rw [hGapp, if_pos ⟨h1, h2⟩]; exact hq _ (hcf m h2)
  have hcG : c • G = g := by
    ext m; rw [Finsupp.smul_apply, smul_eq_mul, hgapp]
    split_ifs with h
    · exact (hfG m h.1 h.2).symm
    · rw [hGapp, if_neg h, mul_zero]
  have key : ∀ (j : ℕ) (H : WordCombination₃ Λ.E), ((p : ℤ) ^ j) • H ∈ Λ.P → H ∈ Λ.P := by
    intro j; induction j with
    | zero => intro H h; simpa using h
    | succ j ih => intro H h; apply ih; apply Λ.P_sat; rw [smul_smul, ← pow_succ']; exact h
  have hGP : G ∈ Λ.P := by
    apply key (n - w); rw [← hc, hcG, hg]; exact Λ.P_deg _ (Λ.P_wt f hfP w) d
  have hGhom : Homog d G := by
    intro m hm; rw [Finsupp.mem_support_iff, hGapp] at hm
    split_ifs at hm with h
    · exact h.1
    · exact absurd rfl hm
  have hout : ∀ m, ¬ (m.length = d + 1 ∧ wordWeight Λ.wt m = w + w₁) → wordBracket₂ Λ.x u G m = 0 := by
    intro m hm
    rw [adWord_apply]; refine Finset.sum_eq_zero fun j _ => ?_
    have e1 : (if m.head? = some (Λ.x j) then G m.tail else 0) = 0 := by
      split_ifs with h
      · rw [hGapp, if_neg]; rintro ⟨h1, h2⟩; apply hm
        obtain ⟨a1, a2⟩ := wordWeight_eq_add_tail Λ.wt h; rw [Λ.x_wt] at a1; constructor <;> omega
      · rfl
    have e2 : (if m.getLast? = some (Λ.x j) then G m.dropLast else 0) = 0 := by
      split_ifs with h
      · rw [hGapp, if_neg]; rintro ⟨h1, h2⟩; apply hm
        obtain ⟨a1, a2⟩ := wordWeight_eq_dropLast_add Λ.wt h; rw [Λ.x_wt] at a1; constructor <;> omega
      · rfl
    rw [e1, e2, sub_zero, mul_zero]
  have hin : ∀ m, m.length = d + 1 → wordWeight Λ.wt m = w + w₁ →
      wordBracket₂ Λ.x u f m = c * wordBracket₂ Λ.x u G m := by
    intro m h1 h2
    rw [adWord_apply, adWord_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : (if m.head? = some (Λ.x j) then f m.tail else 0) =
        c * (if m.head? = some (Λ.x j) then G m.tail else 0) := by
      split_ifs with h
      · obtain ⟨a1, a2⟩ := wordWeight_eq_add_tail Λ.wt h; rw [Λ.x_wt] at a1
        exact hfG _ (by omega) (by omega)
      · rw [mul_zero]
    have e2 : (if m.getLast? = some (Λ.x j) then f m.dropLast else 0) =
        c * (if m.getLast? = some (Λ.x j) then G m.dropLast else 0) := by
      split_ifs with h
      · obtain ⟨a1, a2⟩ := wordWeight_eq_dropLast_add Λ.wt h; rw [Λ.x_wt] at a1
        exact hfG _ (by omega) (by omega)
      · rw [mul_zero]
    rw [e1, e2]; ring
  have hdvd : ∀ m, (p : ℤ) ∣ wordBracket₂ Λ.x u G m := by
    intro m
    by_cases h : m.length = d + 1 ∧ wordWeight Λ.wt m = w + w₁
    · have := hadl m
      rw [h.2, hin m h.1 h.2, show n + w₁ + 1 - (w + w₁) = (n - w) + 1 by omega, pow_succ,
        ← hc] at this
      exact (mul_dvd_mul_iff_left hc0).mp this
    · rw [hout m h]; exact dvd_zero _
  have hred0 : wordBracket₂ Λ.x (fun j => (u j : ZMod p)) (red p G) = 0 := by
    rw [← red_adWord]; ext m; rw [red_apply, Finsupp.zero_apply]; exact (hz _).mpr (hdvd m)
  have huk : (u k : ZMod p) ≠ 0 := fun h => hk ((hz _).mp h)
  have hu0 : (fun j => (u j : ZMod p)) ≠ 0 := fun h => huk (congrFun h k)
  have hredG : red p G = 0 := by
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have hd1 : d = 1 := by
        have : d ≠ 0 := by rw [← hd]; exact fun h => hl0 (List.length_eq_zero_iff.mp h)
        omega
      subst hd1
      have hH : Homog 1 (red p G) := fun m hm => hGhom m (Finsupp.support_mapRange hm)
      obtain ⟨t, ht⟩ := Λ.B1a _ hu0 _ hH hred0
      have hxk : red p G [Λ.x k] = t * (u k : ZMod p) := by
        rw [ht, Finsupp.smul_apply, smul_eq_mul]; congr 1
        simp [vec, Finsupp.finsetSum_apply, Finsupp.single_apply, Λ.x_inj.eq_iff]
      have hG0 : (p : ℤ) ∣ G [Λ.x k] := by
        by_cases h : [Λ.x k].length = 1 ∧ wordWeight Λ.wt [Λ.x k] = w
        · have hww : w = w₁ := by have := h.2; simp [wordWeight, Λ.x_wt] at this; omega
          have h1 := hfk
          rw [hfG _ h.1 h.2, show n + 1 - w₁ = (n - w) + 1 by omega, pow_succ, ← hc] at h1
          exact (mul_dvd_mul_iff_left hc0).mp h1
        · rw [hGapp, if_neg h]; exact dvd_zero _
      have h3 : t * (u k : ZMod p) = 0 := by rw [← hxk, red_apply]; exact (hz _).mpr hG0
      rw [ht, (mul_eq_zero.mp h3).resolve_right huk, zero_smul]
    · exact Λ.B1 _ hu0 d hd2 G hGP hGhom hred0
  have h1 : (p : ℤ) ∣ G l := by
    rw [← hz, ← red_apply, hredG, Finsupp.zero_apply]
  rw [hw, hfG l hd hw, show n + 1 - w = (n - w) + 1 by omega, pow_succ, ← hc]
  exact mul_dvd_mul_left c h1

end B
end PadicSections
