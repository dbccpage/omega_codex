import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.LeadingClassDigitStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketStrictness

namespace PadicSections
namespace B
namespace PDigit

open BracketStrictness

variable {E : Type} [DecidableEq E]

theorem adWord_add_right {R : Type} [Ring R] (x : Fin 3 → E) (u : Fin 3 → R) (a b : List E →₀ R) :
    wordBracket₂ x u (a + b) = wordBracket₂ x u a + wordBracket₂ x u b := by
  ext l; simp only [adWord_apply, Finsupp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> noncomm_ring

theorem adWord_sub_right {R : Type} [Ring R] (x : Fin 3 → E) (u : Fin 3 → R) (a b : List E →₀ R) :
    wordBracket₂ x u (a - b) = wordBracket₂ x u a - wordBracket₂ x u b := by
  ext l; simp only [adWord_apply, Finsupp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> noncomm_ring

theorem adWord_smul_right {R : Type} [CommRing R] (x : Fin 3 → E) (u : Fin 3 → R) (c : R)
    (a : List E →₀ R) : wordBracket₂ x u (c • a) = c • wordBracket₂ x u a := by
  ext l; simp only [adWord_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem adWord_add_left {R : Type} [Ring R] (x : Fin 3 → E) (u u' : Fin 3 → R) (a : List E →₀ R) :
    wordBracket₂ x (u + u') a = wordBracket₂ x u a + wordBracket₂ x u' a := by
  ext l; simp only [adWord_apply, Finsupp.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem adWord_zero_left {R : Type} [Ring R] (x : Fin 3 → E) (a : List E →₀ R) :
    wordBracket₂ x 0 a = 0 := by
  ext l; simp [adWord_apply]

theorem adWord_zero_right {R : Type} [Ring R] (x : Fin 3 → E) (u : Fin 3 → R) :
    wordBracket₂ x u (0 : List E →₀ R) = 0 := by
  ext l; simp [adWord_apply]

theorem homog_adWord {R : Type} [Ring R] (x : Fin 3 → E) (u : Fin 3 → R) (m : ℕ)
    (a : List E →₀ R) (ha : Homog m a) : Homog (m + 1) (wordBracket₂ x u a) := by
  intro l hl
  rw [Finsupp.mem_support_iff] at hl
  by_contra hne
  apply hl
  rw [adWord_apply]; refine Finset.sum_eq_zero fun k _ => ?_
  have e1 : (if l.head? = some (x k) then a l.tail else 0) = 0 := by
    split_ifs with h
    · have h2 := (wordWeight_eq_add_tail (fun _ => 0) h).2
      by_contra h3
      exact hne (by rw [h2, ha _ (Finsupp.mem_support_iff.mpr h3)])
    · rfl
  have e2 : (if l.getLast? = some (x k) then a l.dropLast else 0) = 0 := by
    split_ifs with h
    · have h2 := (wordWeight_eq_dropLast_add (fun _ => 0) h).2
      by_contra h3
      exact hne (by rw [h2, ha _ (Finsupp.mem_support_iff.mpr h3)])
    · rfl
  rw [e1, e2, sub_zero, mul_zero]

omit [DecidableEq E] in
theorem homog_sub {R : Type} [AddGroup R] (m : ℕ) (a b : List E →₀ R) (ha : Homog m a)
    (hb : Homog m b) : Homog m (a - b) := by
  intro l hl
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hl
  by_cases h : a l = 0
  · have : b l ≠ 0 := by intro h'; apply hl; rw [h, h', sub_zero]
    exact hb _ (Finsupp.mem_support_iff.mpr this)
  · exact ha _ (Finsupp.mem_support_iff.mpr h)

omit [DecidableEq E] in
theorem homog_red (p : ℕ) (m : ℕ) (a : WordCombination₃ E) (ha : Homog m a) : Homog m (red p a) :=
  fun l hl => ha l (Finsupp.support_mapRange hl)

omit [DecidableEq E] in
theorem red_sub (p : ℕ) (a b : WordCombination₃ E) : red p (a - b) = red p a - red p b := by
  ext l; simp [red_apply]

end PDigit

open BracketStrictness PDigit in
theorem oneDigitBracket_holds : OneDigitBracketLinear := by
  intro p _ w₁ Λ G _ ub Tst θ fw d hd ubm θm hTne hT hTst
  have ub1 : ub 1 = 0 := by
    have h := ubm 1 1; rw [one_mul] at h
    exact left_eq_add.mp h
  have θ1 : θ 1 = 0 := by
    have h := θm 1 1; rw [one_mul] at h
    exact left_eq_add.mp h
  have ubinv : ∀ g, ub g⁻¹ = - ub g := by
    intro g; have h := ubm g⁻¹ g; rw [inv_mul_cancel, ub1] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hsk : ∀ k : Fin 3, (Pi.single k (1 : ZMod p) : Fin 3 → ZMod p) ≠ 0 := by
    intro k h; have := congrFun h k; simp at this
  have hvan : ∀ g₀, ub g₀ = 0 → θ g₀ = 0 := by
    intro g₀ hg₀
    have hrep : ∀ k : Fin 3, θ g₀ = wordBracket₂ Λ.x (Pi.single k 1)
        (red p (fw (Classical.choose (hT _ (hsk k) g₀ hg₀) * g₀)) -
          red p (fw (Classical.choose (hT _ (hsk k) g₀ hg₀)))) := by
      intro k
      obtain ⟨hu, ht1, ht2⟩ := Classical.choose_spec (hT _ (hsk k) g₀ hg₀)
      set g := Classical.choose (hT _ (hsk k) g₀ hg₀)
      have h1 := θm g g₀
      have h2 : ub (g * g₀) = Pi.single k 1 := by rw [ubm, hg₀, add_zero, hu]
      rw [adWord_sub_right, ← h2, ← (hTst _ ht2).2.2, h2, ← hu, ← (hTst _ ht1).2.2, h1]
      abel
    apply Λ.B3i d hd
    · rw [hrep 0]
      have hh := homog_adWord Λ.x (Pi.single (0 : Fin 3) (1 : ZMod p)) (d - 1) _
        (homog_sub _ _ _ (homog_red p _ _ (hTst _ (Classical.choose_spec (hT _ (hsk 0) g₀ hg₀)).2.2).2.1)
          (homog_red p _ _ (hTst _ (Classical.choose_spec (hT _ (hsk 0) g₀ hg₀)).2.1).2.1))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hh
    · exact fun k => ⟨_, hrep k⟩
  have hfac : ∀ g g', ub g = ub g' → θ g = θ g' := by
    intro g g' h
    have h1 : ub (g⁻¹ * g') = 0 := by rw [ubm, ubinv, h, neg_add_cancel]
    have h2 := θm g (g⁻¹ * g')
    rw [mul_inv_cancel_left, hvan _ h1, add_zero] at h2
    exact h2.symm
  let gsel : (Fin 3 → ZMod p) → G := fun u =>
    if h : u = 0 then 1 else Classical.choose (hT u h 1 ub1)
  have hgsel : ∀ u, ub (gsel u) = u := by
    intro u; by_cases h : u = 0
    · rw [show gsel u = 1 from dif_pos h, ub1, h]
    · simp only [gsel, dif_neg h]; exact (Classical.choose_spec (hT u h 1 ub1)).1
  have hgselT : ∀ u, u ≠ 0 → Tst (gsel u) := by
    intro u h; simp only [gsel, dif_neg h]; exact (Classical.choose_spec (hT u h 1 ub1)).2.1
  set e₀ : Fin 3 → ZMod p := Pi.single 0 1 with he₀
  set g₁ := gsel e₀ with hg₁
  have hg₁T : Tst g₁ := hgselT _ (hsk 0)
  have hg₁u : ub g₁ = e₀ := hgsel _
  set F₁ : WdP p Λ.E := red p (fw g₁) with hF₁
  let Θf : (Fin 3 → ZMod p) → WdP p Λ.E := fun u => θ (gsel u) - wordBracket₂ Λ.x u F₁
  have hΘadd : ∀ u u', Θf (u + u') = Θf u + Θf u' := by
    intro u u'
    have h1 : θ (gsel (u + u')) = θ (gsel u * gsel u') := by
      apply hfac; rw [ubm, hgsel, hgsel, hgsel]
    simp only [Θf]; rw [h1, θm, adWord_add_left]; abel
  let Θ : (Fin 3 → ZMod p) →ₗ[ZMod p] WdP p Λ.E :=
    (AddMonoidHom.mk' Θf hΘadd).toZModLinearMap p
  have hΘ : ∀ u, Θ u = Θf u := fun u => rfl
  have hA : ∀ u, ∃ f ∈ Λ.P, Homog (d - 1) f ∧ Θ u = wordBracket₂ Λ.x u (red p f) := by
    intro u
    by_cases hu : u = 0
    · refine ⟨0, Λ.P.zero_mem, fun l hl => by simp at hl, ?_⟩
      rw [hu, map_zero]; exact (adWord_zero_left _ _).symm
    · have ht := hgselT u hu
      obtain ⟨hP, hH, hθ⟩ := hTst _ ht
      obtain ⟨hP1, hH1, _⟩ := hTst _ hg₁T
      refine ⟨fw (gsel u) - fw g₁, Λ.P.sub_mem hP hP1, homog_sub _ _ _ hH hH1, ?_⟩
      rw [hΘ]; show θ (gsel u) - wordBracket₂ Λ.x u F₁ = _
      rw [red_sub, adWord_sub_right, hθ, hgsel]
  have hB : Θ e₀ = 0 := by
    rw [hΘ]; show θ g₁ - wordBracket₂ Λ.x e₀ F₁ = 0
    rw [(hTst _ hg₁T).2.2, hg₁u, sub_self]
  obtain ⟨h2, h3⟩ := Λ.LinearMapCondition d hd Θ hA hB
  have hθg : ∀ g, θ g = Θ (ub g) + wordBracket₂ Λ.x (ub g) F₁ := by
    intro g; rw [hΘ]; simp only [Θf]; rw [hfac g (gsel (ub g)) (hgsel _).symm]; abel
  refine ⟨g₁, hg₁T, hg₁u, ?_⟩
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · obtain ⟨c, hc⟩ := h2 (by omega)
    refine ⟨c, fun h => absurd h (by omega), fun g => ?_⟩
    rw [hθg, hc, adWord_add_right, adWord_smul_right, add_comm]
  · refine ⟨0, fun _ => rfl, fun g => ?_⟩
    rw [hθg, h3 hd3, zero_smul, add_zero, LinearMap.zero_apply, zero_add]

end B
end PadicSections
