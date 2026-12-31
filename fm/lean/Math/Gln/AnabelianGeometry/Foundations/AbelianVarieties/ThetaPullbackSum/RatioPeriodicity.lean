import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.RatioRationality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaCubePeriodicity

open ThetaCubeIdentity

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem nm_swap (T : ThetaVarietyData K Ω) (a b β y y' : T.M) : nm T a b β y y' = nm T a b β y' y := by
  unfold nm; rw [add_comm y y']; ring

theorem dn_comm (T : ThetaVarietyData K Ω) (a b β y y' : T.M) : dn T a b β y y' = dn T a b β y' y := by
  unfold dn; rw [add_comm y y']; ring

theorem red_to {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (s : Sp Ω)
    (hsL : s.IsSpecializationOver L) (hs0 : s.IsSpecializationOver (k0 K k Ω)) {x x' a b β : T.M} (hx : T.IsFixedOverSubfield L x) (hx' : T.IsFixedOverSubfield L x')
    (ha : T.IsFixedOverSubfield L a) (hb : T.IsFixedOverSubfield L b) (hβ : T.IsFixedOverSubfield L β) (hn : nm T a b β x x' ≠ 0)
    (hd : dn T a b β x x' ≠ 0) (y y' : T.M) (hy : dn T a b β y y' ≠ 0)
    (hry : dn T a b β (T.red s y) (T.red s y') ≠ 0) :
    s.SpecializesTo₂ (nm T a b β y y' / dn T a b β y y')
      (nm T a b β (T.red s y) (T.red s y') / dn T a b β (T.red s y) (T.red s y')) := by
  obtain ⟨Q, Q', hQ, hQ', h7⟩ := (hT.o7 7 (sevenPointVector T y y' x x' a b β)).2 s hs0
  have fr : ∀ z, T.IsFixedOverSubfield L z → T.red s z = z := fun z hz => (hT.o6a L hL z hz).2 s hsL
  have hX' : (fun j => T.red s (sevenPointVector T y y' x x' a b β j)) = sevenPointVector T (T.red s y) (T.red s y') x x' a b β := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · exact fr x hx
    · exact fr x' hx'
    · exact fr a ha
    · exact fr b hb
    · exact fr β hβ
  have tg : ∀ v, s.SpecializesTo₂ (gv T Q (sevenPointVector T y y' x x' a b β) v) (gv T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' a b β) v) := by
    intro v; have := h7 v; rw [hX'] at this; exact this
  have tGn : s.SpecializesTo₂ (ThetaCubeIdentity.ThetaRatioNumerator T Q (sevenPointVector T y y' x x' a b β)) (ThetaCubeIdentity.ThetaRatioNumerator T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' a b β)) := by
    unfold ThetaCubeIdentity.ThetaRatioNumerator
    exact ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s
      (ThetaZeroSpecialisation.to_mul s (tg _) (tg _)) (tg _)) (tg _)) (tg _)) (tg _)
  have tGd : s.SpecializesTo₂ (ThetaCubeIdentity.Gd T Q (sevenPointVector T y y' x x' a b β)) (ThetaCubeIdentity.Gd T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' a b β)) := by
    unfold ThetaCubeIdentity.Gd
    exact ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s
      (ThetaZeroSpecialisation.to_mul s (tg _) (tg _)) (tg _)) (tg _)) (tg _)) (tg _)
  have fxadd : ∀ z w, T.IsFixedOverSubfield L z → T.IsFixedOverSubfield L w → T.IsFixedOverSubfield L (z + w) := fun z w hz hw σ hσ => by
    rw [smul_add, hz σ hσ, hw σ hσ]
  have inL : ∀ z, T.IsFixedOverSubfield L z → T.ϑ z ∈ L := fun z hz => (hT.o6a L hL z hz).1
  have hnx : nm T a b β x x' ∈ L := by
    unfold nm
    exact mul_mem (mul_mem (inL _ (fxadd _ _ (fxadd _ _ (fxadd _ _ hx hx') ha) hb))
      (inL _ (fxadd _ _ hx hβ))) (inL _ (fxadd _ _ hx' hβ))
  have hdx : dn T a b β x x' ∈ L := by
    unfold dn
    exact mul_mem (mul_mem (inL _ (fxadd _ _ (fxadd _ _ hx hx') hb))
      (inL _ (fxadd _ _ (fxadd _ _ hx ha) hβ))) (inL _ (fxadd _ _ (fxadd _ _ hx' ha) hβ))
  have g0 := ThetaCubeValues.thetaCube_denominator_ne_zero T Q y y' x x' a b β hn hy
  have g1 := ThetaCubeValues.thetaCube_denominator_ne_zero T Q' (T.red s y) (T.red s y') x x' a b β hn hry
  have e0 : nm T a b β y y' / dn T a b β y y' =
      nm T a b β x x' * ThetaCubeIdentity.ThetaRatioNumerator T Q (sevenPointVector T y y' x x' a b β) /
        (dn T a b β x x' * ThetaCubeIdentity.Gd T Q (sevenPointVector T y y' x x' a b β)) := by
    have hI := ident T Q hQ y y' x x' a b β
    field_simp
    linear_combination hI
  have e1 : nm T a b β (T.red s y) (T.red s y') / dn T a b β (T.red s y) (T.red s y') =
      nm T a b β x x' * ThetaCubeIdentity.ThetaRatioNumerator T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' a b β) /
        (dn T a b β x x' * ThetaCubeIdentity.Gd T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' a b β)) := by
    have hI := ident T Q' hQ' (T.red s y) (T.red s y') x x' a b β
    field_simp
    linear_combination hI
  rw [e0, e1]
  exact ThetaZeroSpecialisation.to_div s (ThetaZeroSpecialisation.to_mul s (hsL _ hnx) tGn) (ThetaZeroSpecialisation.to_mul s (hsL _ hdx) tGd)
    (mul_ne_zero hd g1)

theorem zero {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (s : Sp Ω)
    (hsL : s.IsSpecializationOver L) (hs0 : s.IsSpecializationOver (k0 K k Ω)) {a b β : T.M} (ha : T.IsFixedOverSubfield L a) (hb : T.IsFixedOverSubfield L b)
    (hβ : T.IsFixedOverSubfield L β) (y y' : T.M) (h0 : dn T a b β y y' = 0) :
    dn T a b β (T.red s y) (T.red s y') = 0 := by
  have fr : ∀ z, T.IsFixedOverSubfield L z → T.red s z = z := fun z hz => (hT.o6a L hL z hz).2 s hsL
  have z := fun Z => ThetaZeroSpecialisation.zero_red hT s hs0 Z
  unfold dn at h0 ⊢
  rcases mul_eq_zero.1 h0 with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · have := z _ h2; rw [map_add, map_add, fr b hb] at this; rw [this]; ring
    · have := z _ h2; rw [map_add, map_add, fr a ha, fr β hβ] at this; rw [this]; ring
  · have := z _ h1; rw [map_add, map_add, fr a ha, fr β hβ] at this; rw [this]; ring

theorem per {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (a b β y y' : T.M) (l : T.Λ) :
    (dn T a b β (y + l) y' = 0 ↔ dn T a b β y y' = 0) ∧
      nm T a b β (y + l) y' / dn T a b β (y + l) y' = nm T a b β y y' / dn T a b β y y' := by
  have o := hT.o1
  have c0 : (T.c l : Ω) ≠ 0 := Units.ne_zero _
  have χ0 : ∀ X, T.χv l X ≠ 0 := fun X => by unfold ThetaVarietyData.χv; exact Units.ne_zero _
  have hA := ThetaCharacterAdditivity.automorphyCharacter_add T l
  unfold nm dn
  rw [show y + l + y' + a + b = (y + y' + a + b) + l by abel, show y + l + β = (y + β) + l by abel,
    show y + l + y' + b = (y + y' + b) + l by abel, show y + l + a + β = (y + a + β) + l by abel,
    o, o, o, o]
  refine ⟨?_, ?_⟩
  · simp only [mul_eq_zero, c0, χ0, false_or, or_false]
  · have hK : (T.c l : Ω) * (T.c l : Ω) *
        (T.χv l y * T.χv l y * T.χv l y' * T.χv l a * T.χv l b * T.χv l β) ≠ 0 := by
      have := χ0 y; have := χ0 y'; have := χ0 a; have := χ0 b; have := χ0 β
      simp only [ne_eq, mul_eq_zero, not_or]; tauto
    simp only [hA]
    calc _ = ((T.c l : Ω) * (T.c l : Ω) *
          (T.χv l y * T.χv l y * T.χv l y' * T.χv l a * T.χv l b * T.χv l β) *
          (T.ϑ (y + y' + a + b) * T.ϑ (y + β) * T.ϑ (y' + β))) /
          ((T.c l : Ω) * (T.c l : Ω) *
          (T.χv l y * T.χv l y * T.χv l y' * T.χv l a * T.χv l b * T.χv l β) *
          (T.ϑ (y + y' + b) * T.ϑ (y + a + β) * T.ϑ (y' + a + β))) := by congr 1 <;> ring
      _ = _ := mul_div_mul_left _ _ hK

end ThetaCubePeriodicity

end PadicSections.G.Mv
