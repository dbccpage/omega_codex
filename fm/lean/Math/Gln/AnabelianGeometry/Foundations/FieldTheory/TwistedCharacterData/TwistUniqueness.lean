import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.ExceptionalConstants

namespace PadicSections.G.TwistUniqueness

open PadicSections.G PadicSections.G.TwistComposition₂ PadicSections.G.FreeP2Twist

theorem step {D : FreeP2Datum} {u1 u2 : D.Om} {g1 g2 : D.A} {s1 s2 : D.k0 →+* D.k} (H : D.Hyp) (hu1 : u1 ∉ D.k0) (hu2 : u2 ∉ D.k0)
    (h1 : RingHomTwistCondition D u1 g1 s1) (h2 : RingHomTwistCondition D u2 g2 s2) (hind : ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) (c : D.k0) :
    u1 - u2 - (c : D.Om) ≠ 0 ∧ (∀ x : D.k0, (s2 x : D.A) = s1 x) ∧
      ∀ (x : D.Omˣ) (y : D.Aˣ), (x : D.Om) = u1 - u2 - c → (y : D.A) = g1 - g2 - s1 c →
        D.ka x = D.br y := by
  classical
  have hw := w_ne hu1 h1 h2 hind c
  have := D.k0_infinite
  obtain ⟨b1, hb1⟩ := atMostOne (D := D)
    (fun e => D.ka (Units.mk0 _ hw) = D.br (Units.mk0 _ (nz D h2.1 (s2 e))))
    (exceptional_constant_unique_right (u1 := u1) (s1 := s1) h2 hind _)
  obtain ⟨b2, hb2⟩ := atMostOne (D := D)
    (fun e => D.ka (Units.mk0 _ hw) = D.br (Units.mk0 _ (nz D h1.1 (s1 (c + e)))))
    (exceptional_constant_unique_shifted_left (u2 := u2) (s2 := s2) h1 hind _ c)
  have pick : ∀ x : D.k0, ∃ e : D.k0,
      (∃ la : D.k, ∃ T : D.Aˣ, (T : D.A) = la * (g1 - s1 (c + e)) - (g2 - s2 e) ∧
        D.ka (Units.mk0 _ hw) = D.br T) ∧
      (∃ la : D.k, ∃ T : D.Aˣ, (T : D.A) = la * (g1 - s1 (c + (e + x))) - (g2 - s2 (e + x)) ∧
        D.ka (Units.mk0 _ hw) = D.br T) := by
    intro x
    obtain ⟨e, he⟩ := Infinite.exists_notMem_finset ({b1, b2, b1 - x, b2 - x} : Finset D.k0)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    obtain ⟨n1, n2, n3, n4⟩ := he
    exact ⟨e, good H hu1 hu2 h1 h2 hind c e hw (fun h => n1 (hb1 e h)) (fun h => n2 (hb2 e h)),
      good H hu1 hu2 h1 h2 hind c (e + x) hw (fun h => n3 (eq_sub_of_add_eq (hb1 _ h)))
        (fun h => n4 (eq_sub_of_add_eq (hb2 _ h)))⟩
  obtain ⟨e0, ⟨la0, T0, hT0, hW0⟩, -⟩ := pick 0
  have key : ∀ x : D.k0, (s2 x : D.A) = la0 * s1 x := by
    intro x
    obtain ⟨e, ⟨la, T, hT, hW⟩, ⟨la', T', hT', hW'⟩⟩ := pick x
    obtain ⟨hl, -⟩ := cmp (u1 := u1) (u2 := u2) hind hT0 hT (hW0.symm.trans hW)
    obtain ⟨-, hs⟩ := cmp (u1 := u1) (u2 := u2) hind hT hT' (hW.symm.trans hW')
    simp only [map_add] at hs
    push_cast at hs
    rw [← hl] at hs
    linear_combination -hs
  have hla : (la0 : D.A) = 1 := by
    have := key 1
    simp only [map_one, OneMemClass.coe_one] at this
    linear_combination -this
  refine ⟨hw, fun x => by rw [key x, hla, one_mul], fun x y hx hy => ?_⟩
  have ex : x = Units.mk0 _ hw := Units.ext hx
  have ey : y = T0 := Units.ext (by
    rw [hy, hT0, hla, key e0, hla]; simp only [map_add]; push_cast; ring)
  rw [ex, ey, hW0]

theorem twist {D : FreeP2Datum} {u1 u2 : D.Om} {g1 g2 : D.A} {s1 s2 : D.k0 →+* D.k} (H : D.Hyp) (hu1 : u1 ∉ D.k0) (hu2 : u2 ∉ D.k0)
    (h1 : RingHomTwistCondition D u1 g1 s1) (h2 : RingHomTwistCondition D u2 g2 s2) (hind : ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    s1 = s2 ∧ ∀ c : D.k0, u1 - u2 - (c : D.Om) ≠ 0 ∧
      ∀ (x : D.Omˣ) (y : D.Aˣ), (x : D.Om) = u1 - u2 - c → (y : D.A) = g1 - g2 - s1 c →
        D.ka x = D.br y :=
  ⟨RingHom.ext fun x => Subtype.ext ((step H hu1 hu2 h1 h2 hind 0).2.1 x).symm,
    fun c => ⟨(step H hu1 hu2 h1 h2 hind c).1, (step H hu1 hu2 h1 h2 hind c).2.2⟩⟩

end PadicSections.G.TwistUniqueness
