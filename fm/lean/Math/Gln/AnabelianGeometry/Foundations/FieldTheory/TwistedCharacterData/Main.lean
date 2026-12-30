import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.Operations

namespace PadicSections.G

open PadicSections.G.TwistComposition₂ PadicSections.G.FreeP2Twist PadicSections.G.FreeP2Ops

theorem TwistedCharacterIndependence.common {D : FreeP2Datum} (H : D.Hyp) {u u0 : D.Om} {y y0 : D.A}
    {s s0 : D.k0 →+* D.k} (hu : u ∉ D.k0) (hu0 : u0 ∉ D.k0) (h : RingHomTwistCondition D u y s)
    (h0 : RingHomTwistCondition D u0 y0 s0) : s = s0 := by
  by_cases hi : ∀ a b c : D.k, (a : D.A) + b * y + c * y0 = 0 → a = 0 ∧ b = 0 ∧ c = 0
  · exact (TwistUniqueness.twist H hu hu0 h h0 hi).1
  · push Not at hi
    obtain ⟨a, b, c, hrel, hnz⟩ := hi
    have hb : b ≠ 0 := by
      intro hb0
      subst hb0
      obtain ⟨hc, ha⟩ := eq_zero_and_eq_zero_of_mul_add_eq_zero_of_notMem D h0.1 c.2 a.2 (by push_cast at hrel; linear_combination hrel)
      exact hnz (Subtype.ext ha) rfl (Subtype.ext hc)
    have hc : c ≠ 0 := by
      intro hc0
      subst hc0
      obtain ⟨hb', -⟩ := eq_zero_and_eq_zero_of_mul_add_eq_zero_of_notMem D h.1 b.2 a.2 (by push_cast at hrel; linear_combination hrel)
      exact hb (Subtype.ext hb')
    obtain ⟨hv, hsq⟩ := sq hu0 h0
    have hi' : ∀ a' b' c' : D.k, (a' : D.A) + b' * y + c' * y0 ^ 2 = 0 →
        a' = 0 ∧ b' = 0 ∧ c' = 0 := by
      intro a' b' c' h'
      obtain ⟨q2, q1, q0⟩ := quad h0.1 (c' * b) (-(b' * c)) (a' * b - b' * a)
        (by push_cast; linear_combination (b : D.A) * h' - (b' : D.A) * hrel)
      have hc' : c' = 0 := (mul_eq_zero.mp q2).resolve_right hb
      have hb' : b' = 0 := (mul_eq_zero.mp (neg_eq_zero.mp q1)).resolve_right hc
      rw [hb', zero_mul, sub_zero] at q0
      exact ⟨(mul_eq_zero.mp q0).resolve_right hb, hb', hc'⟩
    exact (TwistUniqueness.twist H hu hv h hsq hi').1

theorem TwistedCharacterIndependence.coeff_eq_zero_of_linearIndependent_one {D : FreeP2Datum} {g1 g2 : D.A}
    (hl : LinearIndependent D.k ![(1 : D.A), g1, g2]) :
    ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c h
  have e : ∀ x : D.k, algebraMap D.k D.A x = x := fun _ => rfl
  have := Fintype.linearIndependent_iff.mp hl ![a, b, c] (by
    simp [Fin.sum_univ_three, Algebra.smul_def, e]
    linear_combination h)
  exact ⟨this 0, this 1, this 2⟩

theorem freeP2_holds : FreeP2 := by
  intro D H
  classical
  obtain ⟨u0, hu0k, y0, si0, hG0⟩ := H.nonempty
  set s0 := (si0 : D.k →+* D.k).comp D.io with hs0
  let g : D.Om → D.A := fun u => if hu : u ∈ D.GG then Classical.choose hu.2 else 0
  have gspec : ∀ u (hu : u ∈ D.GG), ∃ si : D.k ≃+* D.k, D.HasTwistedCharacterValue u (g u) si := by
    intro u hu
    simp only [g, dif_pos hu]
    exact Classical.choose_spec hu.2
  have hG : ∀ u ∈ D.GG, RingHomTwistCondition D u (g u) s0 := by
    intro u hu
    obtain ⟨si, h⟩ := gspec u hu
    have h' := (hasTwistedCharacterValue_iff D _ _ _).mp h
    have e := TwistedCharacterIndependence.common H hu.1 hu0k h' ((hasTwistedCharacterValue_iff D _ _ _).mp hG0)
    rw [e] at h'
    exact h'
  have huniq : ∀ u ∈ D.GG, ∀ (y : D.A) (s : D.k0 →+* D.k), RingHomTwistCondition D u y s → y = g u ∧ s = s0 :=
    fun u hu y s h => uniq h (hG u hu) hu.1
  refine ⟨si0, g, fun u hu => (hasTwistedCharacterValue_iff D _ _ _).mpr (hG u hu), fun u hu y si h => ?_,
    H.nonempty, fun u hu => hu.1, fun u hu => (hG u hu).1, ?_⟩
  · obtain ⟨e1, e2⟩ := huniq u hu y _ ((hasTwistedCharacterValue_iff D _ _ _).mp h)
    exact ⟨e1, fun c => congrArg (fun f => f c) e2⟩
  · intro P
    exact {
      ratFunc_apply_mem_and_compatible := fun u hu h hh => by
        obtain ⟨hk, hv⟩ := comp D hu.1 (hG u hu) h hh
        have hvGG : RatFunc.eval D.k0.subtype u h ∈ D.GG :=
          ⟨hk, _, si0, (hasTwistedCharacterValue_iff D _ _ _).mpr hv⟩
        exact ⟨hvGG, ((huniq _ hvGG _ _ hv).1).symm⟩
      class_ratFunc_apply_eq := fun u hu h x y hx hy => (hG u hu).2 h x y hx hy
      p0 := H.p0
      indep := fun u1 hu1 u2 hu2 hl => by
        have hind := TwistedCharacterIndependence.coeff_eq_zero_of_linearIndependent_one hl
        obtain ⟨-, hd, hdG⟩ := diff H hu1.1 hu2.1 (hG u1 hu1) (hG u2 hu2) hind
        obtain ⟨-, hq, hqG⟩ := quot H hu1.1 hu2.1 (hG u1 hu1) (hG u2 hu2) hind
        exact ⟨hd, ((huniq _ hd _ _ hdG).1).symm, hq, ((huniq _ hq _ _ hqG).1).symm⟩ }

end PadicSections.G
