import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.DecompositionGroup
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain
open scoped Pointwise

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  [IsGalois L L']

theorem fr_pow_eq {a f : ℕ} (ha : 2 ≤ a) : a ^ f = a ↔ f = 1 := by
  constructor
  · intro h
    exact Nat.pow_right_injective ha (by simpa using h)
  · rintro rfl
    simp

theorem fr_deg (H : Subgroup (L' ≃ₐ[L] L')) (d : ℕ) (hd : d ∣ Module.finrank L L')
    (hH : Nat.card H = Module.finrank L L' / d) :
    Module.finrank L (FixedPoints.intermediateField H : IntermediateField L L') = d := by
  have h1 := IsGaloisGroup.finrank_fixedPoints_eq_card_subgroup (L' ≃ₐ[L] L') L L' H
  have h2 := Module.finrank_mul_finrank L
    (FixedPoints.intermediateField H : IntermediateField L L') L'
  rw [h1, hH] at h2
  have hn : 0 < Module.finrank L L' := Module.finrank_pos
  obtain ⟨m, hm⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by subst h; simp at hm; omega)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; simp at hm; omega)
  rw [hm, Nat.mul_div_cancel_left m hd0] at h2
  exact Nat.eq_of_mul_eq_mul_right hm0 h2

theorem fr_fib (H : Subgroup (L' ≃ₐ[L] L')) (d : ℕ)
    (hH : ∀ D : Subgroup (L' ≃ₐ[L] L'), D ≤ H ↔ Nat.card D ∣ Module.finrank L L' / d)
    (q : Ideal (𝓞 L)) [q.IsPrime]
    (hq : ∀ Q : Ideal (𝓞 L'), Q.IsPrime → Q.LiesOver q → Q.ramificationIdx (𝓞 L) = 1)
    (w : Ideal (𝓞 (FixedPoints.intermediateField H : IntermediateField L L')))
    (hwp : w.IsPrime) (hwo : w.LiesOver q) :
    w.ramificationIdx (𝓞 L) = 1 ∧
      (w.inertiaDeg (𝓞 L) = 1 ↔ q.inertiaDegIn (𝓞 L') ∣ Module.finrank L L' / d) := by
  obtain ⟨⟨Q, hQp, hQw⟩⟩ := (inferInstance : Nonempty (w.primesOver (𝓞 L')))
  have : Q.LiesOver q := Ideal.LiesOver.trans Q w q
  have hw : Q.under (𝓞 (FixedPoints.intermediateField H : IntermediateField L L')) = w := (Ideal.over_def Q w).symm
  obtain ⟨h1, h2, h3⟩ := fr_core H q Q (hq Q hQp this)
  rw [hw] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, hH, h3, Ideal.inertiaDegIn_eq_inertiaDeg q Q (L' ≃ₐ[L] L')]

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
