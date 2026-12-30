import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open PowerSeries AbsoluteGrothendieck.ClassGroupPTorsion.C
section
variable {k A : Type} [Field k] [CommRing A] [IsDomain A] (e : Polynomial k →+* A) {u : A} (eu : e .X = u) (u0 : u ≠ 0) (nu : ¬ IsUnit u)
include eu u0 nu
theorem X_pow_dvd_of_parameter_pow_dvd (m : ℕ) (P : Polynomial k) (h : u ^ m ∣ e P) : .X ^ m ∣ P := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    have q := P.X_mul_divX_add
    have z : P.coeff 0 = 0 := by
      by_contra n
      rw [← q, map_add, map_mul, eu] at h
      exact nu (isUnit_of_dvd_unit ((dvd_add_right (dvd_mul_right _ _)).1 ((dvd_pow_self u m.succ_ne_zero).trans h)) ((Polynomial.isUnit_C.2 (Ne.isUnit n)).map e))
    rw [z, map_zero, add_zero] at q
    rw [← q, pow_succ'] at h ⊢
    rw [map_mul, eu, mul_dvd_mul_iff_left u0] at h
    exact mul_dvd_mul_left _ (ih _ h)
theorem exists_powerSeries_expansion_in_parameter (ev : ∀ a, ∃ c b, a = e (.C c) + u * b) : ∃ θ : A →+* k⟦X⟧, (∀ P, θ (e P) = P) ∧ ∀ a (m : ℕ), X ^ m ∣ θ a ↔ u ^ m ∣ a := by
  choose c s hs using ev
  let R : A → k⟦X⟧ → Prop := fun a φ => ∀ m : ℕ, ∃ P : Polynomial k, u ^ m ∣ a - e P ∧ X ^ m ∣ φ - (P : k⟦X⟧)
  have r1 : ∀ a φ, R a φ → ∀ m : ℕ, X ^ m ∣ φ ↔ u ^ m ∣ a := fun a φ r m => by
    obtain ⟨P, p1, p2⟩ := r m
    rw [dvd_iff_dvd_of_dvd_sub p1, dvd_iff_dvd_of_dvd_sub p2]
    have : X ^ m ∣ (P : k⟦X⟧) ↔ .X ^ m ∣ P := by simp only [X_pow_dvd_iff, Polynomial.X_pow_dvd_iff, Polynomial.coeff_coe]
    exact this.trans ⟨fun h => by simpa [eu] using map_dvd e h, X_pow_dvd_of_parameter_pow_dvd e eu u0 nu m P⟩
  have ex : ∀ a, ∃ φ, R a φ := fun a => ⟨mk fun n => c (s^[n] a), fun m => by
    induction m generalizing a with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨P, p1, p2⟩ := ih (s a)
      refine ⟨.C (c a) + .X * P, ?_, ?_⟩ <;> rw [pow_succ']
      · convert mul_dvd_mul_left u p1 using 1
        rw [map_add, map_mul, eu]
        linear_combination hs a
      · convert mul_dvd_mul_left X p2 using 1
        ext (_ | n) <;> simp [coeff_succ_X_mul]⟩
  choose θ hθ using ex
  have uq : ∀ a φ, R a φ → θ a = φ := fun a φ r => by
    have : R 0 (θ a - φ) := fun m => by
      obtain ⟨P, p1, p2⟩ := hθ a m
      obtain ⟨Q, q1, q2⟩ := r m
      exact ⟨P - Q, by convert p1.sub q1 using 1; rw [map_sub]; ring, by convert p2.sub q2 using 1; rw [Polynomial.coe_sub]; ring⟩
    exact sub_eq_zero.1 (PowerSeries.ext fun n => X_pow_dvd_iff.1 ((r1 _ _ this (n + 1)).2 (dvd_zero _)) n n.lt_succ_self)
  have po : ∀ P, θ (e P) = P := fun P => uq _ _ fun _ => ⟨P, by simp⟩
  refine ⟨⟨⟨⟨θ, by simpa using po 1⟩, fun a b => uq _ _ fun m => ?_⟩, by simpa using po 0, fun a b => uq _ _ fun m => ?_⟩, po, fun a => r1 a _ (hθ a)⟩
  all_goals
    obtain ⟨P, p1, p2⟩ := hθ a m
    obtain ⟨Q, q1, q2⟩ := hθ b m
  · exact ⟨P * Q, by convert (p1.mul_right b).add (q1.mul_left (e P)) using 1; rw [map_mul]; ring,
      by convert (p2.mul_right (θ b)).add (q2.mul_left (P : k⟦X⟧)) using 1; rw [Polynomial.coe_mul]; ring⟩
  · exact ⟨P + Q, by convert p1.add q1 using 1; rw [map_add]; ring, by convert p2.add q2 using 1; rw [Polynomial.coe_add]; ring⟩
end
theorem localExpansion_holds : ExpansionAtPlace := by
  intro k _ _ Y V u hu
  have dv : ∀ (a : V.1) (m : ℕ), u ^ m ∣ a ↔ OrderAtPlaceBound V m a.1 := fun a m => by
    rw [OrderAtPlaceBound, ← val_le_zpow_iff V hu, zpow_natCast, ← map_pow, ValuationSubring.valuation_le_iff]
    exact ⟨fun ⟨b, q⟩ => ⟨b, by simp [q, mul_comm]⟩, fun ⟨b, q⟩ => ⟨b, Subtype.ext (by simp [← q, mul_comm])⟩⟩
  let c : k →+* V.1 := (algebraMap k Y.F).codRestrict V.1 V.2.1
  obtain ⟨θ, h1, h2⟩ := exists_powerSeries_expansion_in_parameter (Polynomial.eval₂RingHom c u) (u := u) (by simp) (fun z => hu.1 (congrArg Subtype.val z)) (fun z => hu.2.1.ne ((V.1.valuation_eq_one_iff u).1 z)) fun a => by
    obtain ⟨t, ht⟩ := exists_value_thm V a.2
    obtain ⟨b, q⟩ := (dv (a - c t) 1).2 ((val_lt_one_iff V _).1 ht)
    exact ⟨t, b, by simpa [sub_eq_iff_eq_add'] using q⟩
  exact ⟨θ, by simpa using h1 .X, fun t => show θ (c t) = _ by simpa using h1 (.C t), fun a m => (h2 a m).trans (dv a m)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
