import Mathlib

open NumberField IsDedekindDomain Filter

namespace UnramifiedPlaces.PotentialAutomorphy.Two

theorem deg_one (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois ℚ E]
    (u : HeightOneSpectrum (𝓞 E)) (y : HeightOneSpectrum (𝓞 K)) (h : y.under (𝓞 ℚ) = u.under (𝓞 ℚ)) (hu : u.asIdeal.inertiaDeg (𝓞 ℚ) = 1) :
    y.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  have := y.isPrime
  have := u.isPrime
  obtain ⟨⟨Q, _, _⟩⟩ := y.asIdeal.nonempty_primesOver (S := 𝓞 E)
  have : y.asIdeal.LiesOver (u.asIdeal.under (𝓞 ℚ)) := ⟨(congrArg HeightOneSpectrum.asIdeal h).symm⟩
  have : Q.LiesOver (u.asIdeal.under (𝓞 ℚ)) := Ideal.LiesOver.trans Q y.asIdeal _
  have e := Ideal.inertiaDeg_eq_of_isGaloisGroup (u.asIdeal.under (𝓞 ℚ)) Q u.asIdeal Gal(E/ℚ)
  have d : y.asIdeal.inertiaDeg (𝓞 ℚ) ∣ Q.inertiaDeg (𝓞 ℚ) := Ideal.inertiaDeg_below_dvd _ _
  rw [e, hu] at d
  exact Nat.dvd_one.1 d

theorem unram (K : Type) [Field K] [NumberField K] : ∀ᶠ y : HeightOneSpectrum (𝓞 K) in cofinite, y.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  have h : differentIdeal (𝓞 ℚ) (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  refine (Ideal.finite_factors h).subset fun y hy => ?_
  by_contra n
  have := y.isPrime
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) y.asIdeal := not_dvd_differentIdeal_iff.1 n
  exact hy (Ideal.ramificationIdx_eq_one _ _)

end UnramifiedPlaces.PotentialAutomorphy.Two
