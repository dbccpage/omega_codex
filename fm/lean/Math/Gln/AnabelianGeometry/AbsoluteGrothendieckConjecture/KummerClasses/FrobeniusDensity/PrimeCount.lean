import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.RamificationStatements
set_option autoImplicit false
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain

noncomputable def fr_count_equiv {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] (q : HeightOneSpectrum (𝓞 k)) :
    {w : HeightOneSpectrum (𝓞 K) | w.asIdeal.under (𝓞 k) = q.asIdeal} ≃
      q.asIdeal.primesOver (𝓞 K) where
  toFun w := ⟨w.1.asIdeal, w.1.isPrime, ⟨w.2.symm⟩⟩
  invFun P := by
    have : P.1.LiesOver q.asIdeal := P.2.2
    exact ⟨⟨P.1, P.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot P.1⟩, P.2.2.over.symm⟩
  left_inv w := rfl
  right_inv P := rfl

theorem fr_count : SplitPrimeCount := by
  intro k K _ _ _ _ _ q hq
  have hfin : (q.asIdeal.primesOver (𝓞 K)).Finite := IsDedekindDomain.primesOver_finite q.asIdeal (𝓞 K)
  have : Finite (q.asIdeal.primesOver (𝓞 K)) := hfin
  let _ : Fintype (q.asIdeal.primesOver (𝓞 K)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank q.asIdeal (𝓞 K)
  have h1 : ∀ P : q.asIdeal.primesOver (𝓞 K),
      P.1.ramificationIdx (𝓞 k) * P.1.inertiaDeg (𝓞 k) = 1 := by
    intro P
    obtain ⟨he, hf⟩ := hq P.1 P.2.1 P.2.2
    rw [he, hf]
  simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  rw [IsFractionRing.finrank_eq (𝓞 k) k (𝓞 K) K, ← hsum, ← Nat.card_coe_set_eq,
    Nat.card_congr (fr_count_equiv q), Nat.card_eq_fintype_card]

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
