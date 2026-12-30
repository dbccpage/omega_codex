import Mathlib

open NumberField IsDedekindDomain Ideal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.Places

theorem map_self [Algebra (𝓞 ℚ) (𝓞 ℚ)] (x : 𝓞 ℚ) : algebraMap (𝓞 ℚ) (𝓞 ℚ) x = x := by
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  rw [eq_intCast Rat.ringOfIntegersEquiv.symm n, map_intCast]

theorem self (I : Algebra (𝓞 ℚ) (𝓞 ℚ)) (P : Ideal (𝓞 ℚ)) [P.IsPrime] :
    P.under (𝓞 ℚ) = P ∧ P.ramificationIdx (𝓞 ℚ) = 1 ∧ P.inertiaDeg (𝓞 ℚ) = 1 := by
  obtain rfl : I = Algebra.id _ := Algebra.algebra_ext _ _ fun x => map_self x
  have u : P.under (𝓞 ℚ) = P := Ideal.ext fun x => Iff.rfl
  have : P.LiesOver P := ⟨u.symm⟩
  refine ⟨u, ?_, ?_⟩
  · have h := ramificationIdx_tower (R := 𝓞 ℚ) P P
    have p := ramificationIdx_pos P (𝓞 ℚ)
    exact Nat.eq_of_mul_eq_mul_left p (by rw [← h, mul_one])
  · have h := inertiaDeg_tower (R := 𝓞 ℚ) P P
    have p := inertiaDeg_pos P (𝓞 ℚ)
    exact Nat.eq_of_mul_eq_mul_left p (by rw [← h, mul_one])

theorem deg_one (P : Ideal (𝓞 ℚ)) [P.IsPrime] : P.inertiaDeg ℤ = 1 := by
  have : Fintype ((P.under ℤ).primesOver (𝓞 ℚ)) := (Algebra.QuasiFinite.finite_primesOver _).fintype
  have h := sum_ramification_inertia_eq_finrank (P.under ℤ) (𝓞 ℚ)
  rw [RingOfIntegers.rank, Module.finrank_self] at h
  have l := Finset.single_le_sum (f := fun q : (P.under ℤ).primesOver (𝓞 ℚ) => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨P, inferInstance, inferInstance⟩)
  rw [h] at l
  have p := ramificationIdx_pos P ℤ
  have p' := inertiaDeg_pos P ℤ
  simp only at l
  nlinarith

theorem inert (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] (I : Algebra (𝓞 ℚ) (𝓞 K)) [Algebra.IsIntegral (𝓞 ℚ) (𝓞 K)] :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)), (∀ x : HeightOneSpectrum (𝓞 K), x.under (𝓞 ℚ) = v ↔ x = w) ∧ w.asIdeal.inertiaDeg (𝓞 ℚ) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  have o : orderOf ((3 : ℕ) : ZMod 4) = 2 := orderOf_eq_prime (by decide) (by decide)
  have nd : ¬ 3 ∣ 4 := by norm_num
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (span {((3 : ℕ) : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd 3 K nd, IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd 3 K nd, o,
    IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank 4 K, show Nat.totient 4 = 2 by decide] at h
  obtain ⟨P, hP⟩ := Set.ncard_eq_one.1 (show (primesOver (span {((3 : ℕ) : ℤ)}) (𝓞 K)).ncard = 1 by omega)
  obtain ⟨h1, h2⟩ : P ∈ primesOver (span {((3 : ℕ) : ℤ)}) (𝓞 K) := by rw [hP]; rfl
  have nb : P ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot (p := span {((3 : ℕ) : ℤ)}) (by simp) P
  refine ⟨HeightOneSpectrum.under (𝓞 ℚ) ⟨P, h1, nb⟩, ⟨P, h1, nb⟩, fun x => ⟨fun hx => ?_, fun hx => by rw [hx]⟩, ?_⟩
  · have e : x.asIdeal.under (𝓞 ℚ) = P.under (𝓞 ℚ) := congrArg HeightOneSpectrum.asIdeal hx
    have m : x.asIdeal ∈ primesOver (span {((3 : ℕ) : ℤ)}) (𝓞 K) :=
      ⟨x.isPrime, ⟨by rw [h2.over, ← under_under (A := ℤ) (B := 𝓞 ℚ) P, ← e, under_under]⟩⟩
    rw [hP] at m
    exact HeightOneSpectrum.ext m
  · have t := inertiaDeg_tower (R := ℤ) (P.under (𝓞 ℚ)) P
    rw [deg_one, one_mul, IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 3 K P nd, o] at t
    exact t.symm

theorem two (w : HeightOneSpectrum (𝓞 ℚ)) : ∃ u₀ u₁ : HeightOneSpectrum (𝓞 ℚ), u₀ ≠ u₁ ∧ u₀ ≠ w ∧ u₁ ≠ w := by
  classical
  have : Infinite (HeightOneSpectrum (𝓞 ℚ)) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).infinite_iff.2 inferInstance
  obtain ⟨u₁, h1⟩ := exists_ne w
  obtain ⟨u₀, h0⟩ := Infinite.exists_notMem_finset {u₁, w}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0
  exact ⟨u₀, u₁, h0.1, h0.2, h1⟩

theorem places (I : Algebra (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ))) (J : Algebra.IsIntegral (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ))) :
    ∃ u₀ u₁ v : HeightOneSpectrum (𝓞 ℚ), u₀ ≠ u₁ ∧ u₀ ≠ v ∧ u₁ ≠ v ∧ ∃ w : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)),
      (∀ x : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)), x.under (𝓞 ℚ) = v ↔ x = w) ∧ w.asIdeal.inertiaDeg (𝓞 ℚ) = 2 := by
  obtain ⟨v, h⟩ := @inert (CyclotomicField 4 ℚ) _ _ (by convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim _ _) I J
  obtain ⟨u₀, u₁, a, b, c⟩ := two v
  exact ⟨u₀, u₁, v, a, b, c, h⟩

theorem pot (W : ∀ (K : Type) [Field K] [NumberField K], (HeightOneSpectrum (𝓞 K) → Multiset ℂ) → Prop) (γ : HeightOneSpectrum (𝓞 ℚ) → Multiset ℂ) (h : W ℚ γ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K ≤ 1 ∧
      (∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) ∧
      W K fun w => (γ (w.under (𝓞 ℚ))).map (· ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) := by
  refine ⟨ℚ, inferInstance, inferInstance, (Module.finrank_self ℚ).le, fun w => (self _ w.asIdeal).2, ?_⟩
  convert h using 2 with w
  rw [(self _ w.asIdeal).2.2]
  simp only [pow_one, Multiset.map_id']
  exact congrArg γ (HeightOneSpectrum.ext (self _ w.asIdeal).1)

end UnramifiedPlaces.PotentialAutomorphy.Places
