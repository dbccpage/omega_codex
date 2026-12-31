import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.TrivialFrobeniusDegree

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.DecompositionDegree
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.NumberFieldPlaces

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [IsGalois k k']

theorem fund (hd : Module.finrank k k' = 2) (W : Pl k') (hI : W.asIdeal.inertia Gal(k'/k) = ⊥) :
    {x : Pl k' | x.under (𝓞 k) = W.under (𝓞 k)}.ncard * W.asIdeal.inertiaDeg (𝓞 k) = 2 := by
  have : W.asIdeal.LiesOver (W.under (𝓞 k)).asIdeal := ⟨rfl⟩
  have : W.asIdeal.IsPrime := W.isPrime
  have : (W.under (𝓞 k)).asIdeal.IsPrime := (W.under (𝓞 k)).isPrime
  have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(k'/k))
    (W.under (𝓞 k)).asIdeal W.asIdeal
  rw [hI, Subgroup.card_bot, mul_one, IsGalois.card_aut_eq_finrank, hd] at h
  rw [ncard_fiber]
  exact h

theorem frob_one_of_deg_one (W : Pl k') (σ : Gal(k'/k)) (hI : W.asIdeal.inertia Gal(k'/k) = ⊥)
    (hF : IsArithFrobAt (𝓞 k) σ W.asIdeal) (hf : W.asIdeal.inertiaDeg (𝓞 k) = 1) : σ = 1 := by
  have : W.asIdeal.LiesOver (W.under (𝓞 k)).asIdeal := ⟨rfl⟩
  have : W.asIdeal.IsPrime := W.isPrime
  have : (W.under (𝓞 k)).asIdeal.IsPrime := (W.under (𝓞 k)).isPrime
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(k'/k))
    (W.under (𝓞 k)).asIdeal W.asIdeal
  rw [hI, Subgroup.card_bot, hf, mul_one] at h
  have hs := hF.mem_stabilizer
  rw [Subgroup.eq_bot_of_card_eq _ h] at hs
  exact hs

theorem deg_eq (W x : Pl k') (hx : x.under (𝓞 k) = W.under (𝓞 k)) :
    x.asIdeal.inertiaDeg (𝓞 k) = W.asIdeal.inertiaDeg (𝓞 k) := by
  have : W.asIdeal.LiesOver (W.under (𝓞 k)).asIdeal := ⟨rfl⟩
  have : x.asIdeal.LiesOver (W.under (𝓞 k)).asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hx.symm⟩
  have : W.asIdeal.IsPrime := W.isPrime
  have : x.asIdeal.IsPrime := x.isPrime
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup (W.under (𝓞 k)).asIdeal x.asIdeal W.asIdeal Gal(k'/k)

end

theorem main : QuadraticSplittingByFrobenius := by
  intro k k' _ _ _ _ _ _ hd W σ hI hF
  have hfund := fund hd W hI
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · subst h1
    have hf := deg_one_of_frob_one W hF
    rw [hf, mul_one] at hfund
    obtain ⟨a, b, hab, hT⟩ := Set.ncard_eq_two.mp hfund
    have ha : a.under (𝓞 k) = W.under (𝓞 k) := by
      have : a ∈ ({a, b} : Set (Pl k')) := by simp
      rw [← hT] at this; exact this
    have hb : b.under (𝓞 k) = W.under (𝓞 k) := by
      have : b ∈ ({a, b} : Set (Pl k')) := by simp
      rw [← hT] at this; exact this
    refine ⟨a, b, hab, fun x => ?_, (deg_eq W a ha).trans hf, (deg_eq W b hb).trans hf⟩
    have := Set.ext_iff.mp hT x
    simpa using this
  · have hf1 : W.asIdeal.inertiaDeg (𝓞 k) ≠ 1 := fun hf => h1 (frob_one_of_deg_one W σ hI hF hf)
    have hdvd : W.asIdeal.inertiaDeg (𝓞 k) ∣ 2 := Dvd.intro_left _ hfund
    have hf2 : W.asIdeal.inertiaDeg (𝓞 k) = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hf1
    rw [hf2] at hfund
    have hn : {x : Pl k' | x.under (𝓞 k) = W.under (𝓞 k)}.ncard = 1 := by omega
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hn
    have hW : W = a := by
      have : W ∈ ({a} : Set (Pl k')) := by rw [← ha]; rfl
      simpa using this
    subst hW
    refine ⟨W, fun x => ?_, hf2⟩
    have := Set.ext_iff.mp ha x
    simpa using this

end GeneralLinearForms.Proofs₂.DecompositionDegree
