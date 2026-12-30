import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
set_option autoImplicit false
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
open NumberField IsDedekindDomain
open scoped Pointwise

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem ncard_primes_above_of_trivial_stabilizer [IsGalois F E] (R : Ideal (𝓞 F)) [R.IsMaximal] (hR0 : R ≠ ⊥)
    (Q : Ideal (𝓞 E)) [hQp : Q.IsPrime] [hQo : Q.LiesOver R]
    (hst : ∀ σ : E ≃ₐ[F] E, σ • Q = Q → σ = 1) :
    Module.finrank F E ≤ {P : HeightOneSpectrum (𝓞 E) | P.asIdeal.under (𝓞 F) = R ∧
      Ideal.absNorm P.asIdeal = Ideal.absNorm R}.ncard := by
  set G := E ≃ₐ[F] E
  have hG : Nat.card G = Module.finrank F E := IsGalois.card_aut_eq_finrank F E
  have hfi := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn R (𝓞 E) G
  let Q0 : G → R.primesOver (𝓞 E) := fun σ => ⟨σ • Q, inferInstance, inferInstance⟩
  have hinj : Function.Injective Q0 := by
    intro σ τ h
    have h' : σ • Q = τ • Q := congrArg Subtype.val h
    have : (τ⁻¹ * σ) • Q = Q := by rw [mul_smul, h', ← mul_smul, inv_mul_cancel, one_smul]
    have := hst _ this
    rw [inv_mul_eq_one] at this
    exact this.symm
  have hfin : (R.primesOver (𝓞 E)).Finite := IsDedekindDomain.primesOver_finite R (𝓞 E)
  have : Finite (R.primesOver (𝓞 E)) := hfin
  have hle : Nat.card G ≤ (R.primesOver (𝓞 E)).ncard := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective _ hinj
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hef : Ideal.ramificationIdxIn R (𝓞 E) * Ideal.inertiaDegIn R (𝓞 E) = 1 := by
    rcases Nat.lt_or_ge (Ideal.ramificationIdxIn R (𝓞 E) * Ideal.inertiaDegIn R (𝓞 E)) 1 with h | h
    · rw [Nat.lt_one_iff.mp h, mul_zero] at hfi; omega
    · by_contra hne
      have h2 : 2 ≤ Ideal.ramificationIdxIn R (𝓞 E) * Ideal.inertiaDegIn R (𝓞 E) := by omega
      have : (R.primesOver (𝓞 E)).ncard * 2 ≤ Nat.card G := by
        rw [← hfi]; exact Nat.mul_le_mul_left _ h2
      omega
  have hf : Ideal.inertiaDegIn R (𝓞 E) = 1 := Nat.eq_one_of_mul_eq_one_left hef
  have hnorm : ∀ σ : G, Ideal.absNorm (σ • Q) = Ideal.absNorm R := by
    intro σ
    have h1 := Ideal.inertiaDegIn_eq_inertiaDeg R (σ • Q) G
    rw [hf] at h1
    have h2 := Ideal.absNorm_pow_inertiaDeg R (σ • Q)
    rw [← h1, pow_one] at h2
    exact h2.symm
  set T := {P : HeightOneSpectrum (𝓞 E) | P.asIdeal.under (𝓞 F) = R ∧
      Ideal.absNorm P.asIdeal = Ideal.absNorm R}
  have hne : ∀ σ : G, σ • Q ≠ ⊥ := by
    intro σ h
    have h3 := hnorm σ
    rw [h, Ideal.absNorm_bot] at h3
    exact hR0 (Ideal.absNorm_eq_zero_iff.mp h3.symm)
  let ι : G → T := fun σ => ⟨⟨σ • Q, inferInstance, hne σ⟩,
    ((Ideal.LiesOver.smul (p := R) (P := Q) σ).over).symm, hnorm σ⟩
  have hι : Function.Injective ι := by
    intro σ τ h
    apply hinj
    apply Subtype.ext
    have := congrArg (fun P : T => P.1.asIdeal) h
    exact this
  let j : T → R.primesOver (𝓞 E) := fun P => ⟨P.1.asIdeal, P.1.isPrime,
    ⟨P.2.1.symm⟩⟩
  have hj : Function.Injective j := by
    intro P P' h
    apply Subtype.ext
    exact HeightOneSpectrum.ext (congrArg Subtype.val h)
  have : Finite T := Finite.of_injective j hj
  rw [← hG, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective ι hι

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
