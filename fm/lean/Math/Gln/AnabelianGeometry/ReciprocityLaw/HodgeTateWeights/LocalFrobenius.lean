import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.NoNodes
open NumberField
open scoped Pointwise

theorem exists_padic_frobenius (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (Q : Ideal (integralClosure ℤ_[ℓ] (PadicAlgCl ℓ))) (φ : GaloisGroup ℚ_[ℓ]), Q.IsPrime ∧
      ↑ℓ ∈ Q ∧ (∀ x, φ • x - x ^ ℓ ∈ Q) ∧
      ∀ (n : ℕ) (ζ : PadicAlgCl ℓ), ¬ ℓ ∣ n → ζ ^ n = 1 → φ ζ = ζ ^ ℓ := by
  let B := integralClosure ℤ_[ℓ] (PadicAlgCl ℓ)
  let P := IsLocalRing.maximalIdeal ℤ_[ℓ]
  have hinj := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective
  have : FaithfulSMul ℤ_[ℓ] B := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
    Subtype.ext (hinj (congrArg Subtype.val h))
  obtain ⟨Q, _, _⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P
  have : Algebra.IsInvariant ℤ_[ℓ] B (GaloisGroup ℚ_[ℓ]) := ⟨fun x hx => by
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[ℓ]) x.1).2
      fun σ => congrArg Subtype.val (hx σ)
    have hint : IsIntegral ℤ_[ℓ] (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) a) := ha ▸ x.2
    obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hint.tower_bot hinj)
    exact ⟨b, Subtype.ext ha⟩⟩
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (GaloisGroup ℚ_[ℓ]) B := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (fun σ h => Subtype.ext h)
      (stabilizer_isOpen_of_isIntegral (K := ℚ_[ℓ]) x.1)
  have hcard : Nat.card (ℤ_[ℓ] ⧸ P) = ℓ :=
    (Nat.card_congr (PadicInt.residueField (p := ℓ)).toEquiv).trans (Nat.card_zmod ℓ)
  have : Finite (ℤ_[ℓ] ⧸ P) := Nat.finite_of_card_ne_zero (hcard.trans_ne (NeZero.ne ℓ))
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field Q
  let _ := Fintype.ofFinite (ℤ_[ℓ] ⧸ P)
  obtain ⟨φ, hφ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := GaloisGroup ℚ_[ℓ])
    P Q (FiniteField.frobeniusAlgEquivOfAlgebraic _ _)
  have hfrob : IsArithFrobAt ℤ_[ℓ] φ.1 Q := fun x => Ideal.Quotient.eq.1 <| by
    rw [map_pow, ← Q.over_def P, Nat.card_eq_fintype_card]
    exact DFunLike.congr_fun hφ (Ideal.Quotient.mk Q x)
  have hmem (n : ℕ) : (n : B) ∈ Q ↔ ℓ ∣ n := by
    rw [← map_natCast (algebraMap ℤ_[ℓ] B), ← Ideal.mem_of_liesOver Q P,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_natCast_lt_one_iff]
  refine ⟨Q, φ, inferInstance, (hmem ℓ).2 dvd_rfl, fun x => ?_, fun n ζ hn hζ => ?_⟩
  · have h := hfrob x
    rwa [← Q.over_def P, hcard] at h
  · have hint : IsIntegral ℤ_[ℓ] ζ :=
      .of_pow (n := n) (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)) (hζ ▸ isIntegral_one)
    have h := hfrob.apply_of_pow_eq_one (ζ := ⟨ζ, hint⟩) (m := n) (Subtype.ext hζ)
      (mt (hmem n).1 hn)
    rw [← Q.over_def P, hcard] at h
    exact congrArg Subtype.val h

variable {L : Type} [Field L] [NumberField L]

theorem dvd_of_natCast_mem {w : Place L} {ℓ n : ℕ} (hℓ : ℓ.Prime) (h : (ℓ : 𝓞 L) ∈ w.asIdeal)
    (hn : (n : 𝓞 L) ∈ w.asIdeal) : ℓ ∣ n := by
  by_contra hdvd
  obtain ⟨a, b, hab⟩ := (hℓ.coprime_iff_not_dvd.2 hdvd).cast (R := 𝓞 L)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (hab ▸ add_mem (Ideal.mul_mem_left _ a h) (Ideal.mul_mem_left _ b hn)))

theorem exists_local_frobenius {ℓ : ℕ} [Fact ℓ.Prime] (j : AlgebraicClosure L →+* PadicAlgCl ℓ) :
    ∃ (w : Place L) (σ : GaloisGroup L) (φ : GaloisGroup ℚ_[ℓ]), (ℓ : 𝓞 L) ∈ w.asIdeal ∧
      IsFrobenius w σ ∧
      (∀ (m n : ℕ) (ζ : PadicAlgCl ℓ), ¬ ℓ ∣ n → ζ ^ n = 1 →
        (φ ^ m) ζ = ζ ^ w.asIdeal.absNorm ^ m) ∧
      ∀ (m : ℕ) (τ : GaloisGroup L), (∀ x, j (τ x) = (φ ^ m) (j x)) →
        IsInertia w (τ * (σ ^ m)⁻¹) := by
  obtain ⟨Q, φ, _, hℓ, hφ, hroot⟩ := exists_padic_frobenius ℓ
  let i : 𝓞 (AlgebraicClosure L) →+* integralClosure ℤ_[ℓ] (PadicAlgCl ℓ) :=
    (j.comp (algebraMap _ _)).codRestrict _ fun x =>
      (map_isIntegral_int j x.isIntegral_coe).tower_top
  have hmem : (ℓ : 𝓞 L) ∈ (Q.comap i).under (𝓞 L) := by simpa using hℓ
  let w : Place L := ⟨(Q.comap i).under (𝓞 L), inferInstance, fun h => by
    simp [h, NeZero.ne ℓ] at hmem⟩
  have hover : (Q.comap i).LiesOver w.asIdeal := ⟨rfl⟩
  obtain ⟨σ, hσ⟩ := Galois.exists_frobenius_of_liesOver w (Q.comap i)
  have := w.isMaximal
  obtain ⟨r, f, -, hr, hprime, hf⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  obtain rfl : r = ℓ :=
    (Nat.prime_dvd_prime_iff_eq hprime Fact.out).1 (dvd_of_natCast_mem hprime hr hmem)
  refine ⟨w, σ, φ ^ f, hmem, ⟨_, inferInstance, hover, hσ⟩, fun m n ζ hn hζ => ?_,
    fun m τ hτ => ⟨Q.comap i, inferInstance, hover, fun x => ?_⟩⟩
  · rw [hf, ← pow_mul, ← pow_mul]
    induction f * m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hroot n ζ hn hζ, map_pow, ih, ← pow_mul, pow_succ]
  · obtain ⟨x, rfl⟩ := MulAction.surjective (σ ^ m) x
    have h : τ • x - x ^ w.asIdeal.absNorm ^ m ∈ Q.comap i := by
      rw [Ideal.mem_comap, map_sub, map_pow, hf,
        show i (τ • x) = (φ ^ f) ^ m • i x from Subtype.ext (hτ x)]
      exact Galois.InductionPlaces.pow_smul_sub_mem (Galois.InductionPlaces.pow_smul_sub_mem hφ f) m (i x)
    simpa only [mul_smul, inv_smul_smul, sub_sub_sub_cancel_right] using
      sub_mem h (Galois.InductionPlaces.pow_smul_sub_mem hσ m x)

theorem eventually_iff_exists_nat {P : Place L → Prop} : (∀ᶠ w in Filter.cofinite, P w) ↔
    ∃ N : ℕ, N ≠ 0 ∧ ∀ w : Place L, (N : 𝓞 L) ∉ w.asIdeal → P w := by
  rw [Filter.eventually_cofinite]
  refine ⟨fun h => ⟨∏ w ∈ h.toFinset, w.asIdeal.absNorm, ?_, fun w => not_imp_comm.1 fun hw => ?_⟩,
    fun ⟨N, hN, h⟩ => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun w _ => mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  · rw [Nat.cast_prod]
    exact Ideal.prod_mem _ (h.mem_toFinset.2 hw) w.asIdeal.absNorm_mem
  · exact (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 L)}) (by simpa using hN)).subset
      fun w hw => Ideal.dvd_span_singleton.2 (not_imp_comm.1 (h w) hw)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.NoNodes
