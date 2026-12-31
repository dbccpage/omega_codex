import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Frobenius
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter Matrix Polynomial

theorem IsWeilPolynomial.isCoprime_X_pow_sub_one {q m : ℕ} {P : ℤ[X]} (h : IsWeilPolynomial q P)
    (hq : q ≠ 1) (hm : m ≠ 0) (k : Type) [Field k] [CharZero k] :
    IsCoprime (P.map (Int.castRingHom k)) (X ^ m - 1) := by
  have : IsCoprime (P.map (algebraMap ℤ ℚ)) (X ^ m - 1) := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).2 fun z => ?_
    by_contra! hz
    rw [aeval_map_algebraMap] at hz
    have h1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by simpa [sub_eq_zero] using hz.2) hm
    simp [h.2 z (mem_aroots.2 ⟨h.1.ne_zero, hz.1⟩), hq] at h1
  have := (isCoprime_map (algebraMap ℚ k)).2 this
  rw [Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)] at this
  simpa using this

variable {K : Type} [Field K]

theorem Galois.not_hasFiniteConstituent_of_charpoly {ℓ N q : ℕ} [Fact ℓ.Prime]
    {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]} {σ : GaloisGroup K} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hq : q ≠ 1) (hσ : (ρ σ).val.charpoly = P.map (Int.castRingHom _)) :
    ¬ HasFiniteConstituent ρ := by
  rintro ⟨W, W', U, hlt, hU, hW, -, h⟩
  obtain ⟨m, hm, -, hσU⟩ := U.exists_pow_mem_of_index_ne_zero hU.index_ne_zero σ
  obtain ⟨a, b, hab⟩ := hP.isCoprime_X_pow_sub_one hq hm.ne' (PadicAlgCl ℓ)
  let f := toLin' (matrixOver ρ (PadicAlgCl ℓ) σ)
  have hf : f.charpoly = P.map (Int.castRingHom _) := by
    rw [charpoly_toLin', matrixOver, charpoly_map, hσ, Polynomial.map_map,
      RingHom.eq_intCast' (RingHom.comp _ _)]
  have hpow : f ^ m = toLin' (matrixOver ρ (PadicAlgCl ℓ) (σ ^ m)) := by
    simp [f, matrixOver, Matrix.map_pow]
  refine hlt.not_ge fun x hx => ?_
  have : aeval f b (matrixOver ρ _ (σ ^ m) *ᵥ x - x) = x := by
    simpa [← hf, f.aeval_self_charpoly, hpow] using congrArg (fun Q => aeval f Q x) hab
  exact this ▸ aeval_apply_smul_mem_of_le_comap (h _ hσU x hx) b f (hW σ)

variable (K) in
private theorem infinite_place [NumberField K] : Infinite (Place K) := by
  have (p : Nat.Primes) : ∃ v : Place K, Ideal.span {((p : ℕ) : ℤ)} = v.asIdeal.under ℤ := by
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    obtain ⟨v, hv, h⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (.span {((p : ℕ) : ℤ)})
    exact ⟨⟨v, hv.isPrime, NeZero.ne v⟩, h.over⟩
  choose v hv using this
  refine .of_injective v fun p q h => Subtype.ext ?_
  have := hv p
  rw [h, ← hv, Ideal.span_singleton_eq_span_singleton] at this
  exact Int.associated_iff_natAbs.1 this

variable {X : Extension K}

theorem Extension.Compatible.finitelyRamified (h : X.Compatible) (p : ℕ) [Fact p.Prime] :
    X.FinitelyRamified p := fun Y V => by
  filter_upwards [h Y, eventually_natCast_notMem Y.L p] with w ⟨_, _, hw⟩ hp using (hw p V hp).1

theorem Extension.Compatible.not_hasFiniteConstituent (h : X.Compatible) {p : ℕ} [Fact p.Prime]
    (Y : X.Level) (V : Y.Layer p) : ¬ HasFiniteConstituent V.ρ := by
  have := infinite_place Y.L
  obtain ⟨w, ⟨P, hP, hw⟩, hp⟩ := ((h Y).and (eventually_natCast_notMem Y.L p)).exists
  obtain ⟨σ, hσ⟩ := Galois.exists_isFrobenius w
  exact Galois.not_hasFiniteConstituent_of_charpoly hP (HeightOneSpectrum.one_lt_absNorm w).ne'
    ((hw p V hp).2 σ hσ)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
