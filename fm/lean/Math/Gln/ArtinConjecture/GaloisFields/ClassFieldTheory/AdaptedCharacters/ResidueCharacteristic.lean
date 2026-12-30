import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.GaloisConjugates
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField WithZero
open scoped Valued
noncomputable section
namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F

theorem exists_gen (K : Type) [Field K] [NumberField K] : ∃ β : 𝓞 K, ∀ (M : Type) [Field M] [NumberField M]
    [Algebra K M] (g : M ≃ₐ[ℚ] M), g (algebraMap K M (β : K)) = algebraMap K M (β : K) →
      ∀ x : K, g (algebraMap K M x) = algebraMap K M x := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨y, hy0, hyi⟩ :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic α)).exists_integral_multiple
  refine ⟨⟨y • α, hyi⟩, fun M _ _ _ g hg x => ?_⟩
  have hgα : g (algebraMap K M α) = algebraMap K M α := by
    change g (algebraMap K M (y • α)) = algebraMap K M (y • α) at hg
    rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast] at hg
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hy0) hg
  let ι : K →ₐ[ℚ] M := (algebraMap K M).toRatAlgHom
  let S : IntermediateField ℚ K := (AlgHom.equalizer ((g : M →ₐ[ℚ] M).comp ι) ι).toIntermediateField
    (fun z hz => by
      simp only [AlgHom.mem_equalizer, AlgHom.comp_apply] at hz ⊢
      rw [map_inv₀, map_inv₀, hz])
  have hS : ℚ⟮α⟯ ≤ S := IntermediateField.adjoin_simple_le_iff.2 (by
    show ((g : M →ₐ[ℚ] M).comp ι) α = ι α
    exact hgα)
  rw [hα] at hS
  have := hS (IntermediateField.mem_top (x := x))
  exact this

section primes
variable {L : Type} [Field L] [NumberField L]

theorem not_mem_of_coprime (x : 𝓞 L) (l : ℕ) (hl : l.Prime) (hdiv : ¬ l ∣ Ideal.absNorm (Ideal.span {x}))
    (w : HeightOneSpectrum (𝓞 L)) (hw : (l : 𝓞 L) ∈ w.asIdeal) : x ∉ w.asIdeal := by
  intro hx
  have h1 : ((Ideal.absNorm (Ideal.span {x}) : ℕ) : 𝓞 L) ∈ w.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 hx (Ideal.absNorm_mem _)
  have hc : IsCoprime (l : ℤ) (Ideal.absNorm (Ideal.span {x}) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hdiv)
  obtain ⟨u, v, huv⟩ := hc
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 L) = (u : 𝓞 L) * (l : 𝓞 L) + (v : 𝓞 L) * ((Ideal.absNorm (Ideal.span {x}) : ℕ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) huv
    push_cast at this
    exact this.symm
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ h1)

theorem absNorm_ne (x : 𝓞 L) (hx : x ≠ 0) : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
  rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hx

theorem prime_eq {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {l l' : ℕ} (hl : l.Prime)
    (hl' : l'.Prime) (h : (l : 𝓞 L) ∈ w.asIdeal) (h' : (l' : 𝓞 L) ∈ w.asIdeal) : l = l' := by
  by_contra hne
  have hc : IsCoprime (l : ℤ) (l' : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hl').2 hne)
  obtain ⟨u, v, huv⟩ := hc
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 L) = (u : 𝓞 L) * (l : 𝓞 L) + (v : 𝓞 L) * (l' : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) huv
    push_cast at this
    exact this.symm
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ h')

end primes
end ArtinGaloisProofs.e_adapt
