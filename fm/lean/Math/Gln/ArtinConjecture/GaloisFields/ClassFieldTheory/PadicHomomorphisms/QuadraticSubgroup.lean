import Mathlib
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.InfinitelyManyPrimes

set_option autoImplicit false

open scoped NumberField
open NumberField CharactersWithLocalConditions

noncomputable section
namespace ArtinGaloisProofs.b1_indep2

open ArtinGalois.Data (sqrtF)

instance nfS (a : ℚ) : NumberField (sqrtF a) :=
  { to_charZero := inferInstance, to_finiteDimensional := inferInstance }

def s (a : ℚ) : sqrtF a := ⟨ArtinGalois.Data.sq a, IntermediateField.mem_adjoin_simple_self ℚ _⟩

lemma s_sq (a : ℚ) : s a ^ 2 = (a : sqrtF a) := by
  apply Subtype.ext
  simp [s, ArtinGaloisProofs.b1_i3inf.sq_sq]

lemma finrank_two {a : ℚ} (h : ¬ ∃ b : ℚ, b ^ 2 = a) : Module.finrank ℚ (sqrtF a) = 2 := by
  have hi : IsIntegral ℚ (ArtinGalois.Data.sq a) := Algebra.IsIntegral.isIntegral _
  show Module.finrank ℚ (IntermediateField.adjoin ℚ {ArtinGalois.Data.sq a}) = 2
  rw [IntermediateField.adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => h ⟨b, hb⟩) ?_
    (Polynomial.monic_X_pow_sub_C _ two_ne_zero), Polynomial.natDegree_X_pow_sub_C]
  simp [ArtinGaloisProofs.b1_i3inf.sq_sq]

lemma not_real {a : ℚ} (ha : a < 0) (φ : sqrtF a →+* ℂ) : ¬ ComplexEmbedding.IsReal φ := by
  intro hr
  have hz : φ (s a) ^ 2 = (a : ℂ) := by rw [← map_pow, s_sq, map_ratCast]
  have h1 : (starRingEnd ℂ) (φ (s a)) = φ (s a) := by
    have := congrArg (fun f => f (s a)) (ComplexEmbedding.isReal_iff.1 hr)
    simpa using this
  have him := Complex.conj_eq_iff_im.1 h1
  have := congrArg Complex.re hz
  simp [pow_two, him] at this
  have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
  nlinarith [mul_self_nonneg (φ (s a)).re]

lemma totCx {a : ℚ} (ha : a < 0) : IsTotallyComplex (sqrtF a) :=
  ⟨fun _ => InfinitePlace.isComplex_iff.2 (not_real ha _)⟩

lemma card_one {a : ℚ} (ha : a < 0) (h : ¬ ∃ b : ℚ, b ^ 2 = a) :
    Fintype.card (InfinitePlace (sqrtF a)) = 1 := by
  have := totCx ha
  have e1 := InfinitePlace.card_add_two_mul_card_eq_rank (sqrtF a)
  have e2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (sqrtF a)
  rw [IsTotallyComplex.nrRealPlaces_eq_zero, finrank_two h] at e1
  rw [IsTotallyComplex.nrRealPlaces_eq_zero] at e2
  omega

lemma tors {a : ℚ} (ha : a < 0) (h : ¬ ∃ b : ℚ, b ^ 2 = a) (x : (sqrtF a)ˣ) (i1 : IsIntegral ℤ (x : sqrtF a))
    (i2 : IsIntegral ℤ ((x⁻¹ : (sqrtF a)ˣ) : sqrtF a)) : ∃ n : ℕ, 0 < n ∧ (x : sqrtF a) ^ n = 1 := by
  have hn : |Algebra.norm ℚ (x : sqrtF a)| = 1 := by
    have hu : IsUnit (⟨x, i1⟩ : 𝓞 (sqrtF a)) :=
      IsUnit.of_mul_eq_one (⟨_, i2⟩ : 𝓞 (sqrtF a)) (RingOfIntegers.ext (by
        show (x : sqrtF a) * ((x⁻¹ : (sqrtF a)ˣ) : sqrtF a) = 1
        exact x.mul_inv))
    have := NumberField.isUnit_iff_norm.1 hu
    convert this using 2
    exact (RingOfIntegers.coe_norm ℚ (⟨x, i1⟩ : 𝓞 (sqrtF a))).symm
  have hsub : ∀ w w' : InfinitePlace (sqrtF a), w = w' :=
    Fintype.card_le_one_iff.1 (card_one ha h).le
  obtain ⟨n, n0, e⟩ := Embeddings.pow_eq_one_of_norm_eq_one (sqrtF a) ℂ i1 fun φ => by
    have key := InfinitePlace.prod_eq_abs_norm (x : sqrtF a)
    rw [Finset.prod_eq_single (InfinitePlace.mk φ) (fun b _ hb => (hb (hsub _ _)).elim)
      (fun hh => (hh (Finset.mem_univ _)).elim), hn, InfinitePlace.apply] at key
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) InfinitePlace.mult_pos.ne').1 (by exact_mod_cast key)
  exact ⟨n, n0, e⟩

lemma multiplicative_padicInt_eq_one_of_pow₂ {p : ℕ} [Fact p.Prime] {y : Multiplicative ℤ_[p]} {n : ℕ} (hn : 0 < n) (h : y ^ n = 1) : y = 1 := by
  have : (n : ℤ_[p]) * y.toAdd = 0 := by rw [← nsmul_eq_mul, ← toAdd_pow, h, toAdd_one]
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hn.ne')
  · exact toAdd_eq_zero.1 h0

lemma exists_not_mem {a : ℚ} (h : ¬ ∃ b : ℚ, b ^ 2 = a) : ∃ c : G, c ∉ Gal (sqrtF a) := by
  by_contra hn
  push Not at hn
  obtain ⟨r, hr⟩ := ArtinGaloisProofs.b1_i3inf.isSquare_of_fixed (fun g => ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂.1 (hn g))
    (ArtinGaloisProofs.b1_i3inf.sq_sq a)
  exact h ⟨r, by rw [hr, pow_two]⟩

lemma xor_mul {a : ℚ} (ha : a ≠ 0) {d : G} (hd : d ∉ Gal (sqrtF a)) (b : G) :
    Xor (b * d ∈ Gal (sqrtF a)) (b ∈ Gal (sqrtF a)) := by
  have s0 : ArtinGalois.Data.sq a ≠ 0 := fun e => ha (by
    have := ArtinGaloisProofs.b1_i3inf.sq_sq a
    rw [e] at this
    exact (algebraMap ℚ Qb).injective (by simpa using this.symm))
  have ne : -ArtinGalois.Data.sq a ≠ ArtinGalois.Data.sq a := fun e => s0 (by
    have : (2 : Qb) * ArtinGalois.Data.sq a = 0 := by linear_combination -e
    simpa using this)
  simp only [ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂] at hd ⊢
  have hd' := (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg d a).resolve_left hd
  have e : (b * d) (ArtinGalois.Data.sq a) = -b (ArtinGalois.Data.sq a) := by
    show b (d (ArtinGalois.Data.sq a)) = _
    rw [hd', map_neg]
  rw [e]
  rcases ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg b a with hb | hb <;> rw [hb]
  · exact Or.inr ⟨rfl, ne⟩
  · exact Or.inl ⟨neg_neg _, ne⟩

end ArtinGaloisProofs.b1_indep2
