import Gln.AutomorphicForms.GeneralLinear.RationalPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory Polynomial
open scoped Classical ComplexConjugate NumberTheorySymbols

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalPlacesDescription
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RationalPlaces

abbrev φ : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)

def e : Nat.Primes ≃ Pl ℚ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm

lemma gen (p : Nat.Primes) : Rat.HeightOneSpectrum.natGenerator (e p) = (p : ℕ) := by
  have : Rat.HeightOneSpectrum.primesEquiv (e p) = p := Equiv.apply_symm_apply _ p
  exact congrArg Subtype.val this

lemma absNorm_eq_natGenerator (v : Pl ℚ) : Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  have e := Ideal.quotientEquiv v.asIdeal (Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℤ)})
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) (by rw [Rat.HeightOneSpectrum.span_natGenerator]; rfl)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr e.toEquiv,
    Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv, Nat.card_zmod]

lemma mem_iff (p : Nat.Primes) (a : 𝓞 ℚ) : a ∈ (e p).asIdeal ↔ ((p : ℕ) : ℤ) ∣ φ a := by
  rw [← Ideal.apply_mem_of_equiv_iff (f := φ), ← Rat.HeightOneSpectrum.span_natGenerator, gen,
    Ideal.mem_span_singleton]

lemma sq_iff (p : Nat.Primes) (n : ℕ) :
    (∃ x : 𝓞 ℚ, x ^ 2 - n ∈ (e p).asIdeal) ↔ IsSquare (((n : ℤ) : ZMod p)) := by
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    simp only [map_sub, map_pow, map_natCast, Int.cast_sub, Int.cast_pow, Int.cast_natCast] at hx
    refine ⟨((φ x : ℤ) : ZMod p), ?_⟩
    rw [Int.cast_natCast, ← sq]
    exact (sub_eq_zero.1 hx).symm
  · rintro ⟨y, hy⟩
    refine ⟨φ.symm (y.val : ℤ), ?_⟩
    rw [mem_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [map_sub, map_pow, map_natCast, RingEquiv.apply_symm_apply, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [Int.cast_natCast] at hy
    rw [hy]; ring

theorem main : NumberFieldPlaces.St_leg → RationalPlacesAndJacobiSymbol := by
  intro _
  refine ⟨e, fun p => ⟨by rw [absNorm_eq_natGenerator, gen], fun n => ?_⟩⟩
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  have h1 : ((n : 𝓞 ℚ) ∈ (e p).asIdeal ↔ (p : ℕ) ∣ n) := by
    rw [mem_iff, map_natCast, Int.natCast_dvd_natCast]
  refine ⟨h1, fun _ => ?_⟩
  unfold quadraticSymbolNat
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hz : ((n : ℤ) : ZMod p) = 0 ↔ (p : ℕ) ∣ n := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]
  split_ifs with a b
  · rw [(legendreSym.eq_zero_iff p n).2 (hz.2 (h1.1 a))]; simp
  · rw [(legendreSym.eq_one_iff p (fun h => a (h1.2 (hz.1 h)))).2 ((sq_iff p n).1 b)]; simp
  · rw [(legendreSym.eq_neg_one_iff p).2 (fun h => b ((sq_iff p n).2 h))]; simp

end GeneralLinearForms.Proofs₂.RationalPlacesDescription
