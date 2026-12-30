import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.PadicComplexCount
set_option autoImplicit false
open scoped Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.B3spec

theorem not_dvd_absNorm {K : Type} [Field K] [NumberField K] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (p : ℕ) [hp : Fact p.Prime] (h : (p : 𝓞 K) ∉ w.asIdeal) : ¬ p ∣ Ideal.absNorm w.asIdeal := by
  intro hd
  have : w.asIdeal.IsMaximal := w.isMaximal
  let : Field (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.field _
  have : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
  obtain ⟨n, hl, hcard⟩ := FiniteField.card (𝓞 K ⧸ w.asIdeal) (ringChar (𝓞 K ⧸ w.asIdeal))
  have hN : Ideal.absNorm w.asIdeal = Fintype.card (𝓞 K ⧸ w.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [hN, hcard] at hd
  have hpl : p = ringChar (𝓞 K ⧸ w.asIdeal) := (Nat.prime_dvd_prime_iff_eq hp.out hl).1 (hp.out.dvd_of_dvd_pow hd)
  apply h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hpl, ringChar.Nat.cast_ringChar]

theorem norm_absNorm {K : Type} [Field K] [NumberField K] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (p : ℕ) [hp : Fact p.Prime] (h : (p : 𝓞 K) ∉ w.asIdeal) :
    ‖((Ideal.absNorm w.asIdeal : ℕ) : AutomorphyLiftingStatement.Ql p)‖ = 1 := by
  have e : ((Ideal.absNorm w.asIdeal : ℕ) : AutomorphyLiftingStatement.Ql p) =
      ((((Ideal.absNorm w.asIdeal : ℕ) : ℚ_[p])) : PadicAlgCl p) := by
    rw [map_natCast]
  rw [e, PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (not_dvd_absNorm w p h))

theorem even_iN {N i : ℕ} (hN : Odd N) : Even (i * (N - i)) := by
  rcases Nat.even_or_odd i with h | h
  · exact Nat.even_mul.2 (Or.inl h)
  · exact Nat.even_mul.2 (Or.inr (Nat.Odd.sub_odd hN h))

theorem ev_eq {K : Type} [Field K] [NumberField K] (w : AdelicSymplecticBasics.Pl K) (N i : ℕ) (s : Multiset ℂ) (m : ℕ)
    (hm : i * (N - i) = m + m) :
    UnitaryTraceFormula.ev w N i s = ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ m * s.esymm i := by
  unfold UnitaryTraceFormula.ev SymplecticTransfer.qv
  have h2 : (((i * (N - i) : ℕ) : ℂ) / 2) = ((m : ℕ) : ℂ) := by
    rw [hm]; push_cast; ring
  rw [h2, Complex.cpow_natCast, Complex.ofReal_natCast]

theorem esymm_big (s : Multiset ℂ) (N i : ℕ) (hs : Multiset.card s = N) (hi : N < i) : s.esymm i = 0 := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_eq_empty _ (by omega)]
  simp

open AutomorphyLiftingStatement (Ql)
theorem norm_normalizedEigenvalue_off_p {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {N : ℕ} (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (κ f : ℕ) (w₀ : AdelicSymplecticBasics.Pl k) (b : AdelicSymplecticBasics.Pl k × ℕ) (hb : b.1 ≠ w₀) (hp : (p : 𝓞 k) ∉ b.1.asIdeal)
    (hN : Odd N) (s₁ s₂ : Multiset ℂ) :
    ‖ArtinGalois.DC.nv (N := N) p ι κ f w₀ b (UnitaryTraceFormula.ev b.1 N b.2 s₁) - ArtinGalois.DC.nv (N := N) p ι κ f w₀ b (UnitaryTraceFormula.ev b.1 N b.2 s₂)‖ =
      ‖ι.symm (s₁.esymm b.2 - s₂.esymm b.2)‖ := by
  obtain ⟨m, hm⟩ := even_iN (i := b.2) hN
  unfold ArtinGalois.DC.nv
  rw [if_neg hb, if_neg hb, ev_eq _ _ _ _ m hm, ev_eq _ _ _ _ m hm, ← map_sub, ← mul_sub, map_mul, map_pow,
    map_natCast, norm_mul, norm_pow, norm_absNorm _ p hp, one_pow, one_mul]

theorem normalizedEigenvalue_at_w0 {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {N : ℕ} (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (κ f : ℕ) (w₀ : AdelicSymplecticBasics.Pl k) (b : AdelicSymplecticBasics.Pl k × ℕ) (hb : b.1 = w₀) (hq : (SymplecticTransfer.qv w₀ : ℝ) = p ^ f)
    (hκ : 0 < κ) (hN : Odd N) (s₁ s₂ : Multiset ℂ) :
    ArtinGalois.DC.nv (N := N) p ι κ f w₀ b (UnitaryTraceFormula.ev b.1 N b.2 s₁) - ArtinGalois.DC.nv (N := N) p ι κ f w₀ b (UnitaryTraceFormula.ev b.1 N b.2 s₂) =
      (p : Ql p) ^ (f * (κ * b.2 * (N - b.2) / 2)) * ι.symm (s₁.esymm b.2 - s₂.esymm b.2) := by
  obtain ⟨m, hm⟩ := even_iN (i := b.2) hN
  have hA : Ideal.absNorm b.1.asIdeal = p ^ f := by
    rw [hb]; unfold SymplecticTransfer.qv at hq; exact_mod_cast hq
  have e1 : (κ - 1) * b.2 * (N - b.2) / 2 = (κ - 1) * m := by
    rw [mul_assoc, hm, show (κ - 1) * (m + m) = 2 * ((κ - 1) * m) by ring]
    exact Nat.mul_div_cancel_left _ two_pos
  have e2 : κ * b.2 * (N - b.2) / 2 = κ * m := by
    rw [mul_assoc, hm, show κ * (m + m) = 2 * (κ * m) by ring]
    exact Nat.mul_div_cancel_left _ two_pos
  have e3 : f * ((κ - 1) * m) + f * m = f * (κ * m) := by
    obtain ⟨j, rfl⟩ : ∃ j, κ = j + 1 := ⟨κ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  unfold ArtinGalois.DC.nv
  rw [if_pos hb, if_pos hb, ev_eq _ _ _ _ m hm, ev_eq _ _ _ _ m hm, hA, ← mul_sub, ← map_sub, ← mul_sub, map_mul, map_pow,
    map_natCast, ← mul_assoc, e1, e2, Nat.cast_pow, ← pow_mul, ← pow_add, e3]

end ArtinGaloisProofs.B3spec
