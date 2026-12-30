import Gln.ForMathlib.Valuation.AbsoluteValue.Real
import Gln.ForMathlib.Valuation.Place.Conjugate
import Gln.ForMathlib.Valuation.Extension.Basic
import Gln.ForMathlib.Valuation.Congruence
import Gln.ForMathlib.NumberField.Galois.ConjugatePrimes
import Gln.ForMathlib.NumberField.Place.Average
import Gln.ForMathlib.Compatibility02.LemmasPart02
later_mathlib

open Module Function Real IsDedekindDomain NumberField

theorem NumberField.exists_compositum (F E L : Type) [Field F] [Field E] [Field L] [NumberField E]
    [NumberField L] [Algebra F E] [Algebra F L] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M) (_ : Algebra E M)
      (_ : Algebra L M), IsScalarTower F E M ∧ IsScalarTower F L M := by
  have : CharZero F := (algebraMap F E).charZero
  have : Module.Finite F L := .of_restrictScalars_finite ℚ F L
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal (TensorProduct F E L)
  let M := TensorProduct F E L ⧸ 𝔪
  let : Field M := Ideal.Quotient.field 𝔪
  let j : L →ₐ[F] M := (Ideal.Quotient.mkₐ F 𝔪).comp Algebra.TensorProduct.includeRight
  exact ⟨M, _, .of_module_finite E M, _, _, j.toAlgebra, inferInstance, .of_algHom j⟩

open IntermediateField in
theorem NumberField.exists_isGalois_mem {L : Type*} [Field L] [NumberField L]
    (s : AlgebraicClosure L) :
    ∃ (M : IntermediateField L (AlgebraicClosure L)) (_ : NumberField M), IsGalois ℚ M ∧ s ∈ M := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := L) s)
  have := Module.Finite.trans (R := ℚ) L L⟮s⟯
  have := IsAlgClosure.ofAlgebraic ℚ L (AlgebraicClosure L)
  let N := normalClosure ℚ L⟮s⟯ (AlgebraicClosure L)
  have le : L⟮s⟯.restrictScalars ℚ ≤ N := le_normalClosure _
  exact ⟨N.toSubfield.toIntermediateField fun x => le (L⟮s⟯.algebraMap_mem x),
    .of_module_finite ℚ N, (IsGalois.normalClosure ℚ _ _ : IsGalois ℚ N), le (mem_adjoin_simple_self L s)⟩

open IntermediateField in
theorem IntermediateField.exists_isGalois_isSquare (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField E] : ∃ N ≥ E, ∃ _ : NumberField N, IsGalois ℚ N ∧ Fact (IsSquare (-1 : N)) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure ℚ)
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) i)
  obtain ⟨le, mem⟩ := sup_le_iff.1 (E ⊔ ℚ⟮i⟯).le_normalClosure
  exact ⟨_, le, .of_module_finite ℚ _, by convert! GeneralLemmas.isGalois_normalClosure_rat (E ⊔ ℚ⟮i⟯),
    ⟨⟨i, mem (mem_adjoin_simple_self ℚ i)⟩, Subtype.ext hi⟩⟩

theorem NumberField.exists_isGalois_isSquare (K : Type) [Field K] [NumberField K] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N),
      IsGalois ℚ N ∧ Fact (IsSquare (-1 : N)) ∧ Nonempty (K →+* N) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure K)
  obtain ⟨N, _, galois, mem⟩ := exists_isGalois_mem i
  exact ⟨N, _, ‹_›, galois, ⟨⟨i, mem⟩, Subtype.ext hi⟩, ⟨algebraMap K N⟩⟩

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace IsDedekindDomain.HeightOneSpectrum

section ValuationSubring

instance finite_residueField_valuationSubring (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.valuation K).valuationSubring) := by
  rw [← v.valuationSubringAtPrime_eq_valuationSubring]
  exact .of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal (v.valuationSubringAtPrime K)).toEquiv

theorem _root_.ValuationSubring.exists_heightOneSpectrum_eq_of_ne_top {O : ValuationSubring K}
    (hO : O ≠ ⊤) :
    ∃ v : HeightOneSpectrum (𝓞 K), O = (v.valuation K).valuationSubring :=
  O.exists_eq_valuationSubring_adic hO fun a ↦
    O.mem_of_valuation_le_one _ (O.valuation.le_one_of_isIntegral a.isIntegral_coe)

variable {Ω : Type*} [Field Ω] (v : HeightOneSpectrum (𝓞 K))

theorem exists_valuationSubring_comap_eq (ι : K →+* Ω) :
    ∃ O : ValuationSubring Ω, O.comap ι = (v.valuation K).valuationSubring :=
  letI := ι.toAlgebra
  (v.valuation K).valuationSubring.exists_comap_eq

variable {v} {ι : K →+* Ω} {O : ValuationSubring Ω}

theorem isEquiv_of_comap_eq (hO : O.comap ι = (v.valuation K).valuationSubring) :
    (O.valuation.comap ι).IsEquiv (v.valuation K) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ← hO]
  ext x
  exact O.valuation_le_one_iff (ι x)

theorem valuation_le_iff_of_comap_eq (hO : O.comap ι = (v.valuation K).valuationSubring)
    {x y : K} : O.valuation (ι x) ≤ O.valuation (ι y) ↔ v.valuation K x ≤ v.valuation K y :=
  (isEquiv_of_comap_eq hO).le_iff_le

theorem mem_iff_valuation_le_one_of_comap_eq (hO : O.comap ι = (v.valuation K).valuationSubring)
    {x : K} :
    ι x ∈ O ↔ v.valuation K x ≤ 1 := by
  rw [← ValuationSubring.mem_comap, hO, Valuation.mem_valuationSubring_iff]

theorem valuation_eq_one_iff_of_comap_eq (hO : O.comap ι = (v.valuation K).valuationSubring)
    {x : K} : O.valuation (ι x) = 1 ↔ v.valuation K x = 1 :=
  (isEquiv_of_comap_eq hO).eq_one_iff_eq_one

theorem _root_.ValuationSubring.exists_residueChar_eq (O : ValuationSubring Ω) (ι : K →+* Ω)
    {l : ℕ} (hl : l.Prime)
    (lt : O.valuation l < 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), v.residueChar = l ∧
      O.comap ι = (v.valuation K).valuationSubring := by
  have pole : 1 < O.valuation (ι (l : K)⁻¹) :=
    ((O.valuation.comap ι).val_lt_one_iff (mod_cast hl.ne_zero)).1 (by simpa)
  have ne_top : O.comap ι ≠ ⊤ := fun top ↦ pole.not_ge (O.valuation_le_one ⟨_, top.ge trivial⟩)
  obtain ⟨v, hO⟩ := ValuationSubring.exists_heightOneSpectrum_eq_of_ne_top ne_top
  have dvd : v.residueChar ∣ l := by
    simpa [← valuation_eq_one_iff_of_comap_eq hO, lt.ne] using
      v.valuation_natCast_eq_one_iff (n := l)
  exact ⟨v, (Nat.prime_dvd_prime_iff_eq v.residueChar_prime hl).1 dvd, hO⟩

theorem comap_valuationSubring [Algebra K L] (w : HeightOneSpectrum (𝓞 L)) :
    (w.valuation L).valuationSubring.comap (algebraMap K L) =
      ((w.under (𝓞 K)).valuation K).valuationSubring := by
  ext x
  simpa using w.valuation_algebraMap_le_iff x 1

theorem valuation_algebraMap_eq_one_iff [Algebra K L] (w : HeightOneSpectrum (𝓞 L)) {x : K} :
    w.valuation L (algebraMap K L x) = 1 ↔ (w.under (𝓞 K)).valuation K x = 1 :=
  (w.valuation L).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.trans
    (valuation_eq_one_iff_of_comap_eq w.comap_valuationSubring)

end ValuationSubring

theorem card_inertia [Algebra K L] [IsGalois K L] (w : HeightOneSpectrum (𝓞 L)) :
    Nat.card (w.asIdeal.inertia Gal(L/K)) = w.asIdeal.ramificationIdx (𝓞 K) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (w.asIdeal.under (𝓞 K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]

theorem ramificationIdx_dvd_finrank [Algebra K L] [IsGalois K L] (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.ramificationIdx (𝓞 K) ∣ finrank K L := by
  rw [← card_inertia, ← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_subgroup_dvd_card _

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

namespace Place

theorem eq_of_abs_lt_one_iff {v w : Place K} (ball_eq : ∀ x, v.abs x < 1 ↔ w.abs x < 1) :
    v = w := by
  have half_lt (u : InfinitePlace K) : (infinite u).abs 2⁻¹ < 1 := by
    norm_num [← u.norm_embedding_eq, map_ofNat]
  have le_half (p : HeightOneSpectrum (𝓞 K)) : ¬(finite p).abs 2⁻¹ < 1 := by
    simpa [one_le_inv₀] using (finite p).abs_natCast_le 2
  obtain v | v := v <;> obtain w | w := w
  · exact congrArg infinite
      (InfinitePlace.eq_iff_isEquiv.2 (AbsoluteValue.isEquiv_iff_lt_one_iff.2 ball_eq))
  · exact absurd ((ball_eq _).1 (half_lt v)) (le_half w)
  · exact absurd ((ball_eq _).2 (half_lt w)) (le_half v)
  · congr 1
    ext a
    simp only [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K), ← abs_finite_lt_one_iff,
      ball_eq]

theorem abs_injective : Injective (Place.abs : Place K → AbsoluteValue K ℝ) :=
  fun _ _ eq ↦ eq_of_abs_lt_one_iff fun _ ↦ by rw [eq]

theorem under_under {F : Type*} [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] (w : Place L) : (w.under K).under F = w.under F :=
  abs_injective <| AbsoluteValue.ext fun x ↦ by
    simp only [← abs_algebraMap, ← IsScalarTower.algebraMap_apply]

end Place

end NumberField

namespace IsDedekindDomain.HeightOneSpectrum

open NumberField
open scoped NNReal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (w : HeightOneSpectrum (𝓞 K))

noncomputable def realValuation : Valuation K ℝ≥0 :=
  (Place.finite w).abs.toValuation (Place.isNonarchimedean_abs_finite w)

@[simp] theorem coe_realValuation (x : K) : w.realValuation x = (Place.finite w).abs x := rfl

theorem realValuation_lt_one_iff_mem {a : 𝓞 K} : w.realValuation a < 1 ↔ a ∈ w.asIdeal :=
  (Place.abs_finite_lt_one_iff w).trans (w.valuation_lt_one_iff_mem a)

theorem realValuation_residueChar_lt_one : w.realValuation w.residueChar < 1 := by
  simpa using w.realValuation_lt_one_iff_mem.2 (w.natCast_mem_iff.2 dvd_rfl)

instance : w.realValuation.IsNontrivial where
  exists_val_nontrivial := ⟨w.residueChar, by simp [w.residueChar_prime.ne_zero],
    w.realValuation_residueChar_lt_one.ne⟩

variable (K) in
theorem comap_realValuation (w : HeightOneSpectrum (𝓞 L)) :
    w.realValuation.comap (algebraMap K L) = (w.under (𝓞 K)).realValuation :=
  Valuation.ext fun x ↦ NNReal.eq ((Place.finite w).abs_algebraMap x)

end IsDedekindDomain.HeightOneSpectrum
