import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LegendreCurvesDensity.FrobeniusReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualSections.ProfiniteCharacters

namespace AbsoluteGrothendieck.LegendreCurvesDensity
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.LocalPointsOfSections AbsoluteGrothendieck.VirtualSectionRetraction NumberField IsDedekindDomain Pointwise
noncomputable section
variable {k : Type} [Field k] [NumberField k]

abbrev A0 (k : Type) [Field k] [NumberField k] : Subring (RatFuncAlgebraicClosure k) :=
  Subring.closure (Set.range (fun x : 𝓞 k => algebraMap k (RatFuncAlgebraicClosure k) x) ∪ {tt k})
theorem mem_integralElements_iff_isIntegral {b : RatFuncAlgebraicClosure k} : b ∈ BB k ↔ IsIntegral (A0 k) b := Iff.rfl
theorem galois_fixes_algebraMap_base (d : PP k) (c : k) : d (algebraMap k (RatFuncAlgebraicClosure k) c) = algebraMap k (RatFuncAlgebraicClosure k) c := by
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (RatFuncAlgebraicClosure k), AlgEquiv.commutes]
theorem galois_fixes_variable (d : PP k) : d (tt k) = tt k := d.commutes _
theorem galois_fixes_of_mem_baseRing (d : PP k) {x : RatFuncAlgebraicClosure k} (hx : x ∈ A0 k) : d x = x := by
  have : A0 k ≤ RingHom.eqLocus (d : RatFuncAlgebraicClosure k →+* RatFuncAlgebraicClosure k) (RingHom.id _) := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | rfl)
    · exact galois_fixes_algebraMap_base d c
    · exact galois_fixes_variable d
  exact this hx
theorem mem_integralElements_of_mem_baseRing {x : RatFuncAlgebraicClosure k} (hx : x ∈ A0 k) : x ∈ BB k :=
  mem_integralElements_iff_isIntegral.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : A0 k)))
theorem algebraMap_ringOfIntegers_mem_A0 (x : 𝓞 k) : algebraMap k (RatFuncAlgebraicClosure k) x ∈ A0 k := Subring.subset_closure (Or.inl ⟨x, rfl⟩)
theorem tt_mem_A0 : tt k ∈ A0 k := Subring.subset_closure (Or.inr rfl)
theorem algebraMap_ringOfIntegers_mem_integralElements (x : 𝓞 k) : algebraMap k (RatFuncAlgebraicClosure k) x ∈ BB k := mem_integralElements_of_mem_baseRing (algebraMap_ringOfIntegers_mem_A0 x)
theorem variable_mem_integralElements : tt k ∈ BB k := mem_integralElements_of_mem_baseRing tt_mem_A0
theorem galois_apply_mem_integralElements (d : PP k) {b : RatFuncAlgebraicClosure k} (hb : b ∈ BB k) : d b ∈ BB k := by
  let f : RatFuncAlgebraicClosure k →ₐ[A0 k] RatFuncAlgebraicClosure k := { (d : RatFuncAlgebraicClosure k →+* RatFuncAlgebraicClosure k) with commutes' := fun x => galois_fixes_of_mem_baseRing d x.2 }
  exact (mem_integralElements_iff_isIntegral.1 hb).map f
theorem frobeniusAt_iff_exists_liesOverPoint {v : HeightOneSpectrum (𝓞 k)} {a : 𝓞 k} {d : PP k} :
    FrobAt v a d ↔ ∃ y, LiesOverPoint v a y ∧ Frb v y d :=
  ⟨fun ⟨y, h1, h2, h3⟩ => ⟨y, ⟨h1, h2⟩, h3⟩, fun ⟨y, ⟨h1, h2⟩, h3⟩ => ⟨y, h1, h2, h3⟩⟩
theorem reduction_eq_zero_iff_mem_asIdeal (v : HeightOneSpectrum (𝓞 k)) (x : 𝓞 k) : red v x = 0 ↔ x ∈ v.asIdeal := by
  have : Function.Injective (algebraMap (𝓞 k ⧸ v.asIdeal) (ResidueFieldAlgClosure v)) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 k ⧸ v.asIdeal) (FractionRing (𝓞 k ⧸ v.asIdeal)) (ResidueFieldAlgClosure v)]
    exact (algebraMap (FractionRing (𝓞 k ⧸ v.asIdeal)) (ResidueFieldAlgClosure v)).injective.comp
      (IsFractionRing.injective (𝓞 k ⧸ v.asIdeal) (FractionRing (𝓞 k ⧸ v.asIdeal)))
  simp only [red, RingHom.comp_apply]
  rw [map_eq_zero_iff _ this, Ideal.Quotient.eq_zero_iff_mem]
theorem residueCard_eq_card_quotient (v : HeightOneSpectrum (𝓞 k)) : nq v = Nat.card (𝓞 k ⧸ v.asIdeal) := rfl
theorem reduction_pow_residueCard (v : HeightOneSpectrum (𝓞 k)) (x : 𝓞 k) : red v x ^ nq v = red v x := by
  have := v.isMaximal
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := Ideal.Quotient.field v.asIdeal
  have := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  simp only [red, RingHom.comp_apply]
  rw [← map_pow, residueCard_eq_card_quotient, Nat.card_eq_fintype_card, FiniteField.pow_card]
theorem exists_charP_residueCard_eq_pow (v : HeightOneSpectrum (𝓞 k)) :
    ∃ p f : ℕ, p.Prime ∧ CharP (ResidueFieldAlgClosure v) p ∧ 0 < f ∧ nq v = p ^ f := by
  have := v.isMaximal
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := Ideal.Quotient.field v.asIdeal
  have := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  obtain ⟨p, hp, f, h1, h2⟩ := FiniteField.card' (𝓞 k ⧸ v.asIdeal)
  refine ⟨p, f, h1, ?_, f.pos, by rw [residueCard_eq_card_quotient, Nat.card_eq_fintype_card, h2]⟩
  exact charP_of_injective_ringHom (f := algebraMap (𝓞 k ⧸ v.asIdeal) (ResidueFieldAlgClosure v)) (RingHom.injective _) p
theorem two_le_residueCard (v : HeightOneSpectrum (𝓞 k)) : 2 ≤ nq v := by
  obtain ⟨p, f, h1, -, h2, h3⟩ := exists_charP_residueCard_eq_pow v
  exact h3 ▸ h1.two_le.trans (Nat.le_self_pow h2.ne' p)
theorem eq_of_pow_residueCard_eq (v : HeightOneSpectrum (𝓞 k)) {x y : ResidueFieldAlgClosure v} (h : x ^ nq v = y ^ nq v) : x = y := by
  obtain ⟨p, f, h1, h2, -, h3⟩ := exists_charP_residueCard_eq_pow v
  have := Fact.mk h1
  rw [h3] at h
  exact (iterateFrobenius (ResidueFieldAlgClosure v) p f).injective h
end
end AbsoluteGrothendieck.LegendreCurvesDensity
