import Gln.ForMathlib.NumberField.Order

open IsDedekindDomain NumberField
open scoped Pointwise

instance NumberField.RingOfIntegers.smulCommClass_algEquiv (K : Type*) {L : Type*} [Field K]
    [Field L] [Algebra K L] : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) where
  smul_comm σ a b := by
    have fixed : σ • algebraMap (𝓞 K) (𝓞 L) a = algebraMap (𝓞 K) (𝓞 L) a :=
      RingOfIntegers.ext (σ.commutes a)
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', fixed]

instance IsDedekindDomain.HeightOneSpectrum.instMulAction {R G : Type*} [CommRing R]
    [IsDedekindDomain R] [Group G] [MulSemiringAction G R] : MulAction G (HeightOneSpectrum R) where
  smul g v := ⟨g • v.asIdeal, inferInstance, by simpa using (MulAction.injective g).ne v.ne_bot⟩
  one_smul v := HeightOneSpectrum.ext (one_smul G v.asIdeal)
  mul_smul g h v := HeightOneSpectrum.ext (mul_smul g h v.asIdeal)

namespace NumberField

variable {K L G : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Group G]
  [MulSemiringAction G L] (g : G) (w : HeightOneSpectrum (𝓞 L))

theorem asIdeal_smul : (g • w).asIdeal = g • w.asIdeal := rfl

@[simp] theorem residueChar_smul : (g • w).residueChar = w.residueChar := by
  simp [HeightOneSpectrum.residueChar, Ideal.ringChar_quot, asIdeal_smul]

@[simp] theorem logNorm_smul : (g • w).logNorm = w.logNorm := by
  simp [HeightOneSpectrum.logNorm_eq_inertiaDeg_mul, asIdeal_smul, Ideal.inertiaDeg_smul]

theorem exists_smul_eq_of_under_eq [Finite G] [IsGaloisGroup G K L] {w w' : HeightOneSpectrum (𝓞 L)}
    (eq : w.under (𝓞 K) = w'.under (𝓞 K)) : ∃ g : G, g • w = w' :=
  (Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) G w.asIdeal w'.asIdeal
    congr(($eq).asIdeal)).imp fun _ hg => HeightOneSpectrum.ext hg.symm

open HeightOneSpectrum in
theorem _root_.IsDedekindDomain.HeightOneSpectrum.valuation_smul (σ : G) (x : L) :
    w.valuation L (σ • x) = (σ⁻¹ • w).valuation L x := by
  have integral (a : 𝓞 L) : w.intValuation (σ • a) = (σ⁻¹ • w).intValuation a := by
    obtain rfl | ha := eq_or_ne a 0
    · simp
    have multiplicity_eq : multiplicity w.asIdeal (Ideal.span {σ • a}) =
        multiplicity (σ⁻¹ • w).asIdeal (Ideal.span {a}) := by
      simpa [asIdeal_smul, Ideal.smul_closure] using multiplicity_map_eq
        (MulSemiringAction.toRingEquiv G (Ideal (𝓞 L)) σ) (a := σ⁻¹ • w.asIdeal) (b := .span {a})
    rw [intValuation_eq_exp_neg_multiplicity _ ha,
      intValuation_eq_exp_neg_multiplicity _ ((smul_ne_zero_iff_ne σ).2 ha), multiplicity_eq]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  simp only [smul_div₀', map_div₀, ← algebraMap.smul', valuation_of_algebraMap, integral]

end NumberField
