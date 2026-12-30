import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians.AffinePlaces
open ProPGrothendieck.FW IsDedekindDomain HeightOneSpectrum WithZero Polynomial

variable {k F A : Type} [Field k] [Field F] [Algebra k F] [CommRing A] [Algebra A F]

theorem mem_of_isIntegral {V : ValuationSubring F} (h : ∀ a, algebraMap A F a ∈ V) {x : F}
    (hx : IsIntegral A x) : x ∈ V := by
  have : IsIntegral V x := hx.map_of_comp_eq ((algebraMap A F).codRestrict V h) (.id F) rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact y.2

section dedekind
variable [IsDedekindDomain A] [IsFractionRing A F] [Algebra k A] [IsScalarTower k A F]

variable (k F) in
def place (p : HeightOneSpectrum A) : Pl k F :=
  ⟨(p.valuation F).valuationSubring,
    fun c => by rw [IsScalarTower.algebraMap_apply k A F]; exact p.valuation_le_one _,
    by simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]; infer_instance⟩

theorem place_injective : Function.Injective (place k F (A := A)) :=
  fun _ _ h => eq_of_valuation_isEquiv_valuation (K := F)
    ((Valuation.isEquiv_iff_valuationSubring _ _).2 (congrArg Subtype.val h))

theorem algebraMap_mem_place (p : HeightOneSpectrum A) (a : A) :
    algebraMap A F a ∈ (place k F p).1 := p.valuation_le_one a

theorem isEquiv_place (p : HeightOneSpectrum A) : (place k F p).1.valuation.IsEquiv (p.valuation F) :=
  (p.valuation F).isEquiv_valuation_valuationSubring.symm

theorem mem_nonunits_place (p : HeightOneSpectrum A) (a : A) :
    algebraMap A F a ∈ (place k F p).1.nonunits ↔ a ∈ p.asIdeal :=
  (isEquiv_place p).lt_one_iff_lt_one.trans (p.valuation_lt_one_iff_mem a)

theorem exists_place_eq (V : Pl k F) (h : ∀ a, algebraMap A F a ∈ V.1) :
    ∃ p : HeightOneSpectrum A, place k F p = V := by
  let P : Ideal A := (IsLocalRing.maximalIdeal V.1).comap ((algebraMap A F).codRestrict V.1 h)
  have hinv : ∀ s ∉ P, (algebraMap A F s)⁻¹ ∈ V.1 := fun s hs => by
    by_contra hn
    exact hs (ValuationSubring.coe_mem_nonunits_iff.mp (V.1.mem_nonunits_iff_or.mpr (.inr hn)))
  have hP : P ≠ ⊥ := fun hP => V.2.2 <| top_unique fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    rw [div_eq_mul_inv]
    exact mul_mem (h a) (hinv s (by simpa [hP] using hs))
  let p : HeightOneSpectrum A := ⟨P, Ideal.comap_isPrime _ _, hP⟩
  refine ⟨p, Subtype.ext (p.valuationSubringAtPrime_eq_valuationSubring.symm.trans ?_)⟩
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ V.2.2
  rintro _ ⟨a, s, hs, rfl⟩
  exact mul_mem (h a) (hinv s hs)

theorem uniformizer_place_iff_valuation_eq (p : HeightOneSpectrum A) (t : F) :
    Un (place k F p) t ↔ p.valuation F t = exp (-1) := by
  have key : ∀ x : ℤᵐ⁰, x < 1 ↔ x ≤ exp (-1) := fun x => by
    induction x using expRecOn with
    | zero => simp
    | exp n => rw [← exp_zero, exp_lt_exp, exp_le_exp]; omega
  obtain ⟨u, hu⟩ := p.valuation_exists_uniformizer F
  have e := isEquiv_place (k := k) (F := F) p
  simp only [Un, e.lt_one_iff_lt_one, e.le_iff_le, key]
  exact ⟨fun h => h.1.antisymm (hu ▸ h.2 u hu.le), fun h => ⟨h.le, fun a ha => h ▸ ha⟩⟩

theorem order_place_iff (p : HeightOneSpectrum A) (f : F) (n : ℤ) :
    (∀ t, Un (place k F p) t → (place k F p).1.valuation f = (place k F p).1.valuation t ^ n) ↔
      p.valuation F f = exp (-n) := by
  have key : ∀ t, Un (place k F p) t →
      ((place k F p).1.valuation f = (place k F p).1.valuation t ^ n ↔
        p.valuation F f = exp (-n)) := fun t ht => by
    rw [← map_zpow₀, (isEquiv_place p).eq_iff, map_zpow₀, (uniformizer_place_iff_valuation_eq p t).mp ht, ← exp_zsmul,
      smul_eq_mul, mul_neg_one]
  obtain ⟨u, hu⟩ := p.valuation_exists_uniformizer F
  rw [← uniformizer_place_iff_valuation_eq (k := k)] at hu
  exact ⟨fun h => (key u hu).mp (h u hu), fun h t ht => (key t ht).mpr h⟩

end dedekind

theorem isAlgebraic_of_trdeg [IsDomain A] [Algebra k A] [IsScalarTower k A F] [FaithfulSMul A F]
    (hA : Algebra.trdeg k A = 1) (hF : Fn k F) : Algebra.IsAlgebraic A F := by
  have h := trdeg_add_eq k A (A := F)
  rw [hA, hF.2] at h
  exact trdeg_eq_zero_iff.mp
    (Cardinal.eq_of_add_eq_add_left (h.trans (add_zero 1).symm) Cardinal.one_lt_aleph0)

theorem finite_of_isAlgebraic (E : Type) [Field E] [Algebra k E] [Algebra E F] [IsScalarTower k E F]
    [Algebra.IsAlgebraic E F] (hF : Fn k F) : Module.Finite E F :=
  have := IntermediateField.fg_top_iff.mp hF.1
  have := Algebra.EssFiniteType.of_comp k E F
  Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem exists_affine [CharZero k] (hF : Fn k F) (V : Pl k F) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDedekindDomain A) (_ : Algebra k A) (_ : Algebra A F)
      (_ : IsScalarTower k A F) (_ : IsFractionRing A F) (_ : Algebra.FiniteType k A)
      (p : HeightOneSpectrum A), place k F p = V := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ V.1 := not_forall.mp fun h => V.2.2 (top_unique fun x _ => h x)
  have ht : Transcendental k y⁻¹ := fun h =>
    hy (mem_of_isIntegral V.2.1 (IsAlgebraic.inv_iff.mp h).isIntegral)
  let : Algebra k[X] F := (aeval y⁻¹).toRingHom.toAlgebra
  have : IsScalarTower k k[X] F := .of_algHom (aeval y⁻¹)
  have : FaithfulSMul k[X] F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp ht)
  have hV : ∀ a, algebraMap k[X] F a ∈ V.1 := fun a => by
    change aeval y⁻¹ a ∈ V.1
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (V.2.1 _) (pow_mem ((V.1.mem_or_inv_mem y).resolve_left hy) _)
  have : Algebra.IsAlgebraic k[X] F := isAlgebraic_of_trdeg Polynomial.trdeg_of_isDomain hF
  let := FractionRing.liftAlgebra k[X] F
  have : IsScalarTower k (FractionRing k[X]) F := .to₁₃₄ k k[X] _ _
  have : Algebra.IsAlgebraic (FractionRing k[X]) F :=
    .extendScalars (IsFractionRing.injective k[X] _)
  have := finite_of_isAlgebraic (FractionRing k[X]) hF
  have := integralClosure.isDedekindDomain k[X] (FractionRing k[X]) F
  have := IsIntegralClosure.isFractionRing_of_finite_extension k[X] (FractionRing k[X]) F
    (integralClosure k[X] F)
  have := IsIntegralClosure.finite k[X] (FractionRing k[X]) F (integralClosure k[X] F)
  exact ⟨integralClosure k[X] F, _, ‹_›, inferInstance, _, inferInstance, ‹_›,
    .trans (S := k[X]) inferInstance inferInstance,
    exists_place_eq V fun a => mem_of_isIntegral hV a.2⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians.AffinePlaces
