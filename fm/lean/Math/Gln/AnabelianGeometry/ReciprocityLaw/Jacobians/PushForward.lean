import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.AffinePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open ProPGrothendieck.FW IsDedekindDomain HeightOneSpectrum WithZero AffinePlaces

namespace NormDivisor

theorem exp_sum {ι : Type} (s : Finset ι) (n : ι → ℤ) :
    exp (∑ i ∈ s, n i) = ∏ i ∈ s, exp (n i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [Finset.sum_cons, Finset.prod_cons, exp_add, ih]

section ideals
variable (k : Type) {A B : Type} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [CommRing B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Algebra k A] [Algebra.FiniteType k A] [Algebra A B]
  [Module.Finite A B] [Module.IsTorsionFree A B]

theorem multiplicity_mul (p : HeightOneSpectrum A) {I J : Ideal A} (hI : I ≠ 0) (hJ : J ≠ 0) :
    multiplicity p.asIdeal (I * J) = multiplicity p.asIdeal I + multiplicity p.asIdeal J :=
  _root_.multiplicity_mul p.prime (.of_prime_left p.prime (mul_ne_zero hI hJ))

open Classical in
theorem multiplicity_prime (p q : HeightOneSpectrum A) :
    multiplicity p.asIdeal q.asIdeal = if q = p then 1 else 0 := by
  split_ifs with h
  · subst h
    exact multiplicity_eq_of_emultiplicity_eq_some
      (FiniteMultiplicity.of_prime_left q.prime q.ne_bot).emultiplicity_self
  · exact multiplicity_eq_of_emultiplicity_eq_some <| emultiplicity_eq_zero.mpr fun hd =>
      h (HeightOneSpectrum.ext (q.isMaximal.eq_of_le p.isPrime.ne_top (Ideal.le_of_dvd hd)))

include k

theorem relNorm_prime (q : HeightOneSpectrum B) : Ideal.relNorm A q.asIdeal = (q.under A).asIdeal := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  let := Ideal.Quotient.field (q.asIdeal.under A)
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ q.asIdeal.under A)
  have : IsAlgClosed (A ⧸ q.asIdeal.under A) :=
    .of_ringEquiv k _ (.ofBijective _ IsAlgClosed.algebraMap_bijective_of_isIntegral)
  rw [Ideal.relNorm_eq_pow_of_isMaximal q.asIdeal (q.asIdeal.under A),
    Ideal.inertiaDeg_eq_of_isMaximal (q.asIdeal.under A),
    Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral, pow_one]
  rfl

theorem multiplicity_relNorm {p : HeightOneSpectrum A} {s : Finset (HeightOneSpectrum B)}
    (hs : ∀ q, q ∈ s ↔ q.under A = p) {I : Ideal B} (hI : I ≠ 0) :
    multiplicity p.asIdeal (Ideal.relNorm A I) = ∑ q ∈ s, multiplicity q.asIdeal I := by
  classical
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hI rfl).elim
  | h₂ I h =>
    rw [multiplicity_of_isUnit_right (h.map _)]
    exact (Finset.sum_eq_zero fun q _ => multiplicity_of_isUnit_right h).symm
  | h₃ I Q h hQ ih =>
    obtain ⟨q, rfl⟩ : ∃ q : HeightOneSpectrum B, q.asIdeal = Q :=
      ⟨⟨Q, Ideal.isPrime_of_prime hQ, hQ.ne_zero⟩, rfl⟩
    rw [map_mul, relNorm_prime k, multiplicity_mul p (q.under A).ne_bot
      (Ideal.relNorm_eq_bot_iff.not.mpr h), ih h, multiplicity_prime]
    simp [multiplicity_mul _ q.ne_bot h, Finset.sum_add_distrib, multiplicity_prime, hs]

variable {F L : Type} [Field F] [Field L] [Algebra A F] [IsFractionRing A F] [Algebra B L]
  [IsFractionRing B L] [Algebra F L] [Algebra A L] [IsScalarTower A F L] [IsScalarTower A B L]
  [Module.Finite F L]

theorem valuation_norm {p : HeightOneSpectrum A} {s : Finset (HeightOneSpectrum B)}
    (hs : ∀ q, q ∈ s ↔ q.under A = p) {f : L} (hf : f ≠ 0) :
    p.valuation F (Algebra.norm F f) = ∏ q ∈ s, q.valuation L f := by
  have key : ∀ b : B, b ≠ 0 → p.valuation F (Algebra.norm F (algebraMap B L b)) =
      ∏ q ∈ s, q.valuation L (algebraMap B L b) := fun b hb => by
    have hI : Ideal.span {b} ≠ 0 := by simpa using hb
    have hN : Algebra.intNorm A B b ≠ 0 := by
      rwa [ne_eq, ← Ideal.span_singleton_eq_bot, ← Ideal.relNorm_singleton, Ideal.relNorm_eq_bot_iff]
    rw [← Algebra.algebraMap_intNorm (A := A), valuation_of_algebraMap,
      p.intValuation_eq_exp_neg_multiplicity hN, ← Ideal.relNorm_singleton,
      multiplicity_relNorm k hs hI, Nat.cast_sum, ← Finset.sum_neg_distrib, exp_sum]
    exact Finset.prod_congr rfl fun q _ => by
      rw [valuation_of_algebraMap, q.intValuation_eq_exp_neg_multiplicity hb]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) f
  have ha : a ≠ 0 := by rintro rfl; simp at hf
  simp only [div_eq_mul_inv, map_mul, Algebra.norm_inv, map_inv₀, key a ha,
    key b (nonZeroDivisors.ne_zero hb), Finset.prod_mul_distrib, Finset.prod_inv_distrib]

end ideals

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
  [IsScalarTower k F L] [Module.Finite F L]

variable (F) in
def below (W : Pl k L) : Pl k F :=
  ⟨W.1.comap (algebraMap F L),
    fun c => by rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact W.2.1 c,
    fun h => W.2.2 <| top_unique fun x _ =>
      mem_of_isIntegral (V := W.1) (A := F) (fun a => h.ge (ValuationSubring.mem_top a))
        (.of_finite F x)⟩

theorem mem_below (W : Pl k L) (x : F) : x ∈ (below F W).1 ↔ algebraMap F L x ∈ W.1 := .rfl

theorem mem_nonunits_below (W : Pl k L) (x : F) :
    x ∈ (below F W).1.nonunits ↔ algebraMap F L x ∈ W.1.nonunits := by
  simp only [ValuationSubring.mem_nonunits_iff_or, mem_below, map_inv₀, map_eq_zero]

section affine
variable (A : Type) {B : Type} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B]
  [Algebra k A] [Algebra k B] [Algebra A B] [Module.Finite A B] [Algebra A F] [IsFractionRing A F]
  [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A F L] [IsScalarTower A B L]
  [IsScalarTower k A F] [IsScalarTower k B L]

theorem below_place (q : HeightOneSpectrum B) : below F (place k L q) = place k F (q.under A) := by
  have h : ∀ a, algebraMap F L (algebraMap A F a) = algebraMap B L (algebraMap A B a) := fun a => by
    simp only [← IsScalarTower.algebraMap_apply]
  obtain ⟨p, hp⟩ := exists_place_eq (A := A) (below F (place k L q)) fun a => by
    rw [mem_below, h]; exact algebraMap_mem_place q _
  rw [← hp]
  congr 1
  ext a
  rw [← mem_nonunits_place (k := k) (F := F), hp, mem_nonunits_below, h, mem_nonunits_place]
  rfl

theorem mapDomain_below {p : HeightOneSpectrum A} {s : Finset (HeightOneSpectrum B)}
    (hs : ∀ q, q ∈ s ↔ q.under A = p) (E : Pl k L →₀ ℤ) :
    E.mapDomain (below F) (place k F p) = ∑ q ∈ s, E (place k L q) := by
  classical
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp [Finsupp.mapDomain_add, Finset.sum_add_distrib, hD, hE]
  | single W n =>
    by_cases h : ∃ q : HeightOneSpectrum B, place k L q = W
    · obtain ⟨q, rfl⟩ := h
      simp [Finsupp.single_apply, below_place A, place_injective.eq_iff, hs]
    · have hW : below F W ≠ place k F p := fun hW => h <| exists_place_eq W fun b =>
        mem_of_isIntegral (A := A) (fun a => by
          rw [IsScalarTower.algebraMap_apply A F L, ← mem_below, hW]
          exact algebraMap_mem_place p a) (IsIntegral.of_finite A b).algebraMap
      simp [hW, not_exists.mp h]

end affine

theorem divisor_norm [CharZero k] [IsAlgClosed k] (hF : Fn k F) {f : L} (hf : f ≠ 0)
    {E : Pl k L →₀ ℤ} (hE : ∀ W t, Un W t → W.1.valuation f = W.1.valuation t ^ E W) (V : Pl k F) :
    ∀ t, Un V t → V.1.valuation (Algebra.norm F f) = V.1.valuation t ^ E.mapDomain (below F) V := by
  obtain ⟨A, _, _, _, _, _, _, _, p, rfl⟩ := exists_affine hF V
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := .of_algebraMap_eq' rfl
  have : IsScalarTower k A L := .to₁₂₄ k A F L
  have : FaithfulSMul A L := .trans A F L
  have := integralClosure.isDedekindDomain A F L
  have := IsIntegralClosure.isFractionRing_of_finite_extension A F L (integralClosure A L)
  have := IsIntegralClosure.finite A F L (integralClosure A L)
  have hfin : {q : HeightOneSpectrum (integralClosure A L) | q.under A = p}.Finite :=
    (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := integralClosure A L) p.ne_bot)).subset
      (by rintro q rfl; exact Ideal.dvd_iff_le.mpr Ideal.map_comap_le)
  obtain ⟨s, hs⟩ := hfin.exists_finset
  rw [order_place_iff, valuation_norm k hs hf, mapDomain_below A hs, ← Finset.sum_neg_distrib,
    exp_sum]
  exact Finset.prod_congr rfl fun q _ => (order_place_iff q f _).mp (hE _)

end NormDivisor

open NormDivisor in
theorem pushForward : PushForward := by
  intro k F L _ _ _ _ _ _ _ hF hL e
  let : Algebra F L := e.toRingHom.toAlgebra
  have : IsScalarTower k F L := .of_algHom e
  have : Algebra.IsAlgebraic F L := isAlgebraic_of_trdeg hF.2 hL
  have := finite_of_isAlgebraic F hL
  refine ⟨below F, fun _ => rfl, fun E hE => ?_⟩
  rw [QuotientAddGroup.eq_zero_iff] at hE ⊢
  rw [← Finsupp.mapDomain.addMonoidHom_apply, ← AddSubgroup.mem_comap]
  refine (AddSubgroup.closure_le _).mpr ?_ hE
  rintro D ⟨f, hf, hD⟩
  exact AddSubgroup.subset_closure
    ⟨Algebra.norm F f, Algebra.norm_ne_zero_iff.mpr hf, divisor_norm hF hf hD⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
