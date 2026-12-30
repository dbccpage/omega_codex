import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField TensorProduct

section centre
variable {B L : Type} [CommRing B] [Field L] [Algebra B L]

def centreIdeal (w : ValuationSubring L) (hB : ∀ b : B, algebraMap B L b ∈ w) : Ideal B :=
  (IsLocalRing.maximalIdeal w).comap ((algebraMap B L).codRestrict w hB)

instance instIsPrimeCentreIdeal (w : ValuationSubring L) (hB : ∀ b : B, algebraMap B L b ∈ w) : (centreIdeal w hB).IsPrime := Ideal.comap_isPrime _ _

theorem mem_centre {w : ValuationSubring L} {hB : ∀ b : B, algebraMap B L b ∈ w} {b : B} :
    b ∈ centreIdeal w hB ↔ w.valuation (algebraMap B L b) < 1 :=
  (w.valuation_lt_one_iff ⟨_, hB b⟩)

theorem notMem_centre {w : ValuationSubring L} {hB : ∀ b : B, algebraMap B L b ∈ w} {b : B} :
    b ∉ centreIdeal w hB ↔ w.valuation (algebraMap B L b) = 1 := by
  rw [mem_centre, not_lt]
  exact ⟨fun h => le_antisymm ((w.valuation_le_one_iff _).2 (hB b)) h, fun h => h.ge⟩

theorem exists_centre_eq [IsDomain B] [FaithfulSMul B L] (q : Ideal B) [q.IsPrime] :
    ∃ (w : ValuationSubring L) (hB : ∀ b : B, algebraMap B L b ∈ w), centreIdeal w hB = q := by
  have hu : ∀ y : q.primeCompl, IsUnit (algebraMap B L y) := fun y => by
    refine IsUnit.mk0 _ fun h => y.2 ?_
    rw [(FaithfulSMul.algebraMap_eq_zero_iff B L).1 h]
    exact q.zero_mem
  obtain ⟨w, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime q) hu)
  have hB : ∀ b : B, algebraMap B L b ∈ w := fun b => by simpa using h (algebraMap B _ b)
  refine ⟨w, hB, ?_⟩
  ext b
  have e : ((algebraMap B L).codRestrict w hB) b =
      (IsLocalization.lift (S := Localization.AtPrime q) hu).codRestrict w.toSubring h (algebraMap B _ b) := Subtype.ext (by simp)
  rw [centreIdeal, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, e,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q b, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff _ _)

theorem mem_iff_centre [IsDedekindDomain B] [IsFractionRing B L] {w : ValuationSubring L} (hB : ∀ b : B, algebraMap B L b ∈ w)
    (x : L) : x ∈ w ↔ ∃ c s : B, s ∉ centreIdeal w hB ∧ x * algebraMap B L s = algebraMap B L c := by
  constructor
  · intro hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hb' : algebraMap B L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    by_cases h0 : centreIdeal w hB = ⊥
    · exact ⟨a, b, by rw [h0]; exact nonZeroDivisors.ne_zero hb, div_mul_cancel₀ _ hb'⟩
    have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B h0 (Localization.AtPrime (centreIdeal w hB))
    have inj := IsLocalization.injective (Localization.AtPrime (centreIdeal w hB)) (centreIdeal w hB).primeCompl_le_nonZeroDivisors
    obtain ⟨z, hz⟩ := ValuationRing.cond (algebraMap B (Localization.AtPrime (centreIdeal w hB)) a) (algebraMap B _ b)
    obtain ⟨⟨c, s⟩, hs⟩ := IsLocalization.surj (centreIdeal w hB).primeCompl z
    rcases hz with hz | hz
    · have e : a * c = b * s := inj (by rw [map_mul, map_mul, ← hs, ← hz, mul_assoc])
      have e' : algebraMap B L a / algebraMap B L b * algebraMap B L c = algebraMap B L s := by
        rw [div_mul_eq_mul_div, ← map_mul, e, map_mul, mul_div_cancel_left₀ _ hb']
      refine ⟨s, c, fun hc => s.2 (mem_centre.2 ?_), e'⟩
      rw [← e', map_mul]
      exact (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 hx)).trans_lt (mem_centre.1 hc)
    · have e : b * c = a * s := inj (by rw [map_mul, map_mul, ← hs, ← hz, mul_assoc])
      exact ⟨c, s, s.2, by rw [div_mul_eq_mul_div, ← map_mul, ← e, map_mul, mul_div_cancel_left₀ _ hb']⟩
  · rintro ⟨c, s, hs, e⟩
    have := congrArg w.valuation e
    rw [map_mul, notMem_centre.1 hs, mul_one] at this
    rw [← w.valuation_le_one_iff, this, w.valuation_le_one_iff]
    exact hB c

theorem isLocalization_centre [IsDedekindDomain B] [IsFractionRing B L] {w : ValuationSubring L}
    (hB : ∀ b : B, algebraMap B L b ∈ w) :
    letI := ((algebraMap B L).codRestrict w hB).toAlgebra
    IsLocalization.AtPrime w (centreIdeal w hB) := by
  let := ((algebraMap B L).codRestrict w hB).toAlgebra
  refine (isLocalization_iff _ _).2 ⟨fun y => IsLocalRing.notMem_maximalIdeal.1 y.2, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · obtain ⟨c, s, hs, e⟩ := (mem_iff_centre hB z).1 z.2
    exact ⟨⟨c, s, hs⟩, Subtype.ext e⟩
  · rw [IsFractionRing.injective B L (congrArg Subtype.val h)]

theorem mem_of_isIntegral {A : Type} [CommRing A] [Algebra A L] {w : ValuationSubring L} (hA : ∀ a : A, algebraMap A L a ∈ w)
    {x : L} (hx : IsIntegral A x) : x ∈ w := by
  let := ((algebraMap A L).codRestrict w hA).toAlgebra
  have : IsScalarTower A w L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hx.tower_top (A := w))
  exact y.2
end centre

variable (k : Type) {F E M A : Type} [Field k] [CharZero k] [Field F] [Field E] [Field M]
  [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra A F] [IsFractionRing A F]

include k in
theorem isUnramifiedAt_centre_galois [Algebra F M] [FiniteDimensional F M] [IsGalois F M] [Algebra A M] [IsScalarTower A F M]
    {C : Type} [CommRing C] [Algebra A C] [Algebra C M] [IsScalarTower A C M] [IsIntegralClosure C A M]
    (w : ValuationSubring M) (hC : ∀ c : C, algebraMap C M c ∈ w) (h : ∀ σ : M ≃ₐ[F] M, Inertial w σ → σ = 1) :
    Algebra.IsUnramifiedAt A (centreIdeal w hC) := by
  have : IsDomain C := (IsIntegralClosure.algebraMap_injective C A M).isDomain _
  have := IsIntegralClosure.isDedekindDomain A F M C
  have := IsIntegralClosure.isFractionRing_of_finite_extension A F M C
  have := IsIntegralClosure.finite A F M C
  have : FaithfulSMul A M := .trans A F M
  have : FaithfulSMul A C := .tower_bot A C M
  let := IsIntegralClosure.MulSemiringAction A F M C
  have := IsGaloisGroup.of_isFractionRing (M ≃ₐ[F] M) A C F M
  have : CharZero ((centreIdeal w hC).under A).ResidueField := 
    (RingHom.charZero_iff ((algebraMap A _).comp (algebraMap k A)).injective).1 inferInstance
  rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdxIn_eq_ramificationIdx ((centreIdeal w hC).under A) _ (M ≃ₐ[F] M),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := M ≃ₐ[F] M) _ (centreIdeal w hC), Subgroup.card_eq_one, eq_bot_iff]
  have hs : ∀ (σ : M ≃ₐ[F] M) (c : C), algebraMap C M (σ • c) = σ (algebraMap C M c) := fun σ c =>
    algebraMap_galRestrictHom_apply A F M C σ c
  have key : ∀ σ ∈ (centreIdeal w hC).inertia (M ≃ₐ[F] M), ∀ x ∈ w, σ x ∈ w ∧ σ x - x ∈ w.nonunits := by
    intro σ hσ x hx
    obtain ⟨c, s, hs', e⟩ := (mem_iff_centre hC x).1 hx
    have h1 : σ • s ∉ centreIdeal w hC := fun h => hs' (by simpa using (centreIdeal w hC).sub_mem h (hσ s))
    have e' : σ x * algebraMap C M (σ • s) = algebraMap C M (σ • c) := by rw [hs, hs, ← map_mul, e]
    refine ⟨(mem_iff_centre hC _).2 ⟨_, _, h1, e'⟩, ?_⟩
    have h2 : (σ • c - c) * s - c * (σ • s - s) ∈ centreIdeal w hC :=
      sub_mem (Ideal.mul_mem_right _ _ (hσ c)) (Ideal.mul_mem_left _ _ (hσ s))
    have h3 : algebraMap C M ((σ • c - c) * s - c * (σ • s - s)) = (σ x - x) * algebraMap C M (σ • s) * algebraMap C M s := by
      simp only [map_sub, map_mul, ← e, ← e']
      ring
    rw [mem_centre, h3, map_mul, map_mul, notMem_centre.1 h1, notMem_centre.1 hs', mul_one, mul_one] at h2
    exact h2
  intro σ hσ
  refine h σ ⟨fun x => ⟨fun hx => ?_, fun hx => (key σ hσ x hx).1⟩, fun x hx => (key σ hσ x hx).2⟩
  simpa using (key σ⁻¹ (inv_mem hσ) _ hx).1

include k in
theorem isUnramifiedAt_centre [Algebra F M] [FiniteDimensional F M] [IsGalois F M] [Algebra F E] [Algebra E M]
    [IsScalarTower F E M] [Algebra A E] [IsScalarTower A F E]
    {B : Type} [CommRing B] [Algebra A B] [Algebra B E] [IsScalarTower A B E] [IsIntegralClosure B A E]
    (w : ValuationSubring E) (hB : ∀ b : B, algebraMap B E b ∈ w)
    (h : ∀ (W : ValuationSubring M), W.comap (algebraMap E M) = w → ∀ σ : M ≃ₐ[F] M, Inertial W σ → σ = 1) :
    Algebra.IsUnramifiedAt A (centreIdeal w hB) := by
  obtain ⟨W, rfl⟩ := exists_comap_eq (E := M) w
  let : Algebra A M := ((algebraMap F M).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A E M := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A F E, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional F E := .left F E M
  have : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E M
  have : IsDomain B := (IsIntegralClosure.algebraMap_injective B A E).isDomain _
  have := IsIntegralClosure.isDedekindDomain A F E B
  have := IsIntegralClosure.finite A F E B
  have := IsIntegralClosure.finite A F M (integralClosure A M)
  have hA : ∀ a : A, algebraMap A M a ∈ W := fun a => by
    rw [IsScalarTower.algebraMap_apply A E M, IsScalarTower.algebraMap_apply A B E]
    exact hB _
  have hC : ∀ c : integralClosure A M, algebraMap _ M c ∈ W := fun c => mem_of_isIntegral hA c.2
  have := isUnramifiedAt_centre_galois (A := A) k W hC (h W rfl)
  let φ : B →ₐ[A] integralClosure A M := ((IsScalarTower.toAlgHom A E M).comp (IsScalarTower.toAlgHom A B E)).codRestrict _
    fun b => ((Algebra.IsIntegral.isIntegral (R := A) b).map _)
  let := φ.toAlgebra
  have : IsScalarTower A B (integralClosure A M) := .of_algHom φ
  have : FaithfulSMul B (integralClosure A M) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b e =>
    IsIntegralClosure.algebraMap_injective B A E ((algebraMap E M).injective (congrArg Subtype.val e))
  have : (centreIdeal W hC).LiesOver (centreIdeal _ hB) := ⟨by
    ext b
    rw [Ideal.under_def, Ideal.mem_comap, mem_centre, mem_centre, ← ValuationSubring.mem_nonunits_iff,
      ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
    change _ ↔ algebraMap E M (algebraMap B E b) = 0 ∨ (algebraMap E M (algebraMap B E b))⁻¹ ∉ W
    simp⟩
  exact Algebra.IsUnramifiedAt.of_liesOver A (centreIdeal _ hB) (centreIdeal W hC)

theorem algHom_ext_of_unramified {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [IsDomain T] [IsLocalRing T] (f g : S →ₐ[R] T)
    (h : ∀ s, f s - g s ∈ IsLocalRing.maximalIdeal T) : f = g := by
  obtain ⟨t, h1, h2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := S)).1 inferInstance
  have h3 : ∀ t : S ⊗[R] S, Algebra.TensorProduct.productMap f g t - g (Algebra.TensorProduct.lmul' R t) ∈
      IsLocalRing.maximalIdeal T := fun t => by
    induction t with
    | tmul a b => simpa [← sub_mul] using Ideal.mul_mem_right _ _ (h a)
    | add a b ha hb => simpa [add_sub_add_comm] using add_mem ha hb
  have h4 : Algebra.TensorProduct.productMap f g t ≠ 0 := fun e => by simpa [e, h2] using h3 t
  ext s
  have := congrArg (Algebra.TensorProduct.productMap f g) (h1 s)
  simp only [map_mul, map_sub, map_zero, mul_eq_zero, h4, or_false, sub_eq_zero] at this
  simpa using this.symm

end SectionsAndComplements.FunctionField₂
