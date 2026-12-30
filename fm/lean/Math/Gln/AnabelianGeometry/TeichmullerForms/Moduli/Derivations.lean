import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SeriesBasic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slice

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity WithZero
open scoped Pointwise

variable {k K F E : Type} [Field k] [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]

theorem exists_derivation_extension [CharZero F] {A : Type} [CommRing A] {η : A →+* F} (hη : Function.Injective η)
    (δ : A →+ F) (hδ : ∀ a b, δ (a * b) = δ a * η b + η a * δ b) : ∃ D : Derivation ℤ F F, ∀ a, D (η a) = δ a := by
  algebraize [η]
  have := hη.isDomain
  have := (faithfulSMul_iff_algebraMap_injective A F).2 hη
  have : Algebra.FormallySmooth A F := by
    let _ := FractionRing.liftAlgebra A F
    have := (algebraMap (FractionRing A) F).charZero
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (FractionRing A) F
    have := hs.isAlgebraic_field
    have := Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
    have : Algebra.FormallySmooth A (FractionRing A) := .of_isLocalization (nonZeroDivisors A)
    exact .comp A (FractionRing A) F
  obtain ⟨ρ, hρ⟩ := (KaehlerDifferential.mapBaseChange ℤ A F).exists_leftInverse_of_injective <| by
    rw [(Algebra.H1Cotangent.exact_δ_mapBaseChange ℤ A F).linearMap_ker_eq, LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  let d : Derivation ℤ A F := .mk' δ.toIntLinearMap fun a b => by
    simp [hδ, Algebra.smul_def, RingHom.algebraMap_toAlgebra, add_comm, mul_comm (δ _)]
  refine ⟨(d.liftKaehlerDifferential.liftBaseChange F ∘ₗ ρ).compDer (KaehlerDifferential.D ℤ F), fun a => ?_⟩
  have : ρ (.D ℤ F (algebraMap A F a)) = 1 ⊗ₜ .D ℤ A a := by simpa using congr($hρ (1 ⊗ₜ .D ℤ A a))
  change d.liftKaehlerDifferential.liftBaseChange F (ρ (.D ℤ F (algebraMap A F a))) = d a
  simp [this]

theorem exists_derivation_over [CharZero F] {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {η : A →+* F}
    (hη : Function.Injective η) (δ : Derivation R A A) : ∃ D : Derivation ℤ F F, ∀ a, D (η a) = η (δ a) :=
  exists_derivation_extension hη (η.toAddMonoidHom.comp δ.toLinearMap.toAddMonoidHom) fun a b => by
    simp [add_comm, mul_comm]

theorem exists_derivation_eq_one [CharZero F] {x : F} (hx : Transcendental K x) : ∃ D : Derivation K F F, D x = 1 := by
  obtain ⟨D, hD⟩ := exists_derivation_over (η := (Polynomial.aeval (R := K) x).toRingHom)
    (transcendental_iff_injective.1 hx) Polynomial.derivative'
  have hK (c : K) : D (algebraMap K F c) = 0 := by simpa using hD (.C c)
  exact ⟨.mk' ⟨⟨D, D.map_add⟩, by simp [Algebra.smul_def, hK]⟩ D.leibniz, by simpa using hD .X⟩

theorem exists_derivation_apply_eq [CharZero K] {R : Type} [CommRing R] [Algebra R K] (δ : Derivation R K K) {x : F}
    (hx : Transcendental K x) (y : F) :
    ∃ D : Derivation ℤ F F, (∀ c, D (algebraMap K F c) = algebraMap K F (δ c)) ∧ D x = y := by
  have := Algebra.charZero_of_charZero K F
  obtain ⟨D, hD⟩ := exists_derivation_over (algebraMap K F).injective δ
  obtain ⟨d, hd⟩ := exists_derivation_eq_one hx
  exact ⟨D + (y - D x) • d.restrictScalars ℤ, by simp [hD], by simp [hd]⟩

theorem exists_derivation_restriction (φ : F →+* E) (D : Derivation ℤ E E) (h : ∀ f, D (φ f) ∈ Set.range φ) :
    ∃ δ : Derivation ℤ F F, ∀ f, D (φ f) = φ (δ f) := by
  choose δ hδ using h
  exact ⟨.mk' (AddMonoidHom.mk' δ fun a b => φ.injective (by simp [hδ])).toIntLinearMap
    fun a b => φ.injective (by simp [hδ]), fun f => (hδ f).symm⟩

theorem derivation_sub_eq [CharZero K] [IsFunctionField K F] {L : Type} [CommRing L] (φ : F →+* L)
    (D : Derivation ℤ F F) (δ : L →+ L) (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hφ : ∀ c, δ (φ (algebraMap K F c)) = φ (D (algebraMap K F c))) {x : F} (hx : Transcendental K x) (f : F) :
    φ (D f) - δ (φ f) = φ (derivative K x f) * (φ (D x) - δ (φ x)) := by
  algebraize [φ, φ.comp (algebraMap K F)]
  refine derivation_apply (M := L) (.mk' ⟨⟨fun f => φ (D f) - δ (φ f), fun a b => ?_⟩, fun a b => ?_⟩ fun a b => ?_) hx f
  all_goals
    simp [Algebra.smul_def, hδ, hφ, RingHom.algebraMap_toAlgebra]
    ring

variable (K) in
def KeepsPlaces (D : Derivation ℤ F F) : Prop := ∀ v : Place K F, ∀ f ∈ v.ring, D f ∈ v.ring

theorem KeepsPlaces.exists_conjugate {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] {D : Derivation ℤ F' F'}
    (h : KeepsPlaces K' D) (σ : K ≃+* K') (ε : F ≃+* F') (hε : ∀ c, ε (algebraMap K F c) = algebraMap K' F' (σ c)) :
    ∃ D' : Derivation ℤ F F, KeepsPlaces K D' ∧ ∀ f, D (ε f) = ε (D' f) := by
  obtain ⟨D', hD' : ∀ f, D (ε f) = ε (D' f)⟩ := exists_derivation_restriction (ε : F →+* F') D fun _ => ε.surjective _
  refine ⟨D', fun v f hf => ?_, hD'⟩
  have := h ⟨v.ring.comap ε.symm, fun e => v.ne_top (top_unique fun f _ => by simpa using e.ge (ValuationSubring.mem_top (ε f))),
    σ.surjective.forall.2 fun c => by simpa [← hε] using v.algebraMap_mem c⟩ (ε f) (by simpa)
  simpa [hD'] using this

theorem IsGeneric.of_ringEquiv {k' K' F' : Type} [Field k'] [Field K'] [Field F'] [Algebra k K] [Algebra k' K']
    [Algebra K' F'] {g : ℕ} (h : IsGeneric k K F g) (τ : k ≃+* k') (σ : K ≃+* K') (ε : F ≃+* F')
    (hσ : ∀ c, σ (algebraMap k K c) = algebraMap k' K' (τ c))
    (hε : ∀ c, ε (algebraMap K F c) = algebraMap K' F' (σ c)) : IsGeneric k' K' F' g := by
  refine ⟨.trans (le_antisymm ?_ ?_) h.trdeg, fun D hk hD => σ.surjective.forall.2 fun a => ?_⟩
  · refine ciSup_le' fun s => (s.2.ringHom_of_comp_eq τ.symm σ.symm τ.symm.surjective σ.symm.injective ?_).cardinalMk_le_trdeg
    ext c
    simp [σ.eq_symm_apply, hσ]
  · exact ciSup_le' fun s =>
      (s.2.ringHom_of_comp_eq τ σ τ.surjective σ.injective (RingHom.ext hσ).symm).cardinalMk_le_trdeg
  · obtain ⟨D', hD', e⟩ := KeepsPlaces.exists_conjugate hD σ ε hε
    rw [← hε, e, h.derivation D' (fun c => ε.injective (by rw [← e, hε, hσ, hk, map_zero])) hD', map_zero]

variable [IsAlgClosed K] {D : Derivation ℤ F F}

theorem KeepsPlaces.exists_restriction (h : KeepsPlaces K D) :
    ∃ δ : Derivation ℤ K K, ∀ c, D (algebraMap K F c) = algebraMap K F (δ c) :=
  exists_derivation_restriction _ D fun c => by_contra fun hc =>
    let ⟨v, hv⟩ := Place.exists_notMem (transcendental_iff_notMem_range.2 hc)
    hv (h v _ (v.algebraMap_mem c))

variable [CharZero K] [IsFunctionField K F] [IsFunctionField K E] {v : Place K F} {t f : F}

def IsHorizontal (D : Derivation ℤ F F) (v : Place K F) : Prop := ∀ f, v.valuation (D f) ≤ v.valuation f

omit [IsAlgClosed K] [CharZero K] in
theorem IsHorizontal.mem_ring (h : IsHorizontal D v) (hf : f ∈ v.ring) : D f ∈ v.ring :=
  v.valuation_le_one_iff.1 ((h f).trans (v.valuation_le_one_iff.2 hf))

private theorem valuation_derivative_eq (ht : v.ord t = 1) (hf : v.ord f ≠ 0) :
    v.valuation (derivative K t f) = exp 1 * v.valuation f := by
  rw [v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero hf), v.valuation_eq_exp, v.ord_derivative ht hf, ← exp_add,
    neg_sub, sub_eq_add_neg]
  exact (derivative_ne_zero_iff (v.transcendental_of_ord_ne_zero (by simp [ht]))).2 (v.transcendental_of_ord_ne_zero hf)

private theorem valuation_derivative_le (ht : v.ord t = 1) (f : F) :
    v.valuation (derivative K t f) ≤ exp 1 * v.valuation f := by
  obtain hf | hf := ne_or_eq (v.ord f) 0
  · exact (valuation_derivative_eq ht hf).le
  obtain rfl | h₀ := eq_or_ne f 0
  · simp
  rw [v.valuation_eq_exp h₀, hf, ← exp_add]
  exact (v.valuation_le_one_iff.2 (v.derivative_mem ht (v.ord_nonneg_iff.1 hf.ge))).trans (exp_le_exp.2 zero_le_one)

section
variable {R : Type} [CommRing R] [Algebra R K] {δ : Derivation R K K}
  (hD : ∀ c, D (algebraMap K F c) = algebraMap K F (δ c))
include hD

theorem valuation_derivation_sub_le (ht : v.ord t = 1) (f : F) :
    v.valuation (D f - D t * derivative K t f) ≤ v.valuation f := by
  obtain ⟨φ, hK, hφ, order⟩ := v.exists_expansion ht
  let d := δ.toLinearMap.toAddMonoidHom
  let Δ : LaurentSeries K →+ LaurentSeries K := .mk' (·.map d) fun _ _ => HahnSeries.map_add d
  have coeff (a j) : (Δ a).coeff j = δ (a.coeff j) := rfl
  have single (j c) : Δ (.single j c) = .single j (δ c) := by ext; simp [coeff, HahnSeries.coeff_single, apply_ite δ]
  have chain := derivation_sub_eq φ D Δ (fun a b => congrArg (Series.sheet (G := Unit) (n := 1) default)
      (Series.mapCoeff_mul (.id K) d (by simp [d, add_comm, mul_comm]) (Series.mk fun _ => a) (Series.mk fun _ => b)))
    (fun c => by simp [hD, hK, single]) (v.transcendental_of_ord_ne_zero (f := t) (by simp [ht])) f
  rw [hφ, single, δ.map_one_eq_zero, map_zero] at chain
  have key : φ (D f - D t * derivative K t f) = Δ (φ f) := by
    rw [map_sub, map_mul]
    linear_combination chain
  by_cases h₀ : D f - D t * derivative K t f = 0
  · simp [h₀]
  rw [v.valuation_eq_exp h₀, v.valuation_eq_exp (by rintro rfl; simp at h₀), exp_le_exp, neg_le_neg_iff, ← order,
    ← order, HahnSeries.le_order_iff_forall ((map_ne_zero φ).2 h₀)]
  intro j hj
  rw [key, coeff, HahnSeries.coeff_eq_zero_of_lt_order hj, map_zero]

theorem derivation_mem_of_uniformizer (ht : v.ord t = 1) (h : D t ∈ v.ring) (hf : f ∈ v.ring) : D f ∈ v.ring := by
  simpa using add_mem (v.valuation_le_one_iff.1 <| (valuation_derivation_sub_le hD ht f).trans
    (v.valuation_le_one_iff.2 hf)) (mul_mem h (v.derivative_mem ht hf))

theorem isHorizontal_of_valuation_le (hf : v.ord f ≠ 0) (h : v.valuation (D f) ≤ v.valuation f) : IsHorizontal D v := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have small := v.valuation.map_sub_le h (valuation_derivation_sub_le hD ht f)
  rw [sub_sub_cancel, map_mul, valuation_derivative_eq ht hf, ← mul_assoc,
    mul_le_iff_le_one_left (v.valuation.pos_iff.2 (v.ne_zero_of_ord_ne_zero hf))] at small
  intro u
  rw [← sub_add_cancel (D u) (D t * derivative K t u)]
  refine v.valuation.map_add_le (valuation_derivation_sub_le hD ht u) ?_
  grw [map_mul, valuation_derivative_le ht u, ← mul_assoc, small, one_mul]

end

theorem KeepsPlaces.valuation_le (h : KeepsPlaces K D) (v : Place K F) (f : F) :
    v.valuation (D f) ≤ exp 1 * v.valuation f := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  obtain ⟨δ, hD⟩ := h.exists_restriction
  rw [← sub_add_cancel (D f) (D t * derivative K t f)]
  refine v.valuation.map_add_le ((valuation_derivation_sub_le hD ht f).trans
    (le_mul_of_one_le_left' (exp_le_exp.2 zero_le_one))) ?_
  grw [map_mul, valuation_derivative_le ht f, v.valuation_le_one_iff.2 (h v t (v.ord_nonneg_iff.1 (by simp [ht]))),
    one_mul]

theorem KeepsPlaces.ord_apply (h : KeepsPlaces K D) (hv : ¬IsHorizontal D v) (hf : v.ord f ≠ 0) :
    v.ord (D f) = v.ord f - 1 := by
  obtain ⟨δ, hD⟩ := h.exists_restriction
  have h₁ := mt (isHorizontal_of_valuation_le hD hf) hv
  have h₂ := h.valuation_le v f
  simp only [v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero hf), ← exp_add, exp_le_exp,
    v.valuation_eq_exp (f := D f) fun e => h₁ (by simp [e])] at h₁ h₂
  omega

theorem isGeneric_iff_of_free [Algebra k K] [Algebra F E] [IsScalarTower K F E] (G : Type) [Group G]
    [MulSemiringAction G E] [IsGaloisGroup G F E] (h : ∀ (v : Place K E) (γ : G), γ • v.ring = v.ring → γ = 1) {g : ℕ} :
    IsGeneric k K E g ↔ IsGeneric k K F g := by
  have := Algebra.charZero_of_charZero K E
  have := Algebra.charZero_of_charZero K F
  refine ⟨fun H => ⟨H.trdeg, fun D hk hD a => ?_⟩, fun H => ⟨H.trdeg, fun D hk hD a => ?_⟩⟩ <;>
    obtain ⟨δ, hδ⟩ := KeepsPlaces.exists_restriction hD
  · obtain ⟨D', hD'⟩ := exists_derivation_over (algebraMap F E).injective D
    have hδ' (c) : D' (algebraMap K E c) = algebraMap K E (δ c) := by
      simp only [IsScalarTower.algebraMap_apply K F E, hD', hδ]
    suffices KeepsPlaces K D' by simpa [hδ, hδ'] using H.derivation D' (by simpa [hδ, hδ'] using hk) this a
    intro w f
    let v := w.comap (IsScalarTower.toAlgHom K F E)
    obtain ⟨t, ht⟩ := v.exists_ord_eq_one
    refine derivation_mem_of_uniformizer hδ' ?_ ((hD' t).symm ▸ hD v t (v.ord_nonneg_iff.1 (by simp [ht])) :
      D' (algebraMap F E t) ∈ w.ring)
    rw [w.ord_algebraMap_eq_mul, ht, ramificationIndex_eq_card_stabilizer G,
      Subgroup.card_eq_one.2 ((Subgroup.eq_bot_iff_forall _).2 (h w))]
    rfl
  · have := IsFunctionField.finiteDimensional K F E
    have := IsGaloisGroup.finite G F E
    have := IsGaloisGroup.isGalois G F E
    obtain ⟨D', hD'⟩ : ∃ D' : Derivation ℤ F F, ∀ f, D' f = Algebra.trace F E (D (algebraMap F E f)) :=
      ⟨(Algebra.trace F E).compDer (D.compAlgebraMap F), fun _ => rfl⟩
    have zero (c) : D' (algebraMap K F c) = 0 ↔ D (algebraMap K E c) = 0 := by
      rw [hD', ← IsScalarTower.algebraMap_apply, hδ, IsScalarTower.algebraMap_apply K F E, Algebra.trace_algebraMap]
      simp [Module.finrank_pos.ne']
    refine (zero a).1 (H.derivation D' (fun c => (zero _).2 (hk c)) (fun v f hf => ?_) a)
    obtain ⟨w, rfl⟩ := Place.comap_surjective (IsScalarTower.toAlgHom K F E) v
    change algebraMap F E _ ∈ w.ring at hf ⊢
    rw [hD', trace_eq_sum_automorphisms]
    exact sum_mem fun σ _ => hD (w.comap (σ.toAlgHom.restrictScalars K)) _ (show σ _ ∈ w.ring by rwa [σ.commutes])

end MainClauses.AnabelianReciprocity.Forms.Moduli
