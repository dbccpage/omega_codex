import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PlacesAndPoints
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.TraceDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.DerivationsRankOne
import Gln.AnabelianGeometry.Foundations.FreeProPGroup.IntegralExtensionHomomorphism
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.DeterminedByCentre
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.Integrality
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.BlockDiagonalRoots
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.PurityGeneralLinear.CentredValuation
open HE FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution FunctionFieldLanglands.FrobeniusPower
variable {ka kb K A : Type} [Field ka] [Field kb] [Field K] [Algebra ka K] [Algebra ka kb] [CommRing A] [IsDomain A] [Algebra ka A] [Algebra A K] [IsScalarTower ka A K] [IsFractionRing A K]
theorem cont {L A H : Type} [Field L] [Field A] [Algebra L A] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (π : H →* (A ≃ₐ[L] A))
    (hop : ∀ x, IsOpen {h | π h x = x}) : Continuous π := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff L A U).1 hU
  let b := Module.finBasis L E
  have : (⋂ i, {h | π h (b i) = b i}) ∈ nhds (1 : H) :=
    (isOpen_iInter_of_finite fun i => hop _).mem_nhds (by simp)
  refine Filter.mem_map.2 (Filter.mem_of_superset this fun h hh => hEU ?_)
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hh
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this, map_sum]
  simp [hh]
theorem exists_pow_mul_eq_algebraMap_of_isIntegral {a : A} (h : Nice ka A a) (k : FractionRing A) (hk : IsIntegral A k) : ∃ m r, algebraMap A _ a ^ m * k = algebraMap A _ r := by
  have := h.2.2
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors h.1
  have := IsLocalization.isDomain_localization hle
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away a) (FractionRing A) _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away a) (FractionRing A) _ _ hle
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers a) (Localization.Away a) (FractionRing A)
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Localization.Away a) hk.tower_top
  obtain ⟨m, s, e⟩ := IsLocalization.Away.surj a r
  refine ⟨m, s, ?_⟩
  have := congrArg (algebraMap _ (FractionRing A)) e
  simpa [← IsScalarTower.algebraMap_apply, mul_comm] using this
theorem per [Finite ka] {c : kb} (hc : IsIntegral ka c) : ∃ M, 1 ≤ M ∧ c ^ Nat.card ka ^ M = c := by
  let M := IntermediateField.adjoin ka {c}
  have : FiniteDimensional ka M := IntermediateField.adjoin.finiteDimensional hc
  have : Finite M := Module.finite_of_finite ka
  have := Fintype.ofFinite M
  refine ⟨Module.finrank ka M, Module.finrank_pos, ?_⟩
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card]
  exact congrArg (fun y : M => y.1) (FiniteField.pow_card ⟨c, IntermediateField.mem_adjoin_simple_self ka c⟩)
variable (A) in
theorem tr (hK : B.IsFunField ka K) : ∃ t : A, Transcendental ka (algebraMap A K t) := by
  by_contra! h
  obtain ⟨x, hx, -⟩ := hK.2.1
  obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  exact hx (by rw [div_eq_mul_inv]; exact (not_not.1 (h b)).mul (not_not.1 (h c)).inv)
open scoped algebraAdjoinAdjoin in
theorem alg (hK : B.IsFunField ka K) {x : K} (hx : Transcendental ka x) : Algebra.IsAlgebraic ka⟮x⟯ K := by
  have hx' : AlgebraicIndependent ka (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.2 hx
  have := (hx'.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [DerivationTranscendenceDegreeOne.trdeg_one hK])).isAlgebraic_field
  rwa [Set.range_const] at this
theorem den {a : A} (h : Nice ka A a) (k : K) (hk : IsIntegral A k) : ∃ m r, algebraMap A K a ^ m * k = algebraMap A _ r := by
  let e := FractionRing.algEquiv A K
  obtain ⟨m, r, H⟩ := exists_pow_mul_eq_algebraMap_of_isIntegral h (e.symm k) (hk.map e.symm)
  exact ⟨m, r, by simpa using congrArg e H⟩
theorem valuationSubring_eq_localization_at_centre (hK : B.IsFunField ka K) {a : A} (h : Nice ka A a) {V : ValuationSubring K} (hV : ∀ x, algebraMap A K x ∈ V) (ha : V.valuation (algebraMap A K a) = 1)
    {x : K} (hx : x ∈ V) : ∃ b c : A, V.valuation (algebraMap A K c) = 1 ∧ algebraMap A K c * x = algebraMap A K b := by
  obtain ⟨t, ht⟩ := tr A hK
  have := alg hK ht
  have m : ∀ p : ka[X], aeval (algebraMap A K t) p ∈ integralClosure A K := fun p => by
    rw [aeval_algebraMap_apply]; exact isIntegral_algebraMap
  have le : ∀ p : ka[X], V.valuation (aeval (algebraMap A K t) p) ≤ 1 := fun p => by
    rw [aeval_algebraMap_apply, V.valuation_le_one_iff]; exact hV _
  obtain ⟨c, c1, c2, c3⟩ := loc (K := ka⟮algebraMap A K t⟯) (integralClosure A K).toSubring (fun y hy => isIntegral_trans (A := integralClosure A K) y hy) V
    (fun b hb => ValConjDet.mem_of_int _ V le_rfl (IsIntegral.map_of_comp_eq ((algebraMap A K).codRestrict V.toSubring hV) (RingHom.id K) rfl hb))
    (fun y hy => by
      obtain ⟨y, hy'⟩ := y
      obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hy'
      change aeval _ r / aeval _ s ∈ V at hy
      change ∃ c ∈ _, _ ∧ c * (aeval (algebraMap A K t) r / aeval (algebraMap A K t) s) ∈ _
      by_cases s0 : aeval (algebraMap A K t) s = 0
      · exact ⟨1, one_mem _, by simp, by simp [s0]⟩
      obtain ⟨r', s', e1, e2, e3⟩ := extract_gcd r s
      obtain ⟨u, w, e4⟩ := (gcd_isUnit_iff _ _).1 e3
      generalize gcd r s = d at e1 e2
      subst e1 e2
      rw [map_mul] at s0
      rw [map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul s0)] at hy ⊢
      have e5 := mul_div_cancel₀ (aeval (algebraMap A K t) r') (right_ne_zero_of_mul s0)
      refine ⟨_, m s', (le _).eq_of_not_lt fun n => ?_, by rw [e5]; exact m _⟩
      have n' : V.valuation (aeval (algebraMap A K t) r') < 1 := by
        rw [← e5, map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hy)).trans_lt n
      have := V.valuation.map_add_lt (x := aeval (algebraMap A K t) (u * r')) (y := aeval (algebraMap A K t) (w * s')) (g := 1)
        (by rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' (le _)).trans_lt n') (by rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' (le _)).trans_lt n)
      rw [← map_add, e4] at this
      simp at this) (Algebra.IsAlgebraic.isAlgebraic x) hx
  obtain ⟨m1, r1, e1⟩ := den h _ c1
  obtain ⟨m2, r2, e2⟩ := den h _ c3
  refine ⟨a ^ m1 * r2, a ^ m2 * r1, ?_, ?_⟩
  · simp [← e1, ha, c2]
  · simp only [map_mul, map_pow, ← e1, ← e2]; ring
theorem ctr [Finite ka] [Algebra.IsAlgebraic ka kb] {B F : Type} [CommRing B] [Field F] (β : B →+* F) (hβ : Function.Injective β) (ph : B →+* kb) :
    ∃ s : ValuationSubring F, (∀ b, β b ∈ s) ∧ ∀ b, ph b = 0 ↔ s.valuation (β b) < 1 := by
  obtain ⟨s, h1, h2⟩ := dom β hβ (RingHom.ker ph) (RingHom.ker_ne_top _)
  refine ⟨s, h1, fun b => ⟨h2 b, fun e => by_contra fun n => ?_⟩⟩
  obtain ⟨M, hM, H⟩ := per (Algebra.IsIntegral.isIntegral (R := ka) (ph b))
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_lt (Nat.one_lt_pow (n := M) (by omega) (Finite.one_lt_card (α := ka)))
  rw [hN, pow_succ, mul_eq_right₀ n] at H
  have := s.valuation.map_add_lt (h2 (1 - b ^ (1 + N)) (by simp [RingHom.mem_ker, H])) (y := β (b ^ (1 + N))) (by
    rw [map_pow, map_pow]; exact pow_lt_one₀ zero_le e (by omega))
  simp at this
theorem finite_places_not_centred_off_zero_locus [Finite ka] (hK : B.IsFunField ka K) {a : A} (h : Nice ka A a) :
    {V : P ka K | ¬ ((∀ x : A, algebraMap A K x ∈ V.1) ∧ V.1.valuation (algebraMap A K a) = 1)}.Finite := by
  obtain ⟨T, hT⟩ := h.2.1.1
  refine (((T.finite_toSet.biUnion fun c _ => ValuationRingIntegrality.notMem_fin hK (algebraMap A K c)).union (ValuationRingIntegrality.notMem_fin hK (algebraMap A K a)⁻¹)).preimage
    (f := fun x : P ka K => x.1) Subtype.val_injective.injOn).subset fun V hV => by_contra fun n => hV ?_
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not] at n
  have : ∀ x : A, algebraMap A K x ∈ V.1 := fun x => by
    have : x ∈ Algebra.adjoin ka (T : Set A) := hT ▸ trivial
    induction this using Algebra.adjoin_induction with
    | mem x hx => exact n.1 x hx
    | algebraMap k => rw [← IsScalarTower.algebraMap_apply]; exact V.2.1 k
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  refine ⟨this, le_antisymm ((V.1.valuation_le_one_iff _).2 (this a)) ?_⟩
  have := (V.1.valuation_le_one_iff _).2 n.2
  rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (by simpa using h.1))] at this
theorem top {y : K} (y0 : y ≠ 0) {V : ValuationSubring K} (e : y⁻¹ ∈ V) : ¬ V.valuation y < 1 := by
  rwa [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 y0), ← not_lt] at e
theorem pole {t : K} (ht : Transcendental ka t) : ∃ V : P ka K, t ∉ V.1 := by
  have ht' : Transcendental ka t⁻¹ := fun e => ht (by simpa using e.inv)
  obtain ⟨s, h1, h2⟩ := dom (aeval (R := ka) t⁻¹).toRingHom (transcendental_iff_injective.1 ht') (RingHom.ker (evalRingHom 0)) (RingHom.ker_ne_top _)
  have h3 : t ∉ s := fun e => top (y := t⁻¹) (fun z => ht' (z ▸ isAlgebraic_zero)) (by simpa using e) (by simpa using h2 X (by simp))
  exact ⟨⟨s, fun c => by simpa using h1 (C c), fun e => h3 (e ▸ trivial)⟩, h3⟩
variable (A K) in
theorem grp : ∃ (E : FractionFieldClosure A ≃+* Cl K) (i : FractionFieldGaloisGroup A ≃ₜ* GK K), (∀ x, E (algebraMap A _ x) = algebraMap K _ (algebraMap A K x)) ∧ ∀ g x, i g (E x) = E (g x) := by
  let e := (FractionRing.algEquiv A K).toRingEquiv
  let E := IsAlgClosure.equivOfEquiv (FractionFieldClosure A) (Cl K) e
  have he : ∀ x, E (algebraMap _ _ x) = algebraMap K _ (e x) := IsAlgClosure.equivOfEquiv_algebraMap _ _ e
  have h1 : ∀ g : FractionFieldGaloisGroup A, ∃ γ : GK K, ∀ x, γ (E x) = E (g x) := fun g => by
    let σ := E.symm.trans (g.toRingEquiv.trans E)
    have e' : ∀ x, σ (E x) = E (g x) := fun x => by simp [σ]
    exact ⟨AlgEquiv.ofRingEquiv (f := σ) (e.surjective.forall.2 fun x => by rw [← he, e', g.commutes]), e'⟩
  have h2 : ∀ γ : GK K, ∃ g : FractionFieldGaloisGroup A, ∀ x, γ (E x) = E (g x) := fun γ => by
    let σ := E.trans (γ.toRingEquiv.trans E.symm)
    have e' : ∀ x, γ (E x) = E (σ x) := fun x => by simp [σ]
    exact ⟨AlgEquiv.ofRingEquiv (f := σ) fun x => E.injective (by rw [← e', he, γ.commutes]), e'⟩
  choose u hu using h1
  choose w hw using h2
  have ex : ∀ γ γ' : GK K, (∀ x, γ (E x) = γ' (E x)) → γ = γ' := fun _ _ e => AlgEquiv.ext (E.surjective.forall.2 e)
  let i : FractionFieldGaloisGroup A ≃* GK K := ⟨⟨u, w, fun g => AlgEquiv.ext fun x => E.injective (by rw [← hw, hu]), fun γ => ex _ _ fun x => by rw [hu, hw]⟩,
    fun a b => ex _ _ fun x => by simp [hu]⟩
  refine ⟨E, ⟨i, cont i.toMonoidHom (E.surjective.forall.2 fun x => ?_), cont i.symm.toMonoidHom fun x => ?_⟩, fun x => ?_, hu⟩
  · convert SpecializationOpenStabilizer.stab_open (K := FractionRing A) x using 3 with g
    rw [← E.injective.eq_iff, ← hu]; rfl
  · convert SpecializationOpenStabilizer.stab_open (K := K) (E x) using 1
    ext γ
    show w γ x = x ↔ γ (E x) = E x
    rw [hw, E.injective.eq_iff]
  · rw [IsScalarTower.algebraMap_apply A (FractionRing A) (FractionFieldClosure A), he]; simp [e]
end PadicSections.G.PurityGeneralLinear.CentredValuation
