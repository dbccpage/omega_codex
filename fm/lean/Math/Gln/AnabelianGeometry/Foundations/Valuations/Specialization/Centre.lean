import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.TraceDecomposition
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Model
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.OpenSubgroupFixedField
import Gln.AnabelianGeometry.Foundations.FieldTheory.Subfields.AlgebraicMonotone
noncomputable section
open Classical Filter PadicSections.B
namespace PadicSections.G.FunctionFieldLanglands.SpecializationCoordinateChart
open GenericValuationFilter SpecializationOpenStabilizer LocalSystemEquidistribution HE
theorem coord {Ω M : Type} [Field Ω] [Field M] [Algebra Ω M] (ht : Algebra.trdeg Ω M = 1) (R : Subalgebra Ω M) (hR : R.FG) [Algebra.IsAlgebraic R M] :
    ∃ x ∈ R, Transcendental Ω x ∧ Algebra.IsAlgebraic (Algebra.adjoin Ω {x}) M ∧
      ∀ V : ValuationSubring M, (∀ c, algebraMap Ω M c ∈ V) → x ∈ V → ∀ y ∈ R, y ∈ V := by
  have := (Subalgebra.fg_iff_finiteType _).1 hR
  obtain ⟨s, g, hi, hint⟩ := exists_integral_inj_algHom_of_fg Ω R
  let v : Fin s → R := fun i => g (MvPolynomial.X i)
  have hg : g = MvPolynomial.aeval v := by ext i; simp [v]
  have hint' : Algebra.IsIntegral (Algebra.adjoin Ω (Set.range v)) R := ⟨fun y => by
    rw [Algebra.adjoin_range_eq_range_aeval, ← hg]
    obtain ⟨P, hP, e⟩ := hint y
    exact ⟨P.map g.rangeRestrict.toRingHom, hP.map _, by rw [Polynomial.eval₂_map]; exact e⟩⟩
  have hb : IsTranscendenceBasis Ω v := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨by
    rw [AlgebraicIndependent, ← hg]; exact hi, inferInstance⟩
  have hb' := hb.algebraMap_comp (A := M)
  have := hb'.cardinalMk_eq_trdeg
  rw [ht, Cardinal.mk_fin, Nat.cast_eq_one] at this
  subst this
  refine ⟨v 0, (v 0).2, hb'.1.transcendental 0, ?_, fun V hV hx y hy => ?_⟩
  · have := hb'.isAlgebraic
    rwa [Set.range_unique] at this
  · have h1 : ∀ P, (g P : M) ∈ V := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.algHom_C]; exact hV a
      | add p q hp hq => rw [map_add]; exact V.add_mem _ _ hp hq
      | mul_X p i hp => rw [map_mul, Subsingleton.elim i 0]; exact V.mul_mem _ _ hp hx
    obtain ⟨P, hP, e⟩ := hint ⟨y, hy⟩
    refine ValConjDet.mem_of_int V.toSubring V le_rfl ⟨P.map ((R.val.toRingHom.comp g.toRingHom).codRestrict V.toSubring h1), hP.map _, ?_⟩
    have := congrArg R.val.toRingHom e
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval₂_map]; exact this
theorem isAlgClosure_of_isAlgebraic {L M : Type} [Field L] [Field M] [Algebra L M] [IsAlgClosed M] (h : Algebra.IsAlgebraic L M) : IsAlgClosure L M := ⟨inferInstance, h⟩
theorem td {A B Ω M : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field Ω] [Field M] [Algebra A B] [Algebra A Ω] [Algebra B M] [Algebra Ω M]
    (h1 : Function.Injective (algebraMap A Ω)) (h2 : Function.Injective (algebraMap B M)) (h3 : Algebra.IsAlgebraic A Ω) (h4 : Algebra.IsAlgebraic B M)
    (he : ∀ x, algebraMap Ω M (algebraMap A Ω x) = algebraMap B M (algebraMap A B x)) : Algebra.trdeg Ω M = Algebra.trdeg A B := by
  letI : Algebra A M := ((algebraMap B M).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A Ω M := IsScalarTower.of_algebraMap_eq fun a => (he a).symm
  have : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 h1
  have : FaithfulSMul B M := (faithfulSMul_iff_algebraMap_injective _ _).2 h2
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a a' h => h1 ((algebraMap Ω M).injective (by rw [he, he, h]))
  have h1 := trdeg_add_eq A Ω (A := M)
  rw [← trdeg_add_eq A B (A := M), trdeg_eq_zero, trdeg_eq_zero (R := B)] at h1
  simpa using h1
theorem opn {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M] [Algebra.IsAlgebraic F M] (U : Subgroup (M ≃ₐ[F] M)) (hU : IsOpen (U : Set (M ≃ₐ[F] M))) :
    ∃ Y : Set M, Y.Finite ∧ ∀ g, g ∈ U ↔ ∀ y ∈ Y, g y = y := by
  have := FixedPointSeriesCongruence.finiteDimensional_fixedField_inf_separableClosure U hU
  let b := Module.finBasis F (IntermediateField.fixedField U ⊓ separableClosure F M : IntermediateField F M)
  refine ⟨Set.range fun i => b i, Set.finite_range _, fun g => ⟨?_, fun h => FixedPointSeriesCongruence.mem_open_subgroup_of_fixes_separable_fixedField U hU g fun x hx => ?_⟩⟩
  · rintro hg _ ⟨i, rfl⟩; exact (IntermediateField.mem_fixedField_iff _ _).1 (b i).2.1 g hg
  · have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    rw [← this, map_sum]
    simp [fun i => h _ ⟨i, rfl⟩]
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A]
  [CommRing B] [IsDomain B] [Algebra ka B]
theorem pt {D : Type} [CommRing D] [Algebra B D] [Algebra.IsIntegral B D] [IsAlgClosed kb] [Algebra.FiniteType ka B] (P : Ideal D) [P.IsPrime] (b : B) (hb : algebraMap B D b ∉ P) :
    ∃ (z : B →ₐ[ka] kb) (ph : D →+* kb), z b ≠ 0 ∧ (∀ y, ph (algebraMap B _ y) = z y) ∧ ∀ y ∈ P, ph y = 0 := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := ka)
  have h1 : b ∉ (P.comap (algebraMap B D)).jacobson := by rwa [isJacobsonRing_iff_prime_eq.1 this _ inferInstance]
  rw [Ideal.jacobson, Ideal.mem_sInf] at h1
  push Not at h1
  obtain ⟨m, ⟨hm, hmax⟩, hbm⟩ := h1
  obtain ⟨Q, hQ, hQp, rfl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral m P hm
  letI := Ideal.Quotient.field (Q.comap (algebraMap B D))
  have := finite_of_finite_type_of_isJacobsonRing ka (B ⧸ Q.comap (algebraMap B D))
  let z0 : (B ⧸ Q.comap (algebraMap B D)) →ₐ[ka] kb := IsAlgClosed.lift
  letI := z0.toRingHom.toAlgebra
  let p0 : (D ⧸ Q) →ₐ[B ⧸ Q.comap (algebraMap B D)] kb := IsAlgClosed.lift
  refine ⟨z0.comp (Ideal.Quotient.mkₐ ka _), p0.toRingHom.comp (Ideal.Quotient.mk Q), fun h => hbm ?_, fun y => p0.commutes (Ideal.Quotient.mk _ y), fun y hy => ?_⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.1 ((_root_.map_eq_zero z0).1 h)
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hQ hy), map_zero]
def ctr (O : ValuationSubring (FractionFieldClosure B)) (h : ∀ x : B, algebraMap B (FractionFieldClosure B) x ∈ O) : Ideal (Ab B) :=
  (IsLocalRing.maximalIdeal O).comap ((Ab B).val.toRingHom.codRestrict O fun y => ab_mem h y.2)
theorem mem_centre_iff₂ (O : ValuationSubring (FractionFieldClosure B)) (h : ∀ x : B, algebraMap B (FractionFieldClosure B) x ∈ O) (y : Ab B) : y ∈ ctr O h ↔ O.valuation y.1 < 1 :=
  O.valuation_lt_one_iff ⟨y.1, ab_mem h y.2⟩
theorem centre_isPrime₂ (O : ValuationSubring (FractionFieldClosure B)) (h : ∀ x : B, algebraMap B (FractionFieldClosure B) x ∈ O) : (ctr O h).IsPrime := Ideal.comap_isPrime _ _
theorem unr [IsAlgClosed kb] [Algebra.FiniteType ka B] {b : B} {R : LadicGaloisSystem l B} (hR : R.Unr kb ka b) {O : ValuationSubring (FractionFieldClosure B)} (hO : IsValuationCenteredAtZeroLocus b O) {g : FractionFieldGaloisGroup B}
    (hg : InertAt g O) : R.ρ g = 1 := by
  have := centre_isPrime₂ O hO.1
  obtain ⟨z, ph, hz, h1, h2⟩ := pt (ka := ka) (kb := kb) (ctr O hO.1) b (by rw [mem_centre_iff₂]; exact hO.2.not_lt)
  refine hR z hz g ⟨ph, h1, fun x y e => ?_⟩
  rw [pow_zero, pow_one, ← sub_eq_zero, ← map_sub]
  exact h2 _ ((mem_centre_iff₂ _ _ _).2 (by simpa [← e] using hg.2 _ (ab_mem hO.1 x.2)))
theorem centred_iff_inv_mem {b : B} (hb : b ≠ 0) (V : ValuationSubring (FractionFieldClosure B)) : IsValuationCenteredAtZeroLocus b V ↔ (∀ y : B, algebraMap B (FractionFieldClosure B) y ∈ V) ∧ (algebraMap B (FractionFieldClosure B) b)⁻¹ ∈ V := by
  refine and_congr_right fun h => ?_
  have : algebraMap B (FractionFieldClosure B) b ≠ 0 := fun h => hb (inj (h.trans (map_zero _).symm))
  rw [SpecializationValuationComparison.eq_iff, SpecializationValuationComparison.lt_iff]; simp [h, this]
theorem up {L : Type} [Field L] [Algebra L (FractionFieldClosure B)] (hL : ∀ y : B, ∃ t, algebraMap L (FractionFieldClosure B) t = algebraMap B _ y) (n : FractionFieldClosure B ≃ₐ[L] FractionFieldClosure B) : ∃ g : FractionFieldGaloisGroup B, ∀ y, g y = n y := by
  refine ⟨AlgEquiv.ofRingEquiv (f := n.toRingEquiv) fun k => ?_, fun _ => rfl⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := B) k
  obtain ⟨t, e⟩ := hL a
  obtain ⟨t', e'⟩ := hL a'
  simp only [map_div₀, ← IsScalarTower.algebraMap_apply, ← e, ← e']
  exact congrArg₂ _ (n.commutes _) (n.commutes _)
variable [Algebra A B] [IsScalarTower ka A B] [Algebra (FractionFieldClosure A) (FractionFieldClosure B)]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem chart {b : B} {R : LadicGaloisSystem l B} (h : PushforwardHypotheses ka kb b R (algebraMap (FractionFieldClosure A) (FractionFieldClosure B))) : ∃ x : FractionFieldClosure B, Transcendental (FractionFieldClosure A) x ∧
    (∀ᶠ O in gen (FractionFieldClosure A), (∀ a : A, algebraMap A (FractionFieldClosure A) a ∈ O) → ∀ V : ValuationSubring (FractionFieldClosure B), (∀ c ∈ O, algebraMap (FractionFieldClosure A) (FractionFieldClosure B) c ∈ V) → (x ∈ V ↔ IsValuationCenteredAtZeroLocus b V)) ∧
    ∀ U : Subgroup (FractionFieldGaloisGroup B), IsOpen (U : Set (FractionFieldGaloisGroup B)) → ∃ L : IntermediateField (FractionFieldClosure A) (FractionFieldClosure B), IsFunField (FractionFieldClosure A) L ∧ Algebra.IsAlgebraic L (FractionFieldClosure B) ∧ x ∈ L ∧
      (∀ y : B, algebraMap B (FractionFieldClosure B) y ∈ L) ∧ (∀ g : FractionFieldGaloisGroup B, (∀ t ∈ L, g t = t) → g ∈ U) ∧
      ∀ t ∈ L, ∃ s : Finset (FractionFieldClosure A), ∀ g ∈ U, (∀ c ∈ s, g (algebraMap (FractionFieldClosure A) (FractionFieldClosure B) c) = algebraMap (FractionFieldClosure A) (FractionFieldClosure B) c) → g t = t := by
  obtain ⟨-, -, ⟨hb, hB, -⟩, he, htr, -, -⟩ := h
  obtain ⟨s, hs⟩ := hB.1
  have hall : ∀ V : Subring (FractionFieldClosure B), (∀ a : A, algebraMap (FractionFieldClosure A) (FractionFieldClosure B) (algebraMap A _ a) ∈ V) → (∀ y ∈ s, algebraMap B (FractionFieldClosure B) y ∈ V) →
      ∀ y : B, algebraMap B (FractionFieldClosure B) y ∈ V := fun V h1 h2 y => by
    have hy : y ∈ Algebra.adjoin ka (s : Set B) := hs ▸ trivial
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact h2 x hx
    | algebraMap r => rw [IsScalarTower.algebraMap_apply ka A B, ← he]; exact h1 _
    | add x y _ _ a b => rw [map_add]; exact V.add_mem a b
    | mul x y _ _ a b => rw [map_mul]; exact V.mul_mem a b
  set Y : Set (FractionFieldClosure B) := insert (algebraMap B (FractionFieldClosure B) b)⁻¹ (algebraMap B (FractionFieldClosure B) '' s) with hY
  have hYf : Y.Finite := (s.finite_toSet.image _).insert _
  have hBR := hall (Algebra.adjoin (FractionFieldClosure A) Y).toSubring (fun a => Subalgebra.algebraMap_mem _ _) fun y hy => Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin (FractionFieldClosure A) Y) (FractionFieldClosure B) := ⟨fun t => by
    obtain ⟨P, hP, e⟩ := (isAlgebraic_fractionField_closure (A := B)).1 t
    refine ⟨P.map ((algebraMap B (FractionFieldClosure B)).codRestrict _ hBR), (Polynomial.map_ne_zero_iff fun a b h => inj (congrArg Subtype.val h)).2 hP, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact e⟩
  have ht : Algebra.trdeg (FractionFieldClosure A) (FractionFieldClosure B) = 1 := (td inj inj isAlgebraic_fractionField_closure isAlgebraic_fractionField_closure he).trans htr
  obtain ⟨x, hxR, hx, halg, hV⟩ := coord ht _ (Subalgebra.fg_def.2 ⟨Y, hYf, rfl⟩)
  refine ⟨x, hx, ?_, fun U hU => ?_⟩
  · filter_upwards [eventually_mem_valuationSubring_generic (algebraMap (FractionFieldClosure A) (FractionFieldClosure B)) Y x fun V a b => SpecializationFiniteTypeModel.adj_mem a b hxR, (eventually_all_finite hYf).2 fun y hy =>
      eventually_mem_valuationSubring_generic (algebraMap (FractionFieldClosure A) (FractionFieldClosure B)) {x} y fun V a b => hV V a (b x rfl) y (Algebra.subset_adjoin hy)] with O h1 h2 hA V hO
    rw [centred_iff_inv_mem hb]
    refine ⟨fun h => ⟨hall V.toSubring (fun a => hO _ (hA a)) fun y hy => h2 _ (Or.inr ⟨y, hy, rfl⟩) V hO (by simpa using h),
      h2 _ (Or.inl rfl) V hO (by simpa using h)⟩, fun h => h1 V hO ?_⟩
    rintro _ (rfl | ⟨y, -, rfl⟩); exacts [h.2, h.1 y]
  obtain ⟨Z, hZ, hUZ⟩ := opn U hU
  have hle : Algebra.adjoin (FractionFieldClosure A) Y ≤ (IntermediateField.adjoin (FractionFieldClosure A) (Y ∪ Z)).toSubalgebra :=
    Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin _ _ (Or.inl hy)
  refine ⟨IntermediateField.adjoin (FractionFieldClosure A) (Y ∪ Z), SubfieldIsFunctionField.isFunField_sub _ (IntermediateField.fg_adjoin_of_finite (hYf.union hZ)) x (hle hxR) hx
    (fun t _ => IntermediateField.isAlgebraic_adjoin_iff.2 (halg.1 t)) fun t _ h =>
      minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral)),
    ⟨fun t => (this.1 t).tower_top_of_subalgebra_le hle⟩, hle hxR, fun y => hle (hBR y),
    fun g hg => (hUZ g).2 fun y hy => hg y (IntermediateField.subset_adjoin _ _ (Or.inr hy)), fun t ht => ?_⟩
  induction ht using IntermediateField.adjoin_induction with
  | mem x hx =>
    refine ⟨∅, fun g hg _ => ?_⟩
    rcases hx with (rfl | ⟨y, -, rfl⟩) | hx
    exacts [by rw [map_inv₀, galois_apply_algebraMap], galois_apply_algebraMap g y, (hUZ g).1 hg x hx]
  | algebraMap c => exact ⟨{c}, fun g _ h => h c (by simp)⟩
  | add x y _ _ a b =>
    obtain ⟨s, a⟩ := a; obtain ⟨t, b⟩ := b
    exact ⟨s ∪ t, fun g hg h => by rw [map_add, a g hg fun c hc => h c (by simp [hc]), b g hg fun c hc => h c (by simp [hc])]⟩
  | inv x _ a => obtain ⟨s, a⟩ := a; exact ⟨s, fun g hg h => by rw [map_inv₀, a g hg h]⟩
  | mul x y _ _ a b =>
    obtain ⟨s, a⟩ := a; obtain ⟨t, b⟩ := b
    exact ⟨s ∪ t, fun g hg h => by rw [map_mul, a g hg fun c hc => h c (by simp [hc]), b g hg fun c hc => h c (by simp [hc])]⟩
omit [Algebra A B] [Algebra (FractionFieldClosure A) (FractionFieldClosure B)] in
theorem gauss_valuation_iff {b : B} (e : FractionFieldClosure A →+* FractionFieldClosure B) {x : FractionFieldClosure B} {O : ValuationSubring (FractionFieldClosure A)}
    (hx : ∀ V : ValuationSubring (FractionFieldClosure B), (∀ c ∈ O, e c ∈ V) → (x ∈ V ↔ IsValuationCenteredAtZeroLocus b V)) (w : ValuationSubring (FractionFieldClosure B)) :
    IsGaussRingOnChart b e O w ↔ (∀ c, e c ∈ w ↔ c ∈ O) ∧ ∀ c ∈ O, w.valuation (x - e c) = 1 := by
  have key : (∀ c, e c ∈ w ↔ c ∈ O) → ∀ y ∈ w, (∀ c ∈ O, w.valuation (y - e c) = 1) ↔ ¬ ∀ V : ValuationSubring (FractionFieldClosure B), V ≤ w → (∀ c ∈ O, e c ∈ V) → y ∈ V := fun h y hy => by
    rw [← cst e h]; push Not
    exact forall₂_congr fun c hc => by rw [SpecializationValuationComparison.eq_iff, not_lt]; simp [sub_mem hy ((h c).2 hc)]
  constructor
  · rintro ⟨h1, rfl, y, hy⟩
    refine ⟨fun _ => Iff.rfl, (key (fun _ => Iff.rfl) x ((hx w fun c hc => hc).2 h1)).2 fun h => ?_⟩
    exact (key (fun _ => Iff.rfl) _ (h1.1 y)).1 hy fun V a b => ((hx V b).1 (h V a b)).1 y
  · rintro ⟨h1, h2⟩
    have hxw : x ∈ w := by simpa using ((SpecializationValuationComparison.eq_iff _ _).1 (h2 0 O.zero_mem)).1
    have hc := (hx w fun c => (h1 c).2).1 hxw
    refine ⟨hc, ValuationSubring.ext _ _ h1, ?_⟩
    by_contra! h
    have h' : ∀ y : B, ∀ V : ValuationSubring (FractionFieldClosure B), V ≤ w → (∀ c ∈ O, e c ∈ V) → algebraMap B _ y ∈ V := fun y => by
      by_contra h3
      obtain ⟨c, hc', h4⟩ := h y
      exact h4 ((key h1 _ (hc.1 y)).2 h3 c hc')
    refine (key h1 x hxw).1 h2 fun V a b' => (hx V b').2 ⟨fun y => h' y V a b', ?_⟩
    obtain ⟨c, hc', h4⟩ := (cst e h1 _).2 (h' b)
    have h5 : w.valuation (e c) = 1 := by
      rw [← hc.2] at h4 ⊢
      simpa using Valuation.map_sub_eq_of_lt_left _ h4
    rw [SpecializationValuationComparison.eq_of e h1, ← SpecializationValuationComparison.eq_of e (pull e h1 a b')] at h5
    have h6 := SpecializationValuationComparison.lt_mono a h4
    rw [← h5] at h6 ⊢
    simpa using Valuation.map_add_eq_of_lt_right _ h6
end PadicSections.G.FunctionFieldLanglands.SpecializationCoordinateChart
