import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces
open scoped IntermediateField Polynomial TensorProduct
open Module

theorem linearDisjoint_adjoin_simple₂ {K L T : Type} [Field K] [Field L] [Field T] [Algebra K L] [Algebra K T] [Algebra L T]
    [IsScalarTower K L T] (hc : ∀ a : L, IsAlgebraic K a → a ∈ (algebraMap K L).range) {β : T} (hβ : IsIntegral K β) :
    K⟮β⟯.LinearDisjoint L := by
  have hβL : IsIntegral L β := hβ.tower_top
  have hd : (minpoly K β).natDegree ≤ (minpoly L β).natDegree := by
    have hl : minpoly L β ∈ Polynomial.lifts (algebraMap K L) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact hc _ (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hβ) (minpoly.monic hβL)
        (minpoly.dvd_map_of_isScalarTower K L β) n).isAlgebraic
    obtain ⟨q, hq, hqd, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic hβL)
    rw [← hqd]
    refine Polynomial.natDegree_le_natDegree (minpoly.min K β hqm ?_)
    rw [← Polynomial.aeval_map_algebraMap L, hq, minpoly.aeval]
  refine .of_basis_left (IntermediateField.adjoin.powerBasis hβ).basis ?_
  have := (linearIndependent_pow (K := L) β).comp (Fin.castLE hd) (Fin.castLE_injective hd)
  convert! this using 1
  ext i
  simp
  rfl

theorem linearDisjoint_algebraicClosure₂ {K L T : Type} [Field K] [CharZero K] [Field L] [Field T] [Algebra K L] [Algebra K T] [Algebra L T]
    [IsScalarTower K L T] (hc : ∀ a : L, IsAlgebraic K a → a ∈ (algebraMap K L).range) :
    (algebraicClosure K T).LinearDisjoint L := by
  have : Algebra.IsIntegral K (algebraicClosure K T).toSubalgebra :=
    inferInstanceAs (Algebra.IsIntegral K (algebraicClosure K T))
  refine Subalgebra.LinearDisjoint.of_linearDisjoint_finite_left _ _ fun A _ _ => ?_
  let A' : IntermediateField K T := Algebra.IsAlgebraic.toIntermediateField A
  have : FiniteDimensional K A' := inferInstanceAs (Module.Finite K A)
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K A'
  have h1 : K⟮(β : T)⟯ = A' := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using congr_arg IntermediateField.lift hβ
  have h2 := linearDisjoint_adjoin_simple₂ (T := T) hc (β := β) ((Algebra.IsIntegral.isIntegral (R := K) β).map A'.val)
  rw [h1] at h2
  exact h2

attribute [local instance] Polynomial.algebra

theorem closed_frac {K E K₀ E₀ : Type} [Field K] [Field E] [Field K₀] [Field E₀] [Algebra K E] [Algebra K[X] K₀]
    [IsFractionRing K[X] K₀] [Algebra E[X] E₀] [IsFractionRing E[X] E₀] [Algebra K₀ E₀] [Algebra K[X] E₀]
    [IsScalarTower K[X] K₀ E₀] [IsScalarTower K[X] E[X] E₀] (hc : ∀ a : E, IsAlgebraic K a → a ∈ (algebraMap K E).range)
    (a : E₀) (ha : IsAlgebraic K₀ a) : a ∈ (algebraMap K₀ E₀).range := by
  obtain ⟨d, hd, hi⟩ := ((IsFractionRing.isAlgebraic_iff K[X] K₀ E₀).2 ha).exists_integral_multiple
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := E[X]) (K := E₀) hi.tower_top
  have hpi : IsIntegral K[X] p := by
    rw [← hp] at hi
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom K[X] E[X] E₀) (IsFractionRing.injective _ _)).1 hi
  have hl : p ∈ Polynomial.lifts (algebraMap K E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => hc _ (hpi.coeff n).isAlgebraic
  obtain ⟨q, rfl⟩ := hl
  have hd' : algebraMap K[X] K₀ d ≠ 0 := by simpa using hd
  refine ⟨algebraMap _ _ q / algebraMap _ _ d, ?_⟩
  rw [map_div₀, div_eq_iff (by simpa using hd'), ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    mul_comm, ← Algebra.smul_def, ← hp, IsScalarTower.algebraMap_apply K[X] E[X] E₀]
  rfl

theorem linearIndependent_polynomial_C {K E ι : Type} [Field K] [Field E] [Algebra K E] {c : ι → E} (hc : LinearIndependent K c) :
    LinearIndependent K[X] fun i => (Polynomial.C (c i) : E[X]) := by
  rw [linearIndependent_iff'] at hc ⊢
  intro s g hg i hi
  ext n
  refine hc s (fun i => (g i).coeff n) ?_ i hi
  have := congrArg (Polynomial.coeff · n) hg
  simpa [Algebra.smul_def, Polynomial.finsetSum_coeff] using this

theorem linearIndependent_of_algebraicallyClosedIn {K E T ι : Type} [Field K] [CharZero K] [Field E] [Field T] [Algebra K E] [Algebra K T] [Algebra E T]
    [IsScalarTower K E T] (hc : ∀ a : E, IsAlgebraic K a → a ∈ (algebraMap K E).range) {t : T} (ht : Transcendental E t)
    {b : ι → T} (halg : ∀ i, letI := (Polynomial.aeval (R := K) t).toAlgebra; IsAlgebraic K[X] (b i))
    (hb : LinearIndependent K b) : LinearIndependent E b := by
  letI := (Polynomial.aeval (R := K) t).toAlgebra
  letI := (Polynomial.aeval (R := E) t).toAlgebra
  haveI : IsScalarTower K[X] E[X] T := .of_algebraMap_eq fun p => (Polynomial.aeval_map_algebraMap E t p).symm
  haveI : FaithfulSMul E[X] T := (faithfulSMul_iff_algebraMap_injective ..).2 (transcendental_iff_injective.1 ht)
  haveI : FaithfulSMul K[X] E[X] :=
    (faithfulSMul_iff_algebraMap_injective ..).2 (Polynomial.map_injective _ (algebraMap K E).injective)
  haveI : FaithfulSMul K[X] T := .trans K[X] E[X] T
  haveI : FaithfulSMul K[X] (FractionRing E[X]) := .trans K[X] E[X] _
  letI := FractionRing.liftAlgebra K[X] T
  letI := FractionRing.liftAlgebra E[X] T
  letI := FractionRing.liftAlgebra K[X] (FractionRing E[X])
  haveI : IsScalarTower K[X] (FractionRing E[X]) T := .of_algebraMap_eq fun p => by
    rw [IsScalarTower.algebraMap_apply K[X] E[X] (FractionRing E[X]), ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  haveI : IsScalarTower (FractionRing K[X]) (FractionRing E[X]) T := .of_algebraMap_eq' <|
    IsLocalization.ringHom_ext (nonZeroDivisors K[X]) <| RingHom.ext fun p => by
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  haveI : IsScalarTower K K[X] T := .of_algebraMap_eq fun p => ((Polynomial.aeval t).commutes p).symm
  haveI : IsScalarTower K (FractionRing K[X]) T := .of_algebraMap_eq fun p => by
    rw [IsScalarTower.algebraMap_apply K K[X] (FractionRing K[X]), ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  haveI : CharZero (FractionRing K[X]) := algebraRat.charZero _
  have H := linearDisjoint_algebraicClosure₂ (T := T) (closed_frac (K₀ := FractionRing K[X]) (E₀ := FractionRing E[X]) hc)
  have H2 : ((algebraicClosure (FractionRing K[X]) T).restrictScalars K).LinearDisjoint E := by
    refine .of_basis_right' (Basis.ofVectorSpace K E) ?_
    have h1 := (linearIndependent_polynomial_C (Basis.ofVectorSpace K E).linearIndependent).map'
      (IsScalarTower.toAlgHom K[X] E[X] (FractionRing E[X])).toLinearMap
      (LinearMap.ker_eq_bot.2 (IsFractionRing.injective _ _))
    have h2 := H.linearIndependent_right' ((LinearIndependent.iff_fractionRing K[X] (FractionRing K[X])).1 h1)
    convert! h2 using 1
    ext i
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
      ← IsScalarTower.algebraMap_apply]
    exact (Polynomial.aeval_C t _).symm
  exact H2.linearIndependent_left (a := fun i => ⟨b i,
    mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff K[X] (FractionRing K[X]) T).1 (halg i))⟩)
    (LinearIndependent.of_comp (IntermediateField.val _).toLinearMap hb)

theorem alg_of_trdeg {k L : Type} [Field k] [Field L] [Algebra k L] (h : Algebra.trdeg k L = 1) {t : L}
    (ht : Transcendental k t) : letI := (Polynomial.aeval (R := k) t).toAlgebra; Algebra.IsAlgebraic k[X] L := by
  letI := (Polynomial.aeval (R := k) t).toAlgebra
  haveI : FaithfulSMul k[X] L := (faithfulSMul_iff_algebraMap_injective ..).2 (transcendental_iff_injective.1 ht)
  haveI : IsScalarTower k k[X] L := .of_algebraMap_eq fun p => ((Polynomial.aeval t).commutes p).symm
  have := trdeg_add_eq k k[X] (A := L)
  rw [h, Polynomial.trdeg_of_isDomain] at this
  rw [← trdeg_eq_zero_iff]
  exact Cardinal.eq_of_add_eq_add_left (this.trans (add_zero _).symm) Cardinal.one_lt_aleph0

theorem li {k L k' T ι : Type} [Field k] [CharZero k] [Field L] [Field k'] [Field T] [Algebra k L] [Algebra k k']
    [Algebra k T] [Algebra k' T] [IsScalarTower k k' T] [Algebra L T] [IsScalarTower k L T] (h : Algebra.trdeg k L = 1)
    (hc : ∀ a : L, IsAlgebraic k a → a ∈ (algebraMap k L).range) {t : L} (ht : Transcendental k' (algebraMap L T t))
    {b : ι → L} (hb : LinearIndependent k b) : LinearIndependent k' (algebraMap L T ∘ b) := by
  have ht0 : Transcendental k t := fun h => ht (h.algebraMap.tower_top k')
  have h1 := (linearDisjoint_algebraicClosure₂ (T := T) hc).linearIndependent_right' hb
  have h2 : LinearIndependent (algebraicClosure k k') (algebraMap L T ∘ b) := by
    rw [linearIndependent_iff'] at h1 ⊢
    intro s g hg i hi
    have := h1 s (fun i => ⟨algebraMap k' T (g i), mem_algebraicClosure_iff.2
      (mem_algebraicClosure_iff.1 (g i).2).algebraMap⟩) (by
        rw [← hg]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Algebra.smul_def]
        rfl) i hi
    exact Subtype.ext ((map_eq_zero (algebraMap k' T)).1 (congrArg Subtype.val this))
  haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  refine linearIndependent_of_algebraicallyClosedIn (K := algebraicClosure k k') (fun a ha => ⟨⟨a, mem_algebraicClosure_iff.2 (ha.restrictScalars k)⟩, rfl⟩)
    ht (fun i => ?_) h2
  letI := (Polynomial.aeval (R := k) t).toAlgebra
  letI := (Polynomial.aeval (R := algebraicClosure k k') (algebraMap L T t)).toAlgebra
  refine ((alg_of_trdeg h ht0).isAlgebraic (b i)).ringHom_of_comp_eq (Polynomial.mapRingHom (algebraMap k _)) (algebraMap L T)
    (Polynomial.map_injective _ (algebraMap k _).injective) (RingHom.ext fun p => ?_)
  exact (Polynomial.aeval_map_algebraMap _ _ p).trans (Polynomial.aeval_algebraMap_apply T t p)

end SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces
