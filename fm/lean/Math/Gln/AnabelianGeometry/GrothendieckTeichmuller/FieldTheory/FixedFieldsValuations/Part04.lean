import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem exists_ringHom_extension_of_algebraic₄ {R E M : Type} [CommRing R] [IsDomain R] [Field E] [Field M] [IsAlgClosed M]
    (f : R →+* E) (g : R →+* M) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ x : E, ∃ p : R[X], p ≠ 0 ∧ p.eval₂ f x = 0) : ∃ J : E →+* M, ∀ r, J (f r) = g r := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).2 hf
  have : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).2 hg
  have : Algebra.IsAlgebraic R E := ⟨fun x => h x⟩
  let J : E →ₐ[R] M := IsAlgClosed.lift
  exact ⟨J.toRingHom, fun r => J.commutes r⟩

private theorem root_mem_range_of_isAlgClosed {K A C : Type} [Field K] [Field A] [Field C] [IsAlgClosed A] (φ : K →+* A)
    (J : A →+* C) (p : K[X]) (hp : p ≠ 0) (z : C) (h : p.eval₂ (J.comp φ) z = 0) :
    ∃ y, J y = z := by
  have := (IsAlgClosed.splits (p.map φ)).mem_range_of_isRoot (i := J) (x := z)
    (Polynomial.map_ne_zero hp) (by rw [IsRoot.def, Polynomial.map_map, eval_map]; exact h)
  exact this

private theorem ratFunc_ringHom_ext₄ {C : Type} [Field C] (f g : RatFunc ℚ →+* C)
    (h : f RatFunc.X = g RatFunc.X) : f = g := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
  apply Polynomial.ringHom_ext'
  · exact RingHom.ext_rat _ _
  · simpa using h

private theorem ga0 (a : RatFuncClosure₂ →+* RatFuncClosure₂) (h : a tt = tt) : ∃ b : RatFuncAbsoluteGaloisGroup, ∀ w, b w = a w := by
  have e := ratFunc_ringHom_ext₄ (a.comp (algebraMap (RatFunc ℚ) RatFuncClosure₂)) (algebraMap (RatFunc ℚ) RatFuncClosure₂) h
  let a' : RatFuncClosure₂ →ₐ[RatFunc ℚ] RatFuncClosure₂ := { a with commutes' := fun r => RingHom.congr_fun e r }
  exact ⟨AlgEquiv.ofBijective a' (Algebra.IsAlgebraic.algHom_bijective a'), fun _ => rfl⟩

private theorem qa0 : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ RatFuncClosure₂

private theorem inj0 {M : Type} [Field M] [Algebra ℚ M] (j : Qb →+* M) (τ : M)
    (h : Transcendental ℚ τ) : Function.Injective (eval₂RingHom j τ) := by
  let := j.toAlgebra
  have : IsScalarTower ℚ Qb M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := qa0
  have h' : Transcendental Qb τ := h.extendScalars Qb
  exact transcendental_iff_injective.1 h'

private theorem ev0 : eval₂RingHom (algebraMap ℚ RatFuncClosure₂) tt =
    (algebraMap (RatFunc ℚ) RatFuncClosure₂).comp (algebraMap ℚ[X] (RatFunc ℚ)) := by
  apply Polynomial.ringHom_ext'
  · exact RingHom.ext_rat _ _
  · simp [tt]

private theorem tr0 : Transcendental ℚ tt := by
  rw [transcendental_iff_injective]
  change Function.Injective (eval₂RingHom (algebraMap ℚ RatFuncClosure₂) tt)
  rw [ev0]
  exact (algebraMap (RatFunc ℚ) RatFuncClosure₂).injective.comp (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

private theorem ratFuncClosure_exists_bivariate_root (x : RatFuncClosure₂) :
    ∃ p : Qb[X][X], p ≠ 0 ∧ p.eval₂ (eval₂RingHom (algebraMap Qb RatFuncClosure₂) tt) x = 0 := by
  have h : IsAlgebraic ℚ[X] x := (IsFractionRing.isAlgebraic_iff ℚ[X] (RatFunc ℚ) RatFuncClosure₂).2
    (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map (mapRingHom (algebraMap ℚ Qb)), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (algebraMap ℚ Qb).injective)).2 hp
  · rw [eval₂_map]
    have : (eval₂RingHom (algebraMap Qb RatFuncClosure₂) tt).comp (mapRingHom (algebraMap ℚ Qb)) =
        algebraMap ℚ[X] RatFuncClosure₂ := by
      rw [IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) RatFuncClosure₂]
      apply Polynomial.ringHom_ext'
      · exact RingHom.ext_rat _ _
      · simp [tt]
    rw [this]
    exact hx

private theorem exJ {M : Type} [Field M] [IsAlgClosed M] [Algebra ℚ M] (j : Qb →+* M) (τ : M)
    (h : Transcendental ℚ τ) : ∃ J : RatFuncClosure₂ →+* M, (∀ c : Qb, J c = j c) ∧ J tt = τ := by
  obtain ⟨J, hJ⟩ := exists_ringHom_extension_of_algebraic₄ _ _ (inj0 (algebraMap Qb RatFuncClosure₂) tt tr0) (inj0 j τ h) ratFuncClosure_exists_bivariate_root
  exact ⟨J, fun c => by simpa using hJ (C c), by simpa using hJ Polynomial.X⟩

theorem fixedFieldValuationFact6_holds : FixedFieldValuationFact6 := by
  intro j
  have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed
  constructor
  · ext z
    change _ ↔ z ∈ algebraicClosure ℚ ℂ
    rw [mem_algebraicClosure_iff]
    have e : j.comp (algebraMap ℚ Qb) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨p, hp, hc⟩ : IsAlgebraic ℚ c := qa0.isAlgebraic c
      refine ⟨p, hp, ?_⟩
      rw [aeval_def, ← e, ← hom_eval₂, ← aeval_def, hc, map_zero]
    · rintro ⟨p, hp, hz⟩
      exact root_mem_range_of_isAlgClosed (algebraMap ℚ Qb) j p hp z (by rw [e]; exact hz)
  · obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, Transcendental ℚ τ := by
      by_contra hn
      have hc := Algebraic.countable ℚ ℂ
      have : {x : ℂ | IsAlgebraic ℚ x} = Set.univ :=
        Set.eq_univ_of_forall fun x => by_contra fun hx => hn ⟨x, hx⟩
      rw [this] at hc
      exact not_countable_complex hc
    obtain ⟨J, hJ, -⟩ := exJ j τ hτ
    exact ⟨J, hJ, fun v _ w _ => ⟨map_add J v w, map_mul J v w⟩⟩

theorem fixedFieldValuationFact7_holds : FixedFieldValuationFact7 := by
  intro σ
  obtain ⟨J, hJ, ht⟩ := exJ ((algebraMap Qb RatFuncClosure₂).comp (σ : Qb →+* Qb)) tt tr0
  obtain ⟨a, ha⟩ := ga0 J ht
  exact ⟨a, fun c => (ha c).trans (hJ c)⟩

theorem fixedFieldValuationTenth_holds : FixedFieldValuationTenth := by
  intro J J' h
  have e := ratFunc_ringHom_ext₄ (J'.comp (algebraMap (RatFunc ℚ) RatFuncClosure₂)) (J.comp (algebraMap (RatFunc ℚ) RatFuncClosure₂)) h
  have hr : ∀ x : RatFuncClosure₂, ∃ y, J y = J' x := fun x => by
    obtain ⟨p, hp, hx⟩ : IsAlgebraic (RatFunc ℚ) x := Algebra.IsAlgebraic.isAlgebraic x
    exact root_mem_range_of_isAlgClosed (algebraMap (RatFunc ℚ) RatFuncClosure₂) J p hp _
      (by rw [← e, ← hom_eval₂, ← aeval_def, hx, map_zero])
  choose f hf using hr
  let a : RatFuncClosure₂ →+* RatFuncClosure₂ :=
    { toFun := f
      map_one' := J.injective (by simp [hf])
      map_mul' := fun x y => J.injective (by simp [hf])
      map_zero' := J.injective (by simp [hf])
      map_add' := fun x y => J.injective (by simp [hf]) }
  obtain ⟨b, hb⟩ := ga0 a (J.injective ((hf tt).trans h))
  exact ⟨b, fun w => by rw [hb]; exact (hf w).symm⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
