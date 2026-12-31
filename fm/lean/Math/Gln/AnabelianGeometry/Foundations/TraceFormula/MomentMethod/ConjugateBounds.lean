import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
variable {l : ℕ} [Fact l.Prime]
theorem isAlgebraic_rat_Qb : Algebra.IsAlgebraic ℚ HR.Qb := by
  convert AlgebraicClosure.isAlgebraic ℚ <;> first | rfl | exact Subsingleton.elim _ _
theorem mem_range_of_isAlgebraic_padicAlgCl (j : HR.Qb →+* PadicAlgCl l) (x : PadicAlgCl l) (hx : IsAlgebraic ℚ x) : ∃ y, j y = x := by
  obtain ⟨p, hp, h⟩ := hx
  have hs : (p.map (algebraMap ℚ HR.Qb)).Splits := IsAlgClosed.splits _
  have hm : (p.map (algebraMap ℚ HR.Qb)).map j = p.map (algebraMap ℚ _) := by
    rw [Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
  have : x ∈ ((p.map (algebraMap ℚ HR.Qb)).map j).roots := by
    rw [hm, mem_roots (Polynomial.map_ne_zero hp)]; simpa [aeval_def, eval_map] using h
  rw [hs.roots_map] at this
  obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 this
  exact ⟨y, hy⟩
theorem eq_zero_of_isIntegral_of_forall_norm_lt_one (oc : OmC) (j : HR.Qb →+* PadicAlgCl l) (u : PadicAlgCl l) (hu : IsIntegral ℤ u)
    (h : ∀ io : PadicAlgCl l →+* ℂ, ‖io u‖ < 1) : u = 0 := by
  obtain ⟨y, rfl⟩ := mem_range_of_isAlgebraic_padicAlgCl j u (hu.tower_top (A := ℚ)).isAlgebraic
  have hy : IsIntegral ℤ y := (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 hu
  by_contra h0
  have y0 : y ≠ 0 := by rintro rfl; simp at h0
  have hq : IsIntegral ℚ y := hy.tower_top
  have := IntermediateField.adjoin.finiteDimensional hq
  have : NumberField (IntermediateField.adjoin ℚ {y}) := {}
  let y' : IntermediateField.adjoin ℚ {y} := ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩
  have hy' : IsIntegral ℤ y' := (isIntegral_algHom_iff (IntermediateField.adjoin ℚ {y}).val.toRingHom.toIntAlgHom Subtype.val_injective).1 hy
  obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm (α := (⟨y', hy'⟩ : NumberField.RingOfIntegers _)) (by
    intro h; exact y0 (congrArg (fun z : NumberField.RingOfIntegers _ => ((z : IntermediateField.adjoin ℚ {y}) : HR.Qb)) h))
  let : Algebra (IntermediateField.adjoin ℚ {y}) ℂ := σ.toAlgebra
  have := isAlgebraic_rat_Qb
  let i : HR.Qb →ₐ[IntermediateField.adjoin ℚ {y}] ℂ := IsAlgClosed.lift
  obtain ⟨e, he⟩ := oc l j i.toRingHom
  have := h e.toRingHom
  have h2 : e.toRingHom (j y) = σ y' := by
    show e (j y) = _
    rw [he]; exact i.commutes y'
  rw [h2] at this
  exact absurd hσ (not_le.2 this)
theorem nonempty_padicAlgCl_ringEquiv_complex₂ (oc : OmC) (j : HR.Qb →+* PadicAlgCl l) : Nonempty (PadicAlgCl l ≃+* ℂ) := by
  have := isAlgebraic_rat_Qb
  let i : HR.Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨e, -⟩ := oc l j i.toRingHom
  exact ⟨e⟩
theorem isAlgebraic_of_forall_embedding_norm_eq_one {Om : Type} [Field Om] [CharZero Om] (i₀ : Om →+* ℂ) (x : Om) (h : ∀ io : Om →+* ℂ, ‖io x‖ = 1) : IsAlgebraic ℚ x := by
  by_contra hx
  have h1 : AlgebraicIndepOn ℚ id ({x} : Set Om) := by
    rw [AlgebraicIndepOn, algebraicIndependent_unique_type_iff]; exact hx
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset h1
  let v : t → Om := Subtype.val
  let : Algebra (MvPolynomial t ℚ) Om := (MvPolynomial.aeval v).toRingHom.toAlgebra
  let sc (c : ℚ) : MvPolynomial t ℚ →ₐ[ℚ] MvPolynomial t ℚ := MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i
  have hsc : Function.Injective (sc 2) := by
    have : (sc (1 / 2)).comp (sc 2) = AlgHom.id _ _ := by
      ext1 i; simp [sc]; rw [← mul_assoc, ← map_mul]; simp
    exact Function.LeftInverse.injective (g := sc (1 / 2)) fun p => DFunLike.congr_fun this p
  let φ : MvPolynomial t ℚ →+* ℂ := i₀.comp ((MvPolynomial.aeval v).comp (sc 2)).toRingHom
  let : Algebra (MvPolynomial t ℚ) ℂ := φ.toAlgebra
  have : FaithfulSMul (MvPolynomial t ℚ) Om := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : FaithfulSMul (MvPolynomial t ℚ) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 (i₀.injective.comp (Function.Injective.comp (g := MvPolynomial.aeval v) (f := sc 2) hb.1 hsc))
  have : Algebra.IsAlgebraic (MvPolynomial t ℚ) Om := by
    have := hb.isAlgebraic
    exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq hb.1.aevalEquiv (RingHom.id Om) hb.1.aevalEquiv.surjective Function.injective_id (by
      exact RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)
  let i : Om →ₐ[MvPolynomial t ℚ] ℂ := IsAlgClosed.lift
  have hc := i.commutes (MvPolynomial.X ⟨x, ht rfl⟩)
  have e1 : algebraMap (MvPolynomial t ℚ) Om (MvPolynomial.X ⟨x, ht rfl⟩) = x := MvPolynomial.aeval_X _ _
  have e2 : algebraMap (MvPolynomial t ℚ) ℂ (MvPolynomial.X ⟨x, ht rfl⟩) = 2 * i₀ x := by
    show φ _ = _
    simp [φ, sc, v, map_ofNat]
  rw [e1, e2] at hc
  have a1 := h i.toRingHom
  have a2 := h i₀
  rw [show i.toRingHom x = _ from hc, norm_mul, a2] at a1
  norm_num at a1
theorem exists_bound_embeddings_of_isAlgebraic {Om : Type} [Field Om] [CharZero Om] (x : Om) (hx : IsAlgebraic ℚ x) : ∃ C : ℝ, ∀ io : Om →+* ℂ, ‖io x‖ ≤ C := by
  obtain ⟨p, hp, h⟩ := hx
  refine ⟨∑ y ∈ (p.aroots ℂ).toFinset, ‖y‖, fun io => Finset.single_le_sum (f := fun y : ℂ => ‖y‖) (fun _ _ => norm_nonneg _) ?_⟩
  rw [Multiset.mem_toFinset, mem_aroots]
  exact ⟨hp, by rw [show io x = io.toRatAlgHom x from rfl, aeval_algHom_apply, h, map_zero]⟩
end PadicSections.G.FunctionFieldLanglands
