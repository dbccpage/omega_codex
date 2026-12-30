import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Basic
open SectionsAndComplements.FunctionField₂
open scoped IntermediateField Polynomial

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

theorem exists_linearEquiv_kaehlerDifferential {t : F} (ht : Transcendental k t)
    [Algebra.IsAlgebraic k⟮t⟯ F] :
    ∃ e : F ≃ₗ[F] Ω[F⁄k], e 1 = KaehlerDifferential.D k F t := by
  let : Algebra k[X] k⟮t⟯ := (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k t)).toAlgebra
  let : Algebra k[X] F := (Polynomial.aeval t).toAlgebra
  have : IsScalarTower k k[X] F := .of_algHom (Polynomial.aeval t)
  have hc (P : k[X]) : algebraMap k[X] F P = algebraMap k⟮t⟯ F (algebraMap k[X] k⟮t⟯ P) :=
    Polynomial.aeval_algebraMap_apply F (IntermediateField.AdjoinSimple.gen k t) P
  have : IsScalarTower k[X] k⟮t⟯ F := .of_algebraMap_eq hc
  have : FaithfulSMul k[X] F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 ht)
  have : FaithfulSMul k[X] k⟮t⟯ := .tower_bot _ _ F
  have : IsFractionRing k[X] k⟮t⟯ := .of_field _ _ fun z => by
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff k z.1).1 z.2
    exact ⟨r, s, (algebraMap k⟮t⟯ F).injective (by rw [map_div₀, ← hc, ← hc]; exact h)⟩
  have : Algebra.FormallyEtale k[X] k⟮t⟯ := .of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale k⟮t⟯ F := .of_isSeparable _ _
  have : Algebra.FormallyEtale k[X] F := .comp _ k⟮t⟯ _
  refine ⟨(TensorProduct.AlgebraTensorModule.rid k[X] F F).symm ≪≫ₗ
    (KaehlerDifferential.polynomialEquiv k).symm.baseChange k[X] F _ _ ≪≫ₗ
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] F, ?_⟩
  have hX : algebraMap k[X] F .X = t := Polynomial.aeval_X t
  simp [hX]

omit [CharZero k] in
theorem map_mem_regular (k' E : Type) [Field k'] [Field E] [Algebra k k'] [Algebra k' E]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] [IsScalarTower k k' E]
    [Algebra.IsAlgebraic F E] {ω : Ω[F⁄k]} (h : ω ∈ regular k F) :
    KaehlerDifferential.map k k' F E ω ∈ regular k' E := by
  simp only [regular, Submodule.mem_iInf] at h ⊢
  intro w hw
  replace h := h _ ((isPlace_comap_iff (F := F) w).2
    ⟨hw.ne, fun a => IsScalarTower.algebraMap_apply k k' E a ▸ hw.mem _⟩)
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact Submodule.subset_span ⟨_, ha, _, hb, by simp⟩
  | zero => simp
  | add _ _ _ _ hx hy => simpa using add_mem hx hy
  | smul c _ _ hx => simpa using Submodule.smul_of_tower_mem _ c hx

variable (hF : IsCurve k F)
  (E : Type) [Field E] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [FiniteDimensional F E]
include hF

omit [CharZero k] [FiniteDimensional F E] in
variable {E} in
theorem map_minpoly {a : E} (ha : IsIntegral k a) :
    (minpoly k a).map (algebraMap k F) = minpoly F a :=
  minpoly.map_algebraMap ha ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hF.const _
    (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic ha) (minpoly.monic ha.tower_top)
      (minpoly.dvd_map_of_isScalarTower k F a) n).isAlgebraic)

omit [FiniteDimensional F E] in
variable {E} in
theorem linearDisjoint_of_finiteDimensional (L : IntermediateField k E) [FiniteDimensional k L] :
    L.LinearDisjoint F := by
  let b := Field.powerBasisOfFiniteOfSeparable k L
  have hd : (minpoly F (b.gen : E)).natDegree = b.dim := by
    rw [← map_minpoly hF (a := (b.gen : E)) (b.isIntegral_gen.map L.val), Polynomial.natDegree_map,
      ← IntermediateField.minpoly_eq, b.natDegree_minpoly]
  have h := linearIndependent_pow (K := F) (b.gen : E)
  rw [hd] at h
  exact .of_basis_left b.basis (by simpa [Function.comp_def] using h)

theorem finiteDimensional_algebraicClosure : FiniteDimensional k (algebraicClosure k E) := by
  by_contra h
  obtain ⟨L, _, hL⟩ := IntermediateField.exists_lt_finrank_of_infinite_dimensional h
    (Module.finrank F E)
  let e := (IntermediateField.liftAlgEquiv L).toLinearEquiv
  have := e.finiteDimensional
  have h := (linearDisjoint_of_finiteDimensional hF (IntermediateField.lift L)).linearIndependent_left
    ((Module.finBasis k L).map e).linearIndependent
  exact hL.not_ge (by simpa using h.fintype_card_le_finrank)

omit [CharZero k] in
theorem isCurve_algebraicClosure : IsCurve (algebraicClosure k E) E := by
  refine ⟨?_, fun a ha => ⟨⟨a, mem_algebraicClosure_iff.2 (ha.restrictScalars k)⟩, rfl⟩⟩
  obtain ⟨t, ht, _⟩ := hF.finite
  refine ⟨algebraMap F E t,
    ((transcendental_algebraMap_iff (algebraMap F E).injective).2 ht).extendScalars _, ?_⟩
  let L := (algebraicClosure k E)⟮algebraMap F E t⟯
  have h : k⟮t⟯ ≤ (L.restrictScalars k).comap (IsScalarTower.toAlgHom k F E) :=
    IntermediateField.adjoin_simple_le_iff.2
      (IntermediateField.mem_adjoin_simple_self (algebraicClosure k E) (algebraMap F E t))
  let : Algebra k⟮t⟯ L := ((algebraMap k⟮t⟯ E).codRestrict L fun a => h a.2).toAlgebra
  have : IsScalarTower k⟮t⟯ L E := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional k⟮t⟯ E := .trans k⟮t⟯ F E
  exact .right k⟮t⟯ L E

theorem genus_le_genus (L : IntermediateField k E) [FiniteDimensional k L] (hE : IsCurve L E) :
    genus k F ≤ genus L E := by
  obtain ⟨t, ht, _⟩ := hF.finite
  have ht' : Transcendental L (algebraMap F E t) :=
    ((transcendental_algebraMap_iff (algebraMap F E).injective).2 ht).extendScalars _
  have := hE.isAlgebraic_adjoin ht'
  obtain ⟨e, he⟩ := exists_linearEquiv_kaehlerDifferential ht
  obtain ⟨e', he'⟩ := exists_linearEquiv_kaehlerDifferential ht'
  have key (a : F) : KaehlerDifferential.map k L F E (e a) = e' (algebraMap F E a) := by
    have h : e a = a • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h, he, map_smul, KaehlerDifferential.map_D, ← he', ← algebraMap_smul E, ← map_smul,
      smul_eq_mul, mul_one]
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := k) (M := regular k F)
  have h₁ : LinearIndependent k fun i => e.symm (b i) :=
    (b.linearIndependent.map' _ (regular k F).ker_subtype).map'
      (e.symm.restrictScalars k).toLinearMap (LinearEquiv.ker _)
  have h₂ : LinearIndependent L fun i => e' (algebraMap F E (e.symm (b i))) :=
    ((linearDisjoint_of_finiteDimensional hF L).linearIndependent_right' h₁).map'
      (e'.restrictScalars L).toLinearMap (LinearEquiv.ker _)
  simp only [← key, e.apply_symm_apply] at h₂
  have h₃ : LinearIndependent L fun i => (⟨_, map_mem_regular L E (b i).2⟩ : regular L E) :=
    .of_comp (regular L E).subtype h₂
  rw [genus, genus, ← b.mk_eq_rank'']
  exact h₃.cardinal_le_rank

theorem genus_le_genus_algebraicClosure : genus k F ≤ genus (algebraicClosure k E) E :=
  have := finiteDimensional_algebraicClosure hF E
  genus_le_genus hF E _ (isCurve_algebraicClosure hF E)

end MainClauses.AnabelianReciprocity.PadicSection.Basic
