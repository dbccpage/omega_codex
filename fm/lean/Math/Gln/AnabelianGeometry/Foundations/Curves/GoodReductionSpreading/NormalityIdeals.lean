import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.DiscriminantNonzero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.DedekindIntegralClosure
import Gln.AnabelianGeometry.Foundations.Curves.Algebra.DedekindDomain.QuotientFinite

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands

open PadicSections.B PadicSections.V Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

theorem exists_separable_primitive_element_of_isReduced (L : Type*) [Field L] [IsAlgClosed L] (B : Type*) [CommRing B] [Algebra L B]
    [Module.Finite L B] [IsReduced B] :
    ∃ (θ : B) (φ : Polynomial L), φ.Separable ∧ aeval θ φ = 0 ∧ ∀ y : B, ∃ F : Polynomial L, aeval θ F = y := by
  classical
  have : IsArtinianRing B := IsArtinianRing.of_finite L B
  letI : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
  have hmax : ∀ P : MaximalSpectrum B, P.asIdeal.IsMaximal := fun P => P.isMaximal
  letI hF : ∀ P : MaximalSpectrum B, Field (B ⧸ P.asIdeal) := fun P => Ideal.Quotient.field _
  have hfin : ∀ P : MaximalSpectrum B, FiniteDimensional L (B ⧸ P.asIdeal) := fun P =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ L P.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective L P.asIdeal)
  let ι : MaximalSpectrum B → L := fun P =>
    Infinite.natEmbedding L (Fintype.equivFin (MaximalSpectrum B) P : ℕ)
  have hι : Function.Injective ι := fun P Q h =>
    (Fintype.equivFin _).injective (Fin.ext ((Infinite.natEmbedding L).injective h))
  let θ1 : ∀ P : MaximalSpectrum B, B ⧸ P.asIdeal := fun P => algebraMap L _ (ι P)
  let φ : Polynomial L := ∏ P, (X - C (ι P))
  have hsep : φ.Separable := separable_prod_X_sub_C_iff.2 hι
  let E := IsArtinianRing.equivPi B
  let θ : B := E.symm θ1
  have hθP : ∀ P, Ideal.Quotient.mk P.asIdeal θ = θ1 P := by
    intro P
    rw [← IsArtinianRing.equivPi_apply]
    exact congrFun (E.apply_symm_apply θ1) P
  have haev : ∀ (P : MaximalSpectrum B) (F : Polynomial L),
      Ideal.Quotient.mk P.asIdeal (aeval θ F) = aeval (θ1 P) F := by
    intro P F
    rw [← hθP]
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ L P.asIdeal) θ F).symm
  have hinj : ∀ y z : B, (∀ P : MaximalSpectrum B, Ideal.Quotient.mk P.asIdeal y =
      Ideal.Quotient.mk P.asIdeal z) → y = z := by
    intro y z h
    apply E.injective
    funext P
    rw [IsArtinianRing.equivPi_apply, IsArtinianRing.equivPi_apply]
    exact h P
  refine ⟨θ, φ, hsep, ?_, ?_⟩
  · apply hinj
    intro P
    rw [haev, map_zero, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ P) (by simp [θ1])
  · intro y
    have hv : ∀ P : MaximalSpectrum B, ∃ v : L, algebraMap L _ v = Ideal.Quotient.mk P.asIdeal y :=
      fun P => (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := B ⧸ P.asIdeal)).2 _
    choose v hv using hv
    refine ⟨Lagrange.interpolate Finset.univ ι v, hinj _ _ fun Q => ?_⟩
    rw [haev, aeval_algebraMap_apply_eq_algebraMap_eval,
      Lagrange.eval_interpolate_at_node v hι.injOn (Finset.mem_univ Q), hv]

theorem tableDiscriminant_ne_zero {L FL : Type} [Field L] [IsAlgClosed L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL)
    [Algebra.IsSeparable (IntermediateField.adjoin L {t.x}) FL] : TableDiscriminant t.c ≠ 0 := by
  intro h
  have : FiniteDimensional (IntermediateField.adjoin L {t.x}) FL :=
    Module.Finite.of_basis (TableRatFuncBasis t)
  apply Algebra.discr_not_zero_of_basis (IntermediateField.adjoin L {t.x}) (TableRatFuncBasis t)
  apply (algebraMap (IntermediateField.adjoin L {t.x}) FL).injective
  rw [map_zero, discr_tableRatFuncBasis_eq_eval_tableDiscriminant t, h, eval₂_zero]

theorem isDedekindDomain_integralClosure_adjoin₃ {L FL : Type} [Field L] [IsAlgClosed L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL)
    [Algebra.IsSeparable (IntermediateField.adjoin L {t.x}) FL] : IsDedekindDomain (integralClosure (Algebra.adjoin L {t.x}) FL) := by
  have : IsPrincipalIdealRing (Algebra.adjoin L {t.x}) :=
    IsPrincipalIdealRing.of_surjective _ (integralClosureTable_aeval_surjective t)
  have : FiniteDimensional (IntermediateField.adjoin L {t.x}) FL :=
    Module.Finite.of_basis (TableRatFuncBasis t)
  exact integralClosure.isDedekindDomain (Algebra.adjoin L {t.x}) (IntermediateField.adjoin L {t.x}) FL

theorem finiteType_integralClosure_adjoin₂ {L FL : Type} [Field L] [IsAlgClosed L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL)
    [Algebra.IsSeparable (IntermediateField.adjoin L {t.x}) FL] : Algebra.FiniteType L (integralClosure (Algebra.adjoin L {t.x}) FL) := by
  have : IsPrincipalIdealRing (Algebra.adjoin L {t.x}) :=
    IsPrincipalIdealRing.of_surjective _ (integralClosureTable_aeval_surjective t)
  have : FiniteDimensional (IntermediateField.adjoin L {t.x}) FL :=
    Module.Finite.of_basis (TableRatFuncBasis t)
  have hR : Algebra.FiniteType L (Algebra.adjoin L {t.x}) :=
    Algebra.FiniteType.of_surjective _ (integralClosureTable_aeval_surjective t)
  have : Module.Finite (Algebra.adjoin L {t.x}) (integralClosure (Algebra.adjoin L {t.x}) FL) :=
    IsIntegralClosure.finite (Algebra.adjoin L {t.x}) (IntermediateField.adjoin L {t.x}) FL
      (integralClosure (Algebra.adjoin L {t.x}) FL)
  exact Algebra.FiniteType.trans hR inferInstance

theorem exists_normality_ideal_data {L FL : Type} [Field L] [IsAlgClosed L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL)
    [Algebra.IsSeparable (IntermediateField.adjoin L {t.x}) FL] (de : Polynomial L) (hde : de ≠ 0) :
    ∃ (n r : ℕ) (g h s tt : Fin r → FL) (e : Fin r → Fin r → FL) (θ : FL) (φ : Polynomial L),
      (∀ i, IsIntegral (Algebra.adjoin L {t.x}) (g i)) ∧ (∀ i, IsIntegral (Algebra.adjoin L {t.x}) (h i)) ∧
      (∀ i, IsIntegral (Algebra.adjoin L {t.x}) (s i)) ∧ (∀ i, IsIntegral (Algebra.adjoin L {t.x}) (tt i)) ∧
      (∀ i j, IsIntegral (Algebra.adjoin L {t.x}) (e i j)) ∧ IsIntegral (Algebra.adjoin L {t.x}) θ ∧
      ∑ i, g i * h i = Polynomial.aeval t.x de ∧ (∀ i j, g i * h j = Polynomial.aeval t.x de * e i j) ∧
      (∀ i, g i ^ (n + 1) = Polynomial.aeval t.x de * s i) ∧ φ.Separable ∧
      Polynomial.aeval θ φ = ∑ i, g i * tt i ∧
      ∀ y, IsIntegral (Algebra.adjoin L {t.x}) y → ∃ (F : Polynomial L) (u : Fin r → FL),
        (∀ i, IsIntegral (Algebra.adjoin L {t.x}) (u i)) ∧ y = Polynomial.aeval θ F + ∑ i, g i * u i := by
  classical
  have := isDedekindDomain_integralClosure_adjoin₃ t
  have := finiteType_integralClosure_adjoin₂ t
  set R := Algebra.adjoin L {t.x} with hR
  set A := integralClosure R FL with hA
  have hRint : ∀ p : Polynomial L, IsIntegral R (aeval t.x p) := fun p =>
    isIntegral_algebraMap (R := R) (A := FL) (x := (⟨aeval t.x p, aeval_mem_adjoin_singleton L t.x⟩ : R))
  let deA : A := ⟨aeval t.x de, hRint de⟩
  have hdeA : deA ≠ 0 := fun h => integralClosureTable_aeval_ne_zero t de hde (congrArg Subtype.val h)
  let J0 : Ideal A := Ideal.span {deA}
  let I : Ideal A := J0.radical
  have hJI : J0 ≤ I := Ideal.le_radical
  obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.2 hJI
  have hfg : I.FG := IsNoetherian.noetherian I
  obtain ⟨r, gA, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  have hgI : ∀ i, gA i ∈ I := fun i => hg ▸ Submodule.subset_span ⟨i, rfl⟩
  have hspan : ∀ z ∈ I, ∃ c : Fin r → A, z = ∑ i, gA i * c i := by
    intro z hz
    rw [← hg] at hz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hz
    exact ⟨c, by rw [← hc]; simp only [smul_eq_mul, mul_comm]⟩
  have key : ∀ z ∈ I * J', ∃ hA : Fin r → A, (∀ i, hA i ∈ J') ∧ z = ∑ i, gA i * hA i := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      obtain ⟨c, rfl⟩ := hspan a ha
      refine ⟨fun i => c i * b, fun i => Ideal.mul_mem_left _ _ hb, ?_⟩
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rintro x y ⟨hx, hx1, rfl⟩ ⟨hy, hy1, rfl⟩
      exact ⟨hx + hy, fun i => Ideal.add_mem _ (hx1 i) (hy1 i),
        by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩
  have hmem : deA ∈ I * J' := by rw [← hJ']; exact Ideal.mem_span_singleton_self deA
  obtain ⟨hA, hAJ, hde_sum⟩ := key deA hmem
  have hEij : ∀ i j, ∃ e : A, gA i * hA j = deA * e := by
    intro i j
    have : gA i * hA j ∈ J0 := by rw [hJ']; exact Ideal.mul_mem_mul (hgI i) (hAJ j)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨e, by rw [← he, mul_comm]⟩
  choose eA heA using hEij
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_refl I) hfg
  have hS : ∀ i, ∃ s : A, gA i ^ (n + 1) = deA * s := by
    intro i
    have : gA i ^ (n + 1) ∈ J0 :=
      hn (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow (hgI i) (n + 1)))
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨s, by rw [← hs, mul_comm]⟩
  choose sA hsA using hS
  have hI0 : I ≠ ⊥ := by
    intro h
    have := hJI (Ideal.mem_span_singleton_self deA)
    rw [h] at this
    exact hdeA ((Submodule.mem_bot A).1 this)
  have : Module.Finite L (A ⧸ I) := finite_quotient_of_isDedekindDomain_of_ne_bot L A I hI0
  have : IsReduced (A ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 (Ideal.radical_isRadical J0)
  obtain ⟨θB, φ, hsep, hφ, hgen⟩ := exists_separable_primitive_element_of_isReduced L (A ⧸ I)
  obtain ⟨θA, rfl⟩ := Ideal.Quotient.mk_surjective θB
  have hmk : ∀ F : Polynomial L, Ideal.Quotient.mk I (aeval θA F) = aeval (Ideal.Quotient.mk I θA) F :=
    fun F => (aeval_algHom_apply (Ideal.Quotient.mkₐ L I) θA F).symm
  have hval : ∀ F : Polynomial L, ((aeval θA F : A) : FL) = aeval (θA : FL) F :=
    fun F => (aeval_algHom_apply ((integralClosure R FL).val.restrictScalars L) θA F).symm
  obtain ⟨tA, htA⟩ := hspan (aeval θA φ) (by rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, hφ])
  refine ⟨n, r, fun i => gA i, fun i => hA i, fun i => sA i, fun i => tA i, fun i j => eA i j, θA, φ,
    fun i => (gA i).2, fun i => (hA i).2, fun i => (sA i).2, fun i => (tA i).2, fun i j => (eA i j).2,
    θA.2, ?_, ?_, ?_, hsep, ?_, ?_⟩
  · have := congrArg Subtype.val hde_sum
    simpa using this.symm
  · intro i j
    have := congrArg Subtype.val (heA i j)
    simpa using this
  · intro i
    have := congrArg Subtype.val (hsA i)
    simpa using this
  · rw [← hval]
    have := congrArg Subtype.val htA
    simpa using this
  · intro y hy
    obtain ⟨F, hF⟩ := hgen (Ideal.Quotient.mk I ⟨y, hy⟩)
    obtain ⟨u, hu⟩ := hspan (⟨y, hy⟩ - aeval θA F)
      (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk, hF, sub_self])
    refine ⟨F, fun i => u i, fun i => (u i).2, ?_⟩
    rw [← hval]
    have := congrArg Subtype.val hu
    simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul] at this
    linear_combination this

theorem exists_normality_certificate {L FL : Type} [Field L] [IsAlgClosed L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL)
    [Algebra.IsSeparable (IntermediateField.adjoin L {t.x}) FL] :
    ∃ C : NormalityCertificate L t.m, CertificatePolyIdentities t.c C ∧ CertificateElementIdentities (algebraMap L FL) t.x t.om C := by
  have hD : TableDiscriminant t.c ≠ 0 := tableDiscriminant_ne_zero t
  have hmon : (TableDiscriminant t.c * Polynomial.C (TableDiscriminant t.c).leadingCoeff⁻¹).Monic :=
    Polynomial.monic_mul_leadingCoeff_inv hD
  obtain ⟨n, r, g, h, s, tt, e, θ, φ, hg, hh, hs, htt, he, hθ, hsum, hGH, hGM, hsep, hφ, hrep⟩ :=
    exists_normality_ideal_data t _ hmon.ne_zero
  have hco : ∀ y : FL, IsIntegral (Algebra.adjoin L {t.x}) y →
      ∃ p, MulTableEval (algebraMap L FL) t.x t.om p = y :=
    fun y hy => (mem_span_monomial_iff_exists_mulTableEval t y).mp (t.full y hy)
  choose! P hP using hco
  have hxint : IsIntegral (Algebra.adjoin L {t.x}) t.x :=
    isIntegral_algebraMap (x := (⟨t.x, Algebra.self_mem_adjoin_singleton L t.x⟩ : Algebra.adjoin L {t.x}))
  obtain ⟨Fx, ux, hux, hx⟩ := hrep t.x hxint
  choose Fω uω huω hω using fun j => hrep (t.om j) (integralClosureTable_isIntegral t j)
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def φ).mp hsep
  refine ⟨⟨n + 1, r, TableDiscriminant t.c * Polynomial.C (TableDiscriminant t.c).leadingCoeff⁻¹,
    Polynomial.C (TableDiscriminant t.c).leadingCoeff⁻¹ *
      (TableDiscriminant t.c * Polynomial.C (TableDiscriminant t.c).leadingCoeff⁻¹) ^ n,
    fun i => P (g i), fun i => P (h i), fun i j => P (e i j), fun i => P (s i), P θ, φ, a, b,
    fun i => P (tt i), Fx, fun i => P (ux i), Fω, fun j i => P (uω j i)⟩, ⟨hmon, ?_, hab⟩, ?_⟩
  · show _ ^ (n + 1) = _
    rw [pow_succ']
    ring
  · have eg : ∀ i, MulTableEval (algebraMap L FL) t.x t.om (P (g i)) = g i := fun i => hP _ (hg i)
    have eh : ∀ i, MulTableEval (algebraMap L FL) t.x t.om (P (h i)) = h i := fun i => hP _ (hh i)
    have es : ∀ i, MulTableEval (algebraMap L FL) t.x t.om (P (s i)) = s i := fun i => hP _ (hs i)
    have ett : ∀ i, MulTableEval (algebraMap L FL) t.x t.om (P (tt i)) = tt i := fun i => hP _ (htt i)
    have ee : ∀ i j, MulTableEval (algebraMap L FL) t.x t.om (P (e i j)) = e i j :=
      fun i j => hP _ (he i j)
    have eθ : MulTableEval (algebraMap L FL) t.x t.om (P θ) = θ := hP _ hθ
    have eux : ∀ i, MulTableEval (algebraMap L FL) t.x t.om (P (ux i)) = ux i := fun i => hP _ (hux i)
    have euω : ∀ j i, MulTableEval (algebraMap L FL) t.x t.om (P (uω j i)) = uω j i :=
      fun j i => hP _ (huω j i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [eg, eh, ← Polynomial.aeval_def]
      exact hsum
    · intro i j
      simp only [eg, eh, ee, ← Polynomial.aeval_def]
      exact hGH i j
    · intro i
      simp only [eg, es, ← Polynomial.aeval_def]
      exact hGM i
    · simp only [eg, ett, eθ, ← Polynomial.aeval_def]
      exact hφ
    · simp only [eg, eux, eθ, ← Polynomial.aeval_def]
      exact hx
    · intro j
      simp only [eg, euω, eθ, ← Polynomial.aeval_def]
      exact hω j

end PadicSections.G.FunctionFieldLanglands
