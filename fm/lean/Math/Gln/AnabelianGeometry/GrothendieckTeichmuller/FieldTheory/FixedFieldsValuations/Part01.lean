import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem transcendental_tt : Transcendental ℚ tt := by
  intro ha
  apply RatFunc.transcendental_X (K := ℚ)
  convert (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ (RatFunc ℚ) RatFuncClosure₂)
    (algebraMap (RatFunc ℚ) RatFuncClosure₂).injective).1 ha using 1
  exact Subsingleton.elim _ _

theorem tt_mem_Ri : tt ∈ IntegralOverRatPolynomial := by
  show IsIntegral (Algebra.adjoin ℚ {tt}) tt
  exact isIntegral_algebraMap (R := Algebra.adjoin ℚ {tt}) (A := RatFuncClosure₂)
    (x := ⟨tt, Algebra.subset_adjoin (Set.mem_singleton _)⟩)

theorem transcendental_of_Par (u : RatFuncClosure₂) (hu : Par u) : Transcendental ℚ u := by
  intro hua
  have htt : IsIntegral (Algebra.adjoin ℚ {u}) tt := (hu tt).1 tt_mem_Ri
  have : Algebra.IsIntegral ℚ (Algebra.adjoin ℚ {u}) :=
    Algebra.IsIntegral.adjoin (fun x hx => by
      rcases Set.mem_singleton_iff.1 hx with rfl; exact hua.isIntegral)
  exact transcendental_tt (isIntegral_trans tt htt).isAlgebraic

theorem fixedFieldValuationFact8_holds : AV8 := by
  intro J u hu hJ
  have hJu : IsAlgebraic ℚ (J u) := mem_algebraicClosure_iff.1 hJ
  exact transcendental_of_Par u hu ((isAlgebraic_algHom_iff J.toRatAlgHom J.injective).1 hJu)

theorem isIntegral_adjoin_eval_map (u : RatFuncClosure₂) (r : Qb[X]) :
    IsIntegral (Algebra.adjoin ℚ {u}) (eval u (r.map (algebraMap Qb RatFuncClosure₂))) := by
  have hu : IsIntegral (Algebra.adjoin ℚ {u}) u :=
    isIntegral_algebraMap (R := Algebra.adjoin ℚ {u}) (A := RatFuncClosure₂)
      (x := ⟨u, Algebra.subset_adjoin (Set.mem_singleton _)⟩)
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, eval_add]; exact hp.add hq
  | monomial n a =>
    rw [map_monomial, eval_monomial]
    have ha : IsIntegral ℚ (algebraMap Qb RatFuncClosure₂ a) := mem_algebraicClosure_iff'.1 a.2
    exact (ha.tower_top).mul (hu.pow n)

theorem comp_evalRingHom_comp_mapRingHom (J : RatFuncClosure₂ →+* ℂ) (u : RatFuncClosure₂) :
    (J.comp (evalRingHom u)).comp (mapRingHom (algebraMap Qb RatFuncClosure₂)) =
      (evalRingHom (J u)).comp (mapRingHom (J.comp (algebraMap Qb RatFuncClosure₂))) := by
  refine RingHom.ext fun r => ?_
  simp only [RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom]
  rw [← Polynomial.map_map]
  conv_rhs => rw [eval_map, eval₂_hom]

theorem fixedFieldValuationFact9_of_fact6 (h6 : FixedFieldValuationFact6) : FixedFieldValuationFact9 := by
  intro J u hu q z hq hcf hz
  set j : Qb →+* ℂ := J.comp (algebraMap Qb RatFuncClosure₂) with hj
  have hr : Set.range j = kk := (h6 j).1
  have hl : q ∈ lifts (mapRingHom j) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have h1 : q.coeff n ∈ lifts j := by
      rw [lifts_iff_coeff_lifts]
      intro m
      rw [hr]
      exact hcf n m
    obtain ⟨r, hr'⟩ := (lifts_iff_set_range _).1 h1
    exact ⟨r, by simpa using hr'⟩
  obtain ⟨q0, hq0, -, hm0⟩ := lifts_and_natDegree_eq_and_monic hl hq
  set P : RatFuncClosure₂[X] := (q0.map (mapRingHom (algebraMap Qb RatFuncClosure₂))).map (evalRingHom u) with hPdef
  have hPm : P.Monic := (hm0.map _).map _
  have hP : P = (P.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hPm
  have hPJ : P.map J = q.map (evalRingHom (J u)) := by
    rw [hPdef, ← hq0, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map, comp_evalRingHom_comp_mapRingHom]
  have hz' : eval z (P.map J) = 0 := by
    rw [hPJ, map_evalRingHom_eval]
    exact hz
  have hprod : (P.roots.map (fun a => z - J a)).prod = 0 := by
    rw [eval_map, hP, eval₂_multiset_prod, Multiset.map_map] at hz'
    simpa [Function.comp_def] using hz'
  obtain ⟨w, hw, hwz⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hprod)
  refine ⟨w, ?_, (sub_eq_zero.1 hwz).symm⟩
  refine (hu w).2 ?_
  let A := integralClosure (Algebra.adjoin ℚ {u}) RatFuncClosure₂
  have hcA : ∀ n, P.coeff n ∈ A := by
    intro n
    rw [hPdef, coeff_map, coeff_map]
    exact isIntegral_adjoin_eval_map u (q0.coeff n)
  have hlA : P ∈ lifts (algebraMap A RatFuncClosure₂) := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨P.coeff n, hcA n⟩, rfl⟩
  obtain ⟨p, hp, -, hpm⟩ := lifts_and_natDegree_eq_and_monic hlA hPm
  have hwA : IsIntegral A w := by
    refine ⟨p, hpm, ?_⟩
    rw [eval₂_eq_eval_map, hp]
    exact (mem_roots hPm.ne_zero).1 hw
  exact isIntegral_trans w hwA

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
