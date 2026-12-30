import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FiniteStabilizer

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
theorem normal_eqLocusField_of_lf {M : Type} [Field M] (θ : RingAut M) (l : HasFiniteOrbits₂ θ) : Normal ((θ : M →+* M).eqLocusField (RingHom.id M)) M := normal_iff.2 fun x => by
  set F := (θ : M →+* M).eqLocusField (RingHom.id M)
  obtain ⟨n, n0, hn⟩ := l x
  have hP : (∏ i ∈ Finset.range n, (X - C ((θ ^ i) x))).map (θ : M →+* M) = ∏ i ∈ Finset.range n, (X - C ((θ ^ i) x)) := by
    have a := (Finset.prod_range_succ' (fun i => X - C ((θ ^ i) x)) n).symm.trans (Finset.prod_range_succ _ n)
    rw [hn, pow_zero, RingAut.one_apply] at a
    rw [Polynomial.map_prod, ← mul_right_cancel₀ (X_sub_C_ne_zero x) a]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [pow_succ']
  have mo := monic_prod_X_sub_C (fun i => (θ ^ i) x) (Finset.range n)
  obtain ⟨P, e, -, m⟩ := lifts_and_degree_eq_and_monic (f := algebraMap F M) ((lifts_iff_coeff_lifts _).2 fun j =>
    ⟨⟨_, by have := congrArg (coeff · j) hP; rwa [coeff_map] at this⟩, rfl⟩) mo
  have z : aeval x P = 0 := by
    rw [← eval_map_algebraMap, e, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 (Nat.pos_of_ne_zero n0)) (by simp)
  refine ⟨⟨P, m, z⟩, Splits.of_dvd (g := P.map (algebraMap F M)) ?_ ?_ (Polynomial.map_dvd _ (minpoly.dvd F x z))⟩
  · rw [e]; exact Splits.prod fun y _ => Splits.X_sub_C _
  · rw [e]; exact mo.ne_zero
theorem valuation_comap_lt_one_iff_map {A L : Type} [Field A] [Field L] (f : A →+* L) (O : ValuationSubring L) (a : A) : (O.comap f).valuation a < 1 ↔ O.valuation (f a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
theorem exists_inertia_element_extension (li : SenTheoryCharts.InertiaLifting) {M N : Type} [Field M] [CharZero M] [Field N] [Algebra M N] (θ : RingAut M) (l : HasFiniteOrbits₂ θ) (p : M[X]) (p0 : p ≠ 0) (hp : p.map (θ : M →+* M) = p) [h : IsSplittingField M N p]
    (R : ValuationSubring N) (i : Ine θ (R.comap (algebraMap M N))) : ∃ τ : RingAut N, Ine τ R ∧ ∀ z, τ (algebraMap M N z) = algebraMap M N (θ z) := by
  have nm := normal_eqLocusField_of_lf θ l
  set F := (θ : M →+* M).eqLocusField (RingHom.id M)
  obtain ⟨q, e⟩ := (mem_lifts (f := algebraMap F M) _).1 ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, by have := congrArg (coeff · j) hp; rwa [coeff_map] at this⟩, rfl⟩)
  have e' : q.map (algebraMap F N) = p.map (algebraMap M N) := by rw [← e, map_map, ← IsScalarTower.algebraMap_eq]
  have := IsSplittingField.finiteDimensional N p
  have : Algebra.IsAlgebraic F N := Algebra.IsAlgebraic.trans F M N
  have : Normal F N := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, IntermediateField.splits_of_mem_adjoin F N (S := Set.range (algebraMap M N) ∪ p.rootSet N) (fun y hy => ⟨Algebra.IsIntegral.isIntegral y, by
      rcases hy with ⟨y, rfl⟩ | hy
      · rw [minpoly.algebraMap_eq (algebraMap M N).injective, IsScalarTower.algebraMap_eq F M N, ← map_map]
        exact (nm.splits y).map _
      · refine Splits.of_dvd (g := q.map (algebraMap F N)) (e' ▸ h.splits) (e' ▸ map_ne_zero p0) (Polynomial.map_dvd _ (minpoly.dvd F y ?_))
        rw [← eval_map_algebraMap, e', eval_map_algebraMap]; exact (mem_rootSet.1 hy).2⟩) (by
    have hx : x ∈ Algebra.adjoin M (p.rootSet N) := by rw [h.adjoin_rootSet]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ (.inr hy)
    | algebraMap y => exact IntermediateField.subset_adjoin _ _ (.inl ⟨y, rfl⟩)
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b)⟩
  have : IsGalois F N := {}
  have : Normal F (IsScalarTower.toAlgHom F M N).fieldRange := Normal.of_algEquiv (IsScalarTower.toAlgHom F M N).equivFieldRange
  let s : M ≃ₐ[F] M := AlgEquiv.ofRingEquiv (f := θ) fun a => a.2
  have c : ∀ z, s.liftNormal N (algebraMap M N z) = algebraMap M N (θ z) := s.liftNormal_commutes N
  obtain ⟨t, t1, t2⟩ := li F N R (IsScalarTower.toAlgHom F M N).fieldRange (s.liftNormal N) (by
    rintro _ ⟨z, rfl⟩ hz
    change R.valuation (s.liftNormal N (algebraMap M N z) - algebraMap M N z) < 1
    rw [c, ← map_sub, ← valuation_comap_lt_one_iff_map]
    exact i z hz)
  exact ⟨t, t1, fun z => (t2 _ ⟨z, rfl⟩).trans (c z)⟩
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E] [IsScalarTower k F E]
theorem fixes_root_of_dvd_ord {W : Place k E} {V : Place k F} (h : W.1.comap (algebraMap F E) = V.1) {σ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) {f : F} {n : ℕ} {r : E} (f0 : f ≠ 0) (n0 : n ≠ 0)
    (d : (n : ℤ) ∣ ord V f) (e : r ^ n = algebraMap F E f) : σ r = r := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨b, hb⟩ := d
  have r0 : r ≠ 0 := fun a => f0 (by rw [a, zero_pow n0, eq_comm, map_eq_zero] at e; exact e)
  have t0 : algebraMap F E t ^ b ≠ 0 := zpow_ne_zero _ (by simpa using ht.1)
  have o : ord W (r / algebraMap F E t ^ b) = 0 := by
    have := ord_pow W r n
    rw [e, ord_algebraMap_eq_ramification_mul h ht, hb] at this
    rw [ord_div W r0 t0, ord_zpow]
    refine mul_left_cancel₀ (Int.natCast_ne_zero.2 n0) ?_
    linear_combination -this
  obtain ⟨c, hc⟩ := exists_hasValueAt W ((mem_iff_ord W _).2 o.ge)
  have c0 := value_ne_zero_of_ord_eq_zero hc (div_ne_zero r0 t0) o
  have z : (σ r / r) ^ n = 1 := by rw [div_pow, ← map_pow, e, σ.commutes, div_self (by simpa using f0)]
  have zi : IsIntegral k (σ r / r) := IsIntegral.of_pow (Nat.pos_of_ne_zero n0) (z ▸ isIntegral_one)
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible zi))
  have h1 := hasValueAt_map_of_stabilisesPlace hσ hc
  rw [map_div₀, map_zpow₀, σ.commutes, (div_eq_iff r0).1 ha.symm, mul_div_assoc] at h1
  have a1 := (mul_eq_right₀ c0).1 (hasValueAt_unique (hasValueAt_mul₂ (hasValueAt_const W a) hc) h1)
  rw [a1, map_one, eq_comm, div_eq_one_iff_eq r0] at ha
  exact ha
theorem ord_algebraMap_eq_of_trivial_decomposition {W : Place k E} {V : Place k F} (h : W.1.comap (algebraMap F E) = V.1) (a : ∀ σ : E ≃ₐ[F] E, stabilisesPlace W σ → σ = 1) (f : F) : ord W (algebraMap F E f) = ord V f := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have c := (card_placeDecompositionGroup h ht).1
  rw [(Subgroup.eq_bot_iff_forall (placeDecompositionGroup₂ (F := F) W)).2 a, Subgroup.card_bot] at c
  rw [ord_algebraMap_eq_ramification_mul h ht, show ord W (algebraMap F E t) = 1 by omega, one_mul]
end
theorem exists_functionField_isSplittingField {K : Type} [Field K] (M : CoordinatisedFunctionField K) (p : M.F[X]) : ∃ (N : CoordinatisedFunctionField K) (_ : Algebra M.F N.F), IsScalarTower (RatFunc K) M.F N.F ∧ IsScalarTower K M.F N.F ∧ IsSplittingField M.F N.F p := by
  obtain ⟨E, _, _, h⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra M.F E), IsSplittingField M.F E p := ⟨p.SplittingField, _, _, inferInstance⟩
  have := h.finiteDimensional
  let _ := ((algebraMap M.F E).comp (algebraMap (RatFunc K) M.F)).toAlgebra
  let _ := ((algebraMap M.F E).comp (algebraMap K M.F)).toAlgebra
  have a : IsScalarTower (RatFunc K) M.F E := .of_algebraMap_eq' rfl
  have b : IsScalarTower K M.F E := .of_algebraMap_eq' rfl
  have : IsScalarTower K (RatFunc K) E := .of_algebraMap_eq fun x => congrArg (algebraMap M.F E) (IsScalarTower.algebraMap_apply K (RatFunc K) M.F x)
  have : FiniteDimensional (RatFunc K) E := Module.Finite.trans M.F _
  exact ⟨{ F := E }, ‹_›, a, b, h⟩
theorem kummerCovers_of_g0_of_li : G0 → SenTheoryCharts.InertiaLifting → KummerTwoRoots := by
  intro _ li K _ _ _ M B θ f n hE l hf
  let p : M.F[X] := ∏ a, (X ^ n a - C (f a))
  have p1 : ∀ a, (X ^ n a - C (f a) : M.F[X]) ≠ 0 := fun a => X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (hf a).2.1) _
  have p0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => p1 a
  have : CharZero M.F := M.κ.charZero_iff M.κ.injective |>.1 inferInstance
  obtain ⟨N, _, _, _, sp⟩ := exists_functionField_isSplittingField M p
  have := sp.finiteDimensional
  have : Normal M.F N.F := .of_isSplittingField p
  have : IsGalois M.F N.F := {}
  have ex : ∀ a, ∃ r : N.F, r ^ n a = algebraMap _ _ (f a) := fun a => by
    have s := sp.splits.of_dvd (map_ne_zero p0) (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)))
    obtain ⟨r, hr⟩ := s.exists_eval_eq_zero (by rw [degree_map, degree_X_pow_sub_C (Nat.pos_of_ne_zero (hf a).2.1)]; simpa using (hf a).2.1)
    exact ⟨r, by simpa [sub_eq_zero] using hr⟩
  choose r hr using ex
  refine ⟨N, IsScalarTower.toAlgHom (RatFunc K) M.F N.F, r, fun W o => ?_, hr, exists_inertia_element_extension li θ l p p0 ?_⟩
  · obtain ⟨V, h⟩ := (fund (k := K) (F := M.F) N.F).1 W
    have ex : ∀ a, algebraMap M.F N.F (M.x - M.κ a) = N.x - N.κ a := fun a => by
      rw [map_sub, CoordinatisedFunctionField.x, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
    have v := valuation_sub_ev_lt_one (M := N) W o.1
    rw [← ex, ← valuation_comap_lt_one_iff_map, h, valuation_sub_const_lt_one_iff_ev (M := M)] at v
    have o' : CoordinatisedFunctionField.LiesOutside V B := ⟨v.1, v.2 ▸ o.2⟩
    have e := hE V o'
    rw [CoordinatisedFunctionField.e, if_pos v.1, v.2] at e
    rw [CoordinatisedFunctionField.e, if_pos o.1, ← ex, ← e]
    refine ord_algebraMap_eq_of_trivial_decomposition h (fun σ hσ => AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top sp.adjoin_rootSet fun y hy => ?_)) _
    have := (mem_rootSet.1 hy).2
    rw [map_prod, Finset.prod_eq_zero_iff] at this
    obtain ⟨a, -, ha⟩ := this
    exact fixes_root_of_dvd_ord h hσ (hf a).1 (hf a).2.1 ((hf a).2.2.2 V o') (by simpa [sub_eq_zero] using ha)
  · rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun a _ => by simp [(hf a).2.2.1]
end ProPGrothendieck.CurveFamilyReduction
