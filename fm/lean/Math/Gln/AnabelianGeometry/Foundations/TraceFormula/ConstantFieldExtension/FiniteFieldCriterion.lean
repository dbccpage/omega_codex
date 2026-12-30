import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Closure
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.LinearFormExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.SumClosureProperties
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {T : Finset (P ka K)} {n : ℕ}

theorem fx_one_coeff_map (h : IsAdmissibleCurveCoordinates C ka S) {σ : Type} (p : MvPolynomial σ ka) (u) : Fx C 1 ((p.map (algebraMap ka (Cl K))).coeff u) := by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  rw [CompatibilityTheory.MvPolynomial.coeff_map, Fx, mul_one, ← h.2.1, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem exists_place_hasCoordinateValuesAt {Y : Ce ka K} (hY : Y.IsValidConstantExtension) (a : Fin C.m → Y.kb) (H : ∀ p : MvPolynomial (Fin C.m) ka, aeval C.t p = 0 → aeval a p = 0) : ∃ V, HasCoordinateValuesAt C V a := by
  let f := (aeval (R := ka) C.t).toLinearMap
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l, hl⟩ := ((aeval (R := ka) a).toLinearMap ∘ₗ g).exists_extend
  have e1 : ∀ p, l (aeval C.t p) = aeval a p := fun p => by
    refine (LinearMap.congr_fun hl (f.rangeRestrict p)).trans (sub_eq_zero.1 ((map_sub (aeval (R := ka) a) _ _).symm.trans (H _ ?_)))
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict p))
  obtain ⟨Λ, q⟩ := exists_linearForm_extension hY l
  let E := aeval (R := Y.kb) fun i => algebraMap K Y.L (C.t i)
  have e2 : ∀ p, Λ (E p) = eval a p := fun p => by
    induction p using MvPolynomial.induction_on' with
    | monomial u c =>
      have := (q _).trans (e1 (monomial u 1))
      simp only [aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow] at this
      simp only [E, aeval_monomial, ← Algebra.smul_def, map_smul, Finsupp.prod, this, eval_monomial, smul_eq_mul]
    | add p p' hp hp' => simp only [map_add, hp, hp']
  let E' := E.toRingHom.rangeRestrict
  obtain ⟨B, b1, b2⟩ := Ideal.image_subset_nonunits_valuationSubring ((RingHom.ker (eval a)).map E') fun r => by
    obtain ⟨p, p1, p2⟩ := (Ideal.mem_map_iff_of_surjective E' E.toRingHom.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 r)
    have p3 : E p = E 1 := (congrArg Subtype.val p2).trans (map_one E).symm
    have := e2 p
    rw [p3, e2, map_one, p1] at this
    exact one_ne_zero this
  have b3 : ∀ i, B.valuation (algebraMap K Y.L (C.t i) - algebraMap Y.kb Y.L (a i)) < 1 := fun i =>
    B.mem_nonunits_iff.1 (b2 ⟨_, Ideal.mem_map_of_mem E' (x := X i - MvPolynomial.C (a i)) (by simp), show E _ = _ by simp [E]⟩)
  by_cases hB : B = ⊤
  · have := hY.1
    obtain ⟨V⟩ := FunctionFieldLFunctionRoots.nonempty_place_of_isFunField₂ (FunctionFieldLFunctionRoots.base_holds _ _ hY.2.2.1) hY.2.2.1
    refine ⟨V, fun i => ?_⟩
    have := b3 i
    rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, hB] at this
    rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₇]
    simp_all
  · exact ⟨⟨B, fun c => b1 ⟨MvPolynomial.C c, by simp [E]⟩, hB⟩, b3⟩

variable [Fact C.p.Prime]
theorem valuation_below_lt_one_iff_aeval_eq_zero (h : IsAdmissibleCurveCoordinates C ka S) (hn : 1 ≤ n) {s z} (o : ValuationLiesOverPoint C s z) (hz : ∀ i, Fx C n (z i)) : (∀ i, C.t i ∈ below s) ∧
    ∀ p : MvPolynomial (Fin C.m) ka, (below s).valuation (aeval C.t p) < 1 ↔ aeval z p = 0 := by
  obtain ⟨_, hf⟩ := charP_closure_and_one_le_degree h
  have h1 : 2 ≤ C.p ^ (C.f * n) := Nat.one_lt_pow (Nat.mul_pos hf hn).ne' h.1.one_lt
  have h2 : ∀ p : MvPolynomial (Fin C.m) ka, Fx C n (aeval z p) := fun p => by
    simpa only [eval_map, ← aeval_def] using frobeniusFixed_eval (fun u => frobeniusFixed_of_dvd (one_dvd n) (fx_one_coeff_map h p u)) hz
  have h3 : ∀ i, algebraMap K (Cl K) (C.t i) ∈ s := fun i => by
    simpa using add_mem ((s.valuation_le_one_iff _).1 (o.2 i).2.le) (FunctionFieldLFunctionRoots.mem_valuationSubring_of_pow_fixed s h1 (hz i))
  have h4 : ∀ p : MvPolynomial (Fin C.m) ka, s.valuation (algebraMap K (Cl K) (aeval C.t p) - aeval z p) < 1 := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [← IsScalarTower.algebraMap_apply]
    | add p q hp hq => rw [map_add, map_add, map_add, add_sub_add_comm]; exact s.valuation.map_add_lt hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, show ∀ a b c d : Cl K, a * b - c * d = b * (a - c) + c * (b - d) from fun _ _ _ _ => by ring]
      refine s.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
      · exact (mul_le_of_le_one_left' ((s.valuation_le_one_iff _).2 (h3 i))).trans_lt hp
      · exact (mul_le_of_le_one_left' ((s.valuation_le_one_iff _).2 (FunctionFieldLFunctionRoots.mem_valuationSubring_of_pow_fixed s h1 (h2 p)))).trans_lt (o.2 i).2
  refine ⟨h3, fun p => (comap_valuation_lt_one_iff_map _ _ _).trans ⟨fun q => FunctionFieldLFunctionRoots.eq_zero_of_pow_fixed_of_valuation_lt_one s h1 (h2 p) ?_, fun q => ?_⟩⟩
  · simpa using s.valuation.map_sub_lt q (h4 p)
  · simpa [q] using h4 p

theorem point_criterion_by_aeval_vanishing (h : IsAdmissibleCurveCoordinates C ka S) (hT : ∀ x, x ∈ T ↔ x.1 ∈ S) (hn : 1 ≤ n) {z : ClosureCoordinateTuple C} (hz : ∀ i, Fx C n (z i)) : z ∈ RationalChartPoints C S n ↔
    (∀ x ∈ T, ¬ ∀ p ∈ {p : MvPolynomial (Fin C.m) ka | (∀ i, C.t i ∈ x.1) → x.1.valuation (aeval C.t p) < 1}, aeval z p = 0) ∧
    ∀ p ∈ {p : MvPolynomial (Fin C.m) ka | aeval C.t p = 0}, aeval z p = 0 := by
  have := h.2.2.1
  refine ⟨fun ⟨⟨s, o, hs⟩, _⟩ => ?_, fun ⟨a, b⟩ => ⟨?_, hz⟩⟩
  · obtain ⟨v1, v2⟩ := valuation_below_lt_one_iff_aeval_eq_zero h hn o hz
    refine ⟨fun x hx q => hs ?_, fun p hp => (v2 p).1 (by rw [hp]; simp)⟩
    obtain ⟨W, hW⟩ := exists_place_below_eq h o.1
    rw [hW] at hs v2 ⊢
    have := PadicSections.H.place_isDiscreteValuationRing₂ h.2.2.2.1 W
    have ht : ∀ i, C.t i ∈ x.1 := by
      by_contra r
      exact one_ne_zero ((map_one _).symm.trans (q 1 fun r' => (r r').elim))
    have m : ∀ p : MvPolynomial (Fin C.m) ka, aeval C.t p ∈ x.1 := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simpa using x.2.1 c
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (ht i)
    rw [W.1.eq_of_le_of_ne_top (fun y hy => ?_) x.2.2]
    · exact (hT x).1 hx
    obtain ⟨b, hb, c, hc, e1, e2⟩ := (h.2.2.2.2.2.1 _ hs).2 y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hb hc
    obtain ⟨b, rfl⟩ := hb
    obtain ⟨c, rfl⟩ := hc
    have e3 : x.1.valuation (aeval C.t c) = 1 := le_antisymm ((x.1.valuation_le_one_iff _).2 (m c)) (not_lt.1 fun r => ((v2 c).2 (q c fun _ => r)).ne e1)
    rw [← x.1.valuation_le_one_iff, ← mul_one (x.1.valuation y), ← e3, ← map_mul, e3]
    exact (x.1.valuation_le_one_iff _).2 ((show y * aeval C.t c = aeval C.t b from e2) ▸ m b)
  · obtain ⟨Y, hY, rfl, ⟨ι⟩⟩ := exists_constantExtension_of_degree h.2.2.2.1 hn
    have : ∀ i, z i ∈ Set.range (cv Y ι) := fun i => range_cv_eq_fx h hY ι ▸ hz i
    choose c hc using this
    have e : ∀ p : MvPolynomial (Fin C.m) ka, aeval z p = cv Y ι (aeval c p) := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simp [cv, hY.2.2.2.2.1, ← IsScalarTower.algebraMap_apply]
      | add p q hp hq => simp only [map_add, cv] at *; rw [hp, hq]
      | mul_X p i hp => simp only [map_mul, cv, aeval_X] at *; rw [hp, hc]
    obtain ⟨V, hV⟩ := exists_place_hasCoordinateValuesAt hY c fun p hp => by simpa only [e, cv, map_eq_zero] using b p hp
    obtain ⟨s, o, -⟩ := (point_iff_hasCoordinateValuesAt h hY ι V c).2 hV
    rw [funext hc] at o
    refine ⟨s, o, fun r => ?_⟩
    obtain ⟨v1, v2⟩ := valuation_below_lt_one_iff_aeval_eq_zero h hn o hz
    obtain ⟨W, hW⟩ := exists_place_below_eq h o.1
    rw [hW] at r v1 v2
    exact a W ((hT W).2 r) fun p hp => (v2 p).1 (hp v1)

theorem finiteFieldCriterion_of_premises : FreeVariableSumClosure → CurveCutOutByPolynomials := by
  intro kit ka K _ _ _ C _ S T ok hT
  refine ⟨?_, fun n => finite_rationalChartPoints ok⟩
  have k := (kit ka K C S T ok hT).2 (Fin C.m)
  have zs : ∀ Y : Set (MvPolynomial (Fin C.m) ka), R0 C (Fin C.m) fun _ z => if ∀ p ∈ Y, aeval z p = 0 then 1 else 0 := fun Y => by
    obtain ⟨G, hG⟩ := IsNoetherian.noetherian (Ideal.span Y)
    refine ((k G).2.2.1 (fun i => i.1.map (algebraMap ka (Cl K))) fun i => fx_one_coeff_map ok _).1.imp fun L a n hn z hz => Eq.trans (if_congr ?_ rfl rfl) (a n hn z hz)
    simp only [eval_map, ← aeval_def, Subtype.forall]
    exact (Ideal.span_le (I := RingHom.ker (aeval z))).symm.trans (hG ▸ Ideal.span_le (I := RingHom.ker (aeval z)))
  have : ∀ (Y : P ka K → Set (MvPolynomial (Fin C.m) ka)) (Z : Set (MvPolynomial (Fin C.m) ka)) (s : Finset (P ka K)),
      R0 C (Fin C.m) fun _ z => if (∀ x ∈ s, ¬ ∀ p ∈ Y x, aeval z p = 0) ∧ ∀ p ∈ Z, aeval z p = 0 then 1 else 0 := fun Y Z s => by
    induction s using Finset.induction_on with
    | empty => simpa using zs Z
    | insert i s _ ih =>
      have m := (k Unit).1
      refine (m _ _ ih (m _ _ (zs (Y i)) (m _ _ ((k Unit).2.1 (-1) 1 (neg_mem (one_mem _))) ih).2).2).1.imp fun L a n hn x hx => Eq.trans ?_ (a n hn x hx)
      simp only [Finset.forall_mem_insert, Pi.mul_apply, Pi.add_apply, and_assoc]
      by_cases q : ∀ p ∈ Y i, aeval x p = 0
      · rw [if_pos q, if_neg fun r => r.1 q, Units.val_one]; ring
      · rw [if_neg q, zero_mul, add_zero]; exact if_congr (and_iff_right q) rfl rfl
  exact (this _ _ T).imp fun L a n hn z hz => Eq.trans (if_congr (point_criterion_by_aeval_vanishing ok hT hn hz) rfl rfl) (a n hn z hz)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
