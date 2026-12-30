import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.GeometricSubgroup
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.AveragingPointCount
open HE DegreeCharacterDensity ArtinSchreierMonodromy
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
theorem int {R : Type} [CommRing R] [Algebra R K] {w a : K} (hw : w ∈ Set.range (algebraMap R K)) (h : ∀ V : ValuationSubring K, w ∈ V → a ∈ V) : IsIntegral R a := by
  obtain ⟨w, rfl⟩ := hw
  have : a ∈ (integralClosure R K).toSubring := by
    rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure R K).toSubring)]
    exact Subring.mem_iInf.2 fun V => h V.1 (V.2 (isIntegral_algebraMap (x := w)))
  exact this
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem cnt (hl : l ≠ C.p) : ∃ c : ℕ, ∀ n, 1 ≤ n → (RationalChartPoints C S n).ncard ≤ C.p ^ (C.f * n) * c := by
  have := h.2.2.1
  have fi : {V : ValuationSubring K | ∃ i, C.t i ∉ V}.Finite := h.2.2.2.2.1.subset fun V ⟨i, a⟩ => by_contra fun b => a ((h.2.2.2.2.2.1 V b).1 i)
  obtain ⟨_, ⟨W, rfl⟩, hw⟩ := IsCompactTestForm.pole h.2.2.2.1 (MvPolynomial.aeval (R := ka) C.t).range.toSubsemiring _ fi fun V ⟨i, a⟩ =>
    ⟨C.t i, ⟨MvPolynomial.X i, by simp⟩, not_le.1 fun b => a ((V.valuation_le_one_iff _).1 b)⟩
  let _ : Algebra ka[X] K := (aeval (MvPolynomial.aeval C.t W)).toRingHom.toAlgebra
  choose P p1 p2 using fun i => int (R := ka[X]) (a := C.t i) ⟨X, aeval_X _⟩ fun V a => by_contra fun b => (hw V ⟨i, b⟩).not_ge ((V.valuation_le_one_iff _).2 a)
  have key : ∀ (L : Type) [Field L] [Algebra ka L] (z : Fin C.m → L) i, MvPolynomial.aeval z ((P i).eval₂ (aeval W).toRingHom (.X i)) =
      (P i).eval₂ (aeval (MvPolynomial.aeval z W)).toRingHom (z i) := fun L _ _ z i => by
    refine (hom_eval₂ _ _ (MvPolynomial.aeval z).toRingHom _).trans ?_
    congr 1
    · ext <;> simp
    · simp
  refine ⟨∏ i, (P i).natDegree, fun n hn => ?_⟩
  obtain ⟨Φ, _, a, b⟩ := TestFunctionIndependence.fld h hn
  refine (Set.ncard_le_ncard (t := ↑(Finset.univ.biUnion fun x : Φ => Fintype.piFinset fun i => ((P i).map (aeval x.1).toRingHom).roots.toFinset)) ?_).trans ?_
  · rintro z ⟨⟨s, hs, -⟩, hz⟩
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨⟨_, (a _).2 (TestFunctionFixedPoints.fixed_aeval_of_fixed h hz W)⟩, by simp, Fintype.mem_piFinset.2 fun i => ?_⟩)
    rw [Multiset.mem_toFinset, mem_roots ((p1 i).map _).ne_zero, IsRoot, eval_map, ← key, TestFunctionFixedPoints.ev_zero h hl hs, key]
    exact (congrArg _ (p2 i)).trans_lt (by simp)
  · rw [Set.ncard_coe_finset, ← b]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun x _ => ?_
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun i _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
omit h [Fact C.p.Prime] in
theorem per {z : ClosureCoordinateTuple C} {b : ℕ} : th C b z = z ↔ Function.IsPeriodicPt (th C 1) b z := by
  have : (th C 1)^[b] z = th C b z := by
    induction b with
    | zero => ext; simp [th]
    | succ b ih => rw [Function.iterate_succ_apply', ih]; ext; simp [th, ← pow_mul, ← pow_add, mul_add]
  rw [← this]; rfl
theorem np (hl : l ≠ C.p) (fi : ∀ n, 1 ≤ n → (RationalChartPoints C S n).Finite) : ∃ c : ℕ, ∀ n, 1 ≤ n → ({z ∈ RationalChartPoints C S n | ¬ Prim C n z}.ncard : ℝ) ≤ c * ((C.p ^ (C.f * n) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨c, hc⟩ := cnt h hl
  refine ⟨c * C.p ^ C.f, fun n hn => ?_⟩
  have q : 2 ≤ C.p ^ C.f := Nat.one_lt_pow (Nat.ne_of_gt (chr h).2.2) h.1.one_lt
  have a : {z ∈ RationalChartPoints C S n | ¬ Prim C n z}.ncard ≤ c * C.p ^ C.f * (C.p ^ C.f) ^ (n / 2) := by
    calc _ ≤ (⋃ d ∈ Finset.Icc 1 (n / 2), RationalChartPoints C S d).ncard := by
          refine Set.ncard_le_ncard ?_ ((Finset.finite_toSet _).biUnion fun d hd => fi d (Finset.mem_Icc.1 hd).1)
          rintro z ⟨hz, u⟩
          simp only [Prim, not_forall, not_not] at u
          obtain ⟨b, b0, bn, u⟩ := u
          have v := per.2 ((per.1 u).gcd (per.1 (funext hz.2)))
          obtain ⟨k, hk⟩ := Nat.gcd_dvd_right b n
          have := Nat.gcd_le_left n b0
          refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Nat.gcd_pos_of_pos_left n b0, ?_⟩)) ⟨hz.1, congrFun v⟩
          have : 2 ≤ k := by by_contra e; interval_cases k <;> omega
          rw [Nat.le_div_iff_mul_le two_pos]; nlinarith
      _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), (C.p ^ C.f) ^ d * c := (Finset.set_ncard_biUnion_le _ _).trans
          (Finset.sum_le_sum fun d hd => by rw [← pow_mul]; exact hc d (Finset.mem_Icc.1 hd).1)
      _ ≤ _ := by
          rw [← Finset.sum_mul, mul_assoc, ← pow_succ', mul_comm]
          exact Nat.mul_le_mul_left _ (Nat.geomSum_lt q fun k hk => Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2).le
  refine (Nat.cast_le.2 a).trans ?_
  rw [Nat.cast_mul, ← Real.sqrt_eq_rpow]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (Nat.cast_nonneg _)
  rw [← Nat.cast_pow, Nat.cast_le, ← pow_mul, pow_mul C.p]
  exact Nat.pow_le_pow_right (by omega) (by omega)
end PadicSections.G.FunctionFieldLanglands.AveragingPointCount
