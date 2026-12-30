import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.IndependenceBaseChange
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ConjugateBounds
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
def isIntegralExpSumOnProgression {Om : Type} [Field Om] (d a : ℕ) (g : ℕ → Om) : Prop := ∃ f, hasIntegralScaledCoeffs d a f ∧ ∀ k, 1 ≤ a + d * k → g (a + d * k) = ev f k
section
variable {Om : Type} [Field Om] {d a : ℕ}
theorem isIntegralExpSumOnProgression_congr {g g' : ℕ → Om} (h : isIntegralExpSumOnProgression d a g) (e : ∀ k, 1 ≤ a + d * k → g' (a + d * k) = g (a + d * k)) : isIntegralExpSumOnProgression d a g' :=
  let ⟨f, x, y⟩ := h; ⟨f, x, fun k hk => (e k hk).trans (y k hk)⟩
theorem isIntegralExpSumOnProgression_zero : isIntegralExpSumOnProgression d a (fun _ => (0 : Om)) := ⟨0, fun _ _ _ => ⟨0, isIntegral_zero, by simp⟩, by simp [ev]⟩
theorem isIntegralExpSumOnProgression_add {g g' : ℕ → Om} (h : isIntegralExpSumOnProgression d a g) (h' : isIntegralExpSumOnProgression d a g') : isIntegralExpSumOnProgression d a fun n => g n + g' n := by
  obtain ⟨f, x, y⟩ := h; obtain ⟨f', x', y'⟩ := h'
  refine ⟨f + f', fun z δ hδ => ?_, fun k hk => by simp only [expSum_add, y k hk, y' k hk]⟩
  obtain ⟨u, a1, a2⟩ := x z δ hδ; obtain ⟨u', b1, b2⟩ := x' z δ hδ
  exact ⟨u + u', a1.add b1, by simp [a2, b2, mul_add]⟩
theorem isIntegralExpSumOnProgression_sum {ι : Type} (s : Finset ι) (g : ι → ℕ → Om) (h : ∀ i, isIntegralExpSumOnProgression d a (g i)) : isIntegralExpSumOnProgression d a fun n => ∑ i ∈ s, g i n := by
  induction s using Finset.induction_on with
  | empty => exact isIntegralExpSumOnProgression_zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using isIntegralExpSumOnProgression_add (h i) ih
theorem isIntegral_int_of_pow_eq_one {x : Om} {n : ℕ} (hn : 1 ≤ n) (h : x ^ n = 1) : IsIntegral ℤ x := IsIntegral.of_pow hn (h ▸ isIntegral_one)
theorem isIntegralExpSumOnProgression_mul_pow (hd : 1 ≤ d) (u δ₀ : Om) (hu : IsIntegral ℤ u) : isIntegralExpSumOnProgression d a fun n => u * δ₀ ^ n := by
  by_cases h0 : δ₀ = 0
  · exact isIntegralExpSumOnProgression_congr isIntegralExpSumOnProgression_zero fun k hk => by rw [h0, zero_pow (by omega), mul_zero]
  refine ⟨Finsupp.single (Units.mk0 δ₀ h0 ^ d) (u * δ₀ ^ a), fun x δ hδ => ?_, fun k _ => by rw [expSum_single]; simp [pow_add, pow_mul, mul_assoc]⟩
  by_cases hx : Units.mk0 δ₀ h0 ^ d = x
  · subst hx
    have e : δ ^ d = δ₀ ^ d := by simpa using hδ
    have h1 : δ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at e; exact pow_ne_zero _ h0 e.symm
    refine ⟨u * (δ₀ / δ) ^ a, hu.mul ((isIntegral_int_of_pow_eq_one hd (by rw [div_pow, e, div_self (pow_ne_zero _ h0)])).pow _), ?_⟩
    rw [Finsupp.single_eq_same, div_pow]; field_simp
  · exact ⟨0, isIntegral_zero, by simp [Finsupp.single_apply, hx]⟩
end
theorem isIntegralExpSumOnProgression_twist (j : HR.Qb →+* PadicAlgCl l) {d a L : ℕ} (hd : 1 ≤ d) (h1 : L ∣ d) (h2 : L ∣ a) (κ : PadicAlgCl l) (P : List (HR.Qb × HR.Qbˣ)) (hP : ∀ x ∈ P, Cyc x.1) :
    isIntegralExpSumOnProgression d a fun n => j (exponentialPolynomialValue P (n / L)) * κ ^ n := by
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos h1 hd
  induction P with
  | nil => simpa [exponentialPolynomialValue] using isIntegralExpSumOnProgression_zero
  | cons x P ih =>
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (j x.2) L0
    have hx : IsIntegral ℤ x.1 := (Subring.closure_le (t := (integralClosure ℤ HR.Qb).toSubring)).2 (by rintro y ⟨n, hn, e⟩; exact isIntegral_int_of_pow_eq_one hn e) (hP x (by simp))
    refine isIntegralExpSumOnProgression_congr (isIntegralExpSumOnProgression_add (isIntegralExpSumOnProgression_mul_pow hd (j x.1) (δ * κ) (hx.map j.toIntAlgHom)) (ih fun y hy => hP y (by simp [hy]))) fun k _ => ?_
    obtain ⟨r, hr⟩ : L ∣ a + d * k := h2.add (h1.mul_right k)
    simp only [hr, Nat.mul_div_cancel_left _ L0, exponentialPolynomialValue, List.map_cons, List.sum_cons, map_add, map_mul, map_pow, ← hδ]
    ring
def restrictSystemToLargerSet (R : Sys C l S) (h : S ⊆ S') : Sys C l S' := ⟨R.c, R.d, R.hc, R.ρ, R.cont, R.fin, fun s a b => R.unr s a fun c => b (h c)⟩
theorem exists_twist_class_representatives (av : PointsAndPlaces l ka C S') (mg : Mrg l C S') {ι : Type} [Fintype ι] (R : ι → Sys C l S') (hR : ∀ i, (R i).Simple ∧ (R i).Pure) :
    ∃ (N : ℕ) (T : Fin N → Sys C l S') (o : ι → Fin N) (κ : ι → PadicAlgCl l), IsSimplePureDistinctList T ∧ ∀ i, (T (o i)).c ∣ (R i).c ∧
      ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, (R i).tr n z = (if (R i).c ∣ n then κ i ^ n else 0) * (T (o i)).tr n z := by
  let e := Fintype.equivFin ι
  obtain ⟨N, T, o, κ, h1, h2⟩ := mg.1 _ (fun i => R (e.symm i)) fun i => hR _
  refine ⟨N, T, fun i => o (e i), fun i => κ (e i), h1, fun i => ?_⟩
  obtain ⟨i, rfl⟩ := e.symm.surjective i
  simp only [Equiv.apply_symm_apply]
  refine ⟨(h2 i).1, fun n hn z hz => ?_⟩
  split_ifs with x
  · rw [Sys.tr, (h2 i).2.2 n hn x z hz, Multiset.sum_map_mul_left]; simp [Sys.tr]
  · rw [tr_eq_zero_of_not_dvd av _ hn hz x, zero_mul]
theorem exists_trace_eq_pow_mul_trace_of_twist (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) {sq : PadicAlgCl l} (cl : CuspidalClosureProperties l ka S sq) {k : ℕ} {A A' : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A) (hA' : Cusp k sq S A')
    (ht : A.IsUnramifiedTwist₂ S A') : ∃ c : PadicAlgCl l, (∀ io : PadicAlgCl l →+* ℂ, ‖io c‖ = 1) ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, A'.av C n z = c ^ n * A.av C n z := by
  obtain ⟨c, hc⟩ := ht
  by_cases x : ∃ V : P ka K, V.1 ∉ S ∧ V.deg ≠ 0
  · obtain ⟨V, v1, v2⟩ := x
    refine ⟨c, fun io => ?_, fun n hn z hz => ?_⟩
    · have f : ∀ y, IsOfFinOrder y → ‖io y‖ = 1 := fun y hy => by
        obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hy
        exact norm_eq_one_of_norm_pow_eq_one hn (by rw [← map_pow, e]; simp)
      have a1 := f _ (((cl k A).1 hA).2.2 V v1)
      have a2 := f _ (((cl k A').1 hA').2.2 V v1)
      obtain ⟨k1, φ, N, -, -, a3⟩ := hA
      rw [hc V v1, Sat.tw, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', (a3 V v1).2.1, map_mul, norm_mul, a1, mul_one, ← pow_mul, map_pow] at a2
      exact norm_eq_one_of_norm_pow_eq_one (Nat.mul_pos (by omega) k1) a2
    · obtain ⟨W, ⟨⟨u, a, b⟩, x, hr, -⟩, -⟩ := ((av.1 n hn).2 z hz).2.2
      rw [av_eq_powerSum h _ _ a W b, av_eq_powerSum h _ _ a W b, hc W x, Sat.tw, psm, psm, Multiset.map_map, ← Multiset.sum_map_mul_left]
      simp [mul_pow, ← pow_mul, Nat.mul_div_cancel' hr]
  · refine ⟨1, by simp, fun n hn z hz => ?_⟩
    obtain ⟨W, ⟨-, y, hr, -⟩, -⟩ := ((av.1 n hn).2 z hz).2.2
    exact absurd ⟨W, y, ne_zero_of_dvd_ne_zero (by omega) hr⟩ x
end PadicSections.G.FunctionFieldLanglands
