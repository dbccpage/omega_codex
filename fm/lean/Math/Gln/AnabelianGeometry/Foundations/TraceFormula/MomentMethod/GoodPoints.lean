import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.PointsAndPlaces
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ProductCoefficients
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K}
theorem admissible_of_subset_of_finite (h : IsAdmissibleCurveCoordinates C ka S) (h1 : S ⊆ S') (h2 : S'.Finite) : IsAdmissibleCurveCoordinates C ka S' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h2, fun V hV => h.2.2.2.2.2.1 V fun a => hV (h1 a), h.2.2.2.2.2.2⟩
theorem below_eq_of_liesOver (h : IsAdmissibleCurveCoordinates C ka S) {s s' z} (a : ValuationLiesOverPoint C s z) (b : ValuationLiesOverPoint C s' z) : below s = below s' := by
  obtain ⟨g, -, rfl⟩ := h.2.2.2.2.2.2 s s' z a b
  ext x; simp [below, act]
theorem av_eq_powerSum {Om : Type} [Field Om] (h : IsAdmissibleCurveCoordinates C ka S) (A : Sat ka K Om) (n : ℕ) {s z} (a : ValuationLiesOverPoint C s z) (V : P ka K) (hV : below s = V.1) :
    A.av C n z = psm (A V) (n / V.deg) := by
  have e : ∃ V : P ka K, ∃ s, ValuationLiesOverPoint C s z ∧ below s = V.1 := ⟨V, s, a, hV⟩
  obtain ⟨s', b, c⟩ := e.choose_spec
  have : e.choose = V := Subtype.ext (by rw [← c, ← hV]; exact below_eq_of_liesOver h b a)
  rw [Sat.av, dif_pos e, this]
theorem XQ_antitone (h1 : S ⊆ S') {n z} (h : z ∈ RationalChartPoints C S' n) : z ∈ RationalChartPoints C S n :=
  ⟨let ⟨s, a, b⟩ := h.1; ⟨s, a, fun c => b (h1 c)⟩, h.2⟩
theorem frobeniusTwist_frobeniusTwist (a b : ℕ) (z : ClosureCoordinateTuple C) : th C a (th C b z) = th C (b + a) z := by
  ext i; simp [th, mul_add, pow_add, pow_mul]
theorem frobeniusTwist_mul_eq_self_of_mem_rationalChartPoints {n z} (h : z ∈ RationalChartPoints C S n) (k : ℕ) : th C (n * k) z = z := by
  induction k with
  | zero => ext i; simp [th]
  | succ k ih => rw [mul_add, ← frobeniusTwist_frobeniusTwist, ih, mul_one]; ext i; exact h.2 i
theorem card_filter_not_apart_le {n : ℕ} (hn : 1 ≤ n) (Y : Finset (ClosureCoordinateTuple C)) (hY : ∀ y ∈ Y, y ∈ RationalChartPoints C S n) :
    ∀ z ∈ Y, (Y.filter fun y => ¬ (Apart C z y ∧ Apart C y z)).card ≤ n := by
  intro z hz
  refine (Finset.card_le_card (t := (Finset.range n).image fun b => th C b z) fun y hy => ?_).trans (Finset.card_image_le.trans (by simp))
  obtain ⟨hy, h⟩ := Finset.mem_filter.1 hy
  have : ∃ b, th C b z = y := by
    by_contra! h1
    refine h ⟨h1, fun b hb => h1 ((n - 1) * b) ?_⟩
    rw [← hb, frobeniusTwist_frobeniusTwist, show b + (n - 1) * b = n * b by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; simp [add_mul], frobeniusTwist_mul_eq_self_of_mem_rationalChartPoints (hY y hy)]
  obtain ⟨b, rfl⟩ := this
  refine Finset.mem_image.2 ⟨b % n, Finset.mem_range.2 (Nat.mod_lt _ hn), ?_⟩
  conv_rhs => rw [← Nat.div_add_mod b n, ← frobeniusTwist_frobeniusTwist, frobeniusTwist_mul_eq_self_of_mem_rationalChartPoints (hY z hz)]
theorem valuation_eq_one_of_mem_algebraicClosure [Finite ka] (s : ValuationSubring (Cl K)) (x : algebraicClosure ka (Cl K)) (hx : x ≠ 0) : s.valuation (x : Cl K) = 1 := by
  have hi : IsIntegral ka (x : Cl K) := (mem_algebraicClosure_iff'.1 x.2)
  have := IntermediateField.adjoin.finiteDimensional hi
  have : Finite (IntermediateField.adjoin ka {(x : Cl K)}) := Module.finite_of_finite ka
  let y : IntermediateField.adjoin ka {(x : Cl K)} := ⟨x, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hy : y ≠ 0 := fun h => hx (Subtype.ext (congrArg (fun w : IntermediateField.adjoin ka {(x : Cl K)} => (w : Cl K)) h))
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (Units.mk0 y hy))
  have e2 : (x : Cl K) ^ n = 1 := congrArg (fun u : (IntermediateField.adjoin ka {(x : Cl K)})ˣ => (u.1 : Cl K)) e
  have := congrArg s.valuation e2
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_left hn.ne').1 this
theorem exists_point_aeval_eq_zero_of_relation (h : IsAdmissibleCurveCoordinates C ka S) {s z} (a : ValuationLiesOverPoint C s z) : ∃ z' : Fin C.m → algebraicClosure ka (Cl K), (∀ i, z i = algebraMap _ (Cl K) (z' i)) ∧
    ∀ P : MvPolynomial (Fin C.m) (algebraicClosure ka (Cl K)), MvPolynomial.aeval (fun i => algebraMap K (Cl K) (C.t i)) P = 0 → MvPolynomial.aeval z' P = 0 := by
  have := h.2.2.1
  have hz : ∀ i, z i ∈ algebraicClosure ka (Cl K) := fun i => by
    obtain ⟨n, hn, e⟩ := (a.2 i).1
    exact mem_algebraicClosure_iff.2 ⟨Polynomial.X ^ (C.p ^ n) - Polynomial.X, FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega) h.1.one_lt, by simp [e]⟩
  have v1 : ∀ x : algebraicClosure ka (Cl K), s.valuation (x : Cl K) ≤ 1 := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (valuation_eq_one_of_mem_algebraicClosure s x hx).le
  refine ⟨fun i => ⟨z i, hz i⟩, fun _ => rfl, fun P hP => ?_⟩
  have key : ∀ P : MvPolynomial (Fin C.m) (algebraicClosure ka (Cl K)), s.valuation (MvPolynomial.aeval (fun i => algebraMap K (Cl K) (C.t i)) P -
      ((MvPolynomial.aeval (fun i => (⟨z i, hz i⟩ : algebraicClosure ka (Cl K))) P : algebraicClosure ka (Cl K)) : Cl K)) < 1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, map_add, IntermediateField.coe_add, add_sub_add_comm]
      exact Valuation.map_add_lt _ hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, IntermediateField.coe_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      have e : ∀ u u' t w : Cl K, u * t - u' * w = (u - u') * (t - w) + ((u - u') * w + (t - w) * u') := fun _ _ _ _ => by ring
      rw [e]
      have b := (a.2 i).2
      refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_of_le_one_right' b.le).trans_lt hp
      · exact (mul_le_of_le_one_right' (v1 _)).trans_lt hp
      · exact (mul_le_of_le_one_right' (v1 _)).trans_lt b
  by_contra h0
  have := key P
  rw [hP, zero_sub, Valuation.map_neg, valuation_eq_one_of_mem_algebraicClosure s _ h0] at this
  exact lt_irrefl _ this
theorem trdeg_algebraicClosure_le_one (h : IsAdmissibleCurveCoordinates C ka S) : Algebra.trdeg (algebraicClosure ka (Cl K)) (Cl K) ≤ 1 := by
  obtain ⟨x, -, hx⟩ := h.2.2.2.1.2.1
  have := IntermediateField.isAlgebraic_adjoin_iff_top.1 hx
  have h1 : Algebra.trdeg ka K ≤ 1 := by simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk ka ({x} : Set K)
  have h2 := trdeg_add_eq ka K (A := Cl K)
  have h3 := trdeg_add_eq ka (algebraicClosure ka (Cl K)) (A := Cl K)
  rw [trdeg_eq_zero (R := K), add_zero] at h2
  exact le_add_self.trans (h3.trans h2.symm).le |>.trans h1
theorem exists_card_filter_eval_update_eq_zero_le (h : IsAdmissibleCurveCoordinates C ka S) {t : ℕ} (F : MvPolynomial (Fin t × Fin C.m) (Cl K)) : ∃ B : ℕ, ∀ Y : Finset (ClosureCoordinateTuple C), (∀ y ∈ Y, ∃ s, ValuationLiesOverPoint C s y) →
    ∀ x : Fin t → ClosureCoordinateTuple C, (∀ a, ∃ s, ValuationLiesOverPoint C s (x a)) → MvPolynomial.eval (fun u => x u.1 u.2) F ≠ 0 →
      ∀ a, (Y.filter fun z => ¬ MvPolynomial.eval (fun u => Function.update x a z u.1 u.2) F ≠ 0).card ≤ B := by
  have := fun a : Fin t => exists_card_zeros_le_of_sum_monomials (trdeg_algebraicClosure_le_one h) (fun i => algebraMap K (Cl K) (C.t i)) {z | ∃ s, ValuationLiesOverPoint C s z} (fun z ⟨s, hs⟩ => exists_point_aeval_eq_zero_of_relation h hs)
    (fun (d : F.support) i => d.1 (a, i))
  choose B hB using this
  refine ⟨∑ a, B a, fun Y hY x hx h0 a => le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))⟩
  have e : ∀ z, MvPolynomial.eval (fun u => Function.update x a z u.1 u.2) F =
      ∑ d : F.support, (F.coeff d.1 * ∏ b ∈ Finset.univ.erase a, ∏ i, x b i ^ d.1 (b, i)) * ∏ i, z i ^ d.1 (a, i) := by
    intro z
    rw [MvPolynomial.eval_eq', ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fintype.prod_prod_type, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a), mul_assoc]
    simp only [Function.update_self]
    congr 2
    exact Finset.prod_congr rfl fun b hb => by simp only [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  refine hB a _ (x a) (hx a) (by rw [← e, Function.update_eq_self]; exact h0) _ fun z hz => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  exact ⟨hY z h1, by rw [← e]; exact not_not.1 h2⟩
end PadicSections.G.FunctionFieldLanglands
