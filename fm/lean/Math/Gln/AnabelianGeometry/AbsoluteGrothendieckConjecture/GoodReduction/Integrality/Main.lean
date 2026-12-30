import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Integrality.Monic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ResidueDiscs.Valuation

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)
noncomputable section

theorem mem_valuationSubring_of_monic_relation₂ {F : Type} [Field F] (V : ValuationSubring F) {y : F} {n : ℕ} (e : ℕ → F) (he : ∀ i : ℕ, e i ∈ V)
    (h : y ^ n + ∑ i ∈ Finset.range n, e i * y ^ i = 0) : y ∈ V := by
  by_contra hn
  have hv : 1 < V.valuation y := by
    rw [← V.valuation_le_one_iff] at hn
    exact not_le.mp hn
  have h1 : V.valuation (∑ i ∈ Finset.range n, e i * y ^ i) < V.valuation y ^ n := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (zero_lt_one.trans hv).ne') fun i hi => ?_
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (he i)))
      (pow_lt_pow_right₀ hv (Finset.mem_range.1 hi))
  rw [eq_neg_of_add_eq_zero_right h, Valuation.map_neg, map_pow] at h1
  exact lt_irrefl _ h1

theorem eval2_monic_eq_pow_add_sum_range {A F : Type} [CommRing A] [CommRing F] (f : A →+* F) {G : A[X]} (hG : G.Monic) (y : F) :
    G.eval₂ f y = y ^ G.natDegree + ∑ i ∈ Finset.range G.natDegree, f (G.coeff i) * y ^ i := by
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, map_one, one_mul, add_comm]

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

theorem place_val_aeval {Q : Place k X.F} {s : X.F} {a : k} (h : Val Q s a) (q : k[X]) : Val Q (aeval s q) (q.eval a) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add]; exact GoodReductionLogForms.disc_vadd hp hq
  | monomial n c => rw [aeval_monomial, eval_monomial]; exact GoodReductionLogForms.val_mul_at_place (GoodReductionLogForms.val_at_place_algebraMap Q c) (GoodReductionLogForms.val_pow_at_place h n)

theorem place_val_sum_range {Q : Place k X.F} (f : ℕ → X.F) (a : ℕ → k) (h : ∀ i : ℕ, Val Q (f i) (a i)) (n : ℕ) :
    Val Q (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, a i) := by
  induction n with
  | zero => simp [Val]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact GoodReductionLogForms.disc_vadd ih (h n)

theorem exists_eq_aeval_and_reduction_mem_place (s : R.O) (P : Place κ Y.F) (hP : R.r s ∈ P.1) {q : k[X]}
    (h : ∀ j : ℕ, algebraMap k X.F (q.coeff j) ∈ R.O) : ∃ o : R.O, (o : X.F) = aeval (s : X.F) q ∧ R.r o ∈ P.1 := by
  refine ⟨∑ j ∈ Finset.range (q.natDegree + 1), ⟨_, h j⟩ * s ^ j, ?_, ?_⟩
  · rw [aeval_eq_sum_range]
    simp [Algebra.smul_def]
  · rw [map_sum]
    refine sum_mem fun j _ => ?_
    obtain ⟨d, hd⟩ := R.cst _ (h j)
    rw [map_mul, map_pow, hd]
    exact mul_mem (P.2.1 d) (pow_mem hP j)

theorem integrality_of_monic (hM : Mon_Cut R) : Int_Cut R := by
  intro s φ hs hφ
  obtain ⟨G, hG, hc, h0⟩ := hM s φ hs hφ
  rw [eval2_monic_eq_pow_add_sum_range _ hG] at h0
  have h0' : (φ : X.F) ^ G.natDegree + ∑ i ∈ Finset.range G.natDegree,
      aeval (s : X.F) (G.coeff i) * (φ : X.F) ^ i = 0 := h0
  refine ⟨fun P hP => ?_, fun Q a c ha hsa hφc => ?_⟩
  · choose o ho hr using fun i : ℕ => exists_eq_aeval_and_reduction_mem_place R s P hP (hc i)
    have h1 : φ ^ G.natDegree + ∑ i ∈ Finset.range G.natDegree, o i * φ ^ i = 0 := by
      apply Subtype.ext
      simpa [ho] using h0'
    refine mem_valuationSubring_of_monic_relation₂ P.1 (n := G.natDegree) _ hr ?_
    simpa using congrArg R.r h1
  · have h1 := GoodReductionLogForms.disc_vadd (GoodReductionLogForms.val_pow_at_place hφc G.natDegree) (place_val_sum_range _ _
      (fun i : ℕ => GoodReductionLogForms.val_mul_at_place (place_val_aeval hsa (G.coeff i)) (GoodReductionLogForms.val_pow_at_place hφc i)) G.natDegree)
    rw [h0'] at h1
    have h2 := GoodReductionLogForms.val_at_place_unique h1 (by simpa using GoodReductionLogForms.val_at_place_algebraMap Q 0)
    refine mem_valuationSubring_of_monic_relation₂ R.O (n := G.natDegree) (fun i : ℕ => aeval (algebraMap k X.F a) (G.coeff i))
      (fun i => aeval_mem_valuationSubring_of_coeff_mem R.O ha (hc i)) ?_
    simpa [aeval_algebraMap_apply] using congrArg (algebraMap k X.F) h2

theorem integrality_of_coordinates_of_bases (hC : Crd_Cut R) (hB : ExistsBasisWithReducedBasis R) : Int_Cut R := integrality_of_monic R (monic_integrality R hC hB)

end
end AbsoluteGrothendieck.ReductionOfPlaces
