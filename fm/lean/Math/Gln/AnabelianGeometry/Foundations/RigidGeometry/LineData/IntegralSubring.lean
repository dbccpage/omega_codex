import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.ProductIdeals
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.TopologicalNakayama
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem isClosed_finiteExtension_padicComplex {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : IsClosed (k.1 : Set ℂ_[l]) := by
  have : FiniteDimensional ℚ_[l] k.1.toSubalgebra.toSubmodule := k.2
  exact Submodule.closed_of_finiteDimensional k.1.toSubalgebra.toSubmodule
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
def IntegralRationalCoeffSubring (S : Sv P r) (U : Subring S.K) : Subring S.K where
  carrier := {x | x ∈ U ∧ S.CoverSeriesCondition x}
  mul_mem' {x y} hx hy := ⟨U.mul_mem hx.1 hy.1, (norm_mul_le x y).trans (mul_le_one₀ hx.2.1 (norm_nonneg y) hy.2.1),
    fun j n => mem_closedSubring_of_hasSum k.1.toSubring (isClosed_finiteExtension_padicComplex k) (S.C.mu x y j n) fun i => k.1.mul_mem (hx.2.2 j i) (hy.2.2 j (n - i))⟩
  one_mem' := ⟨U.one_mem, S.C.um.2.2.1, fun j n => by
    rw [co_one_apply_eq_ite S.C.toLr]; split_ifs
    · exact k.1.one_mem
    · exact k.1.zero_mem⟩
  add_mem' {x y} hx hy := by
    have := S.C.um.1
    refine ⟨U.add_mem hx.1 hy.1, (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx.2.1 hy.2.1), fun j n => ?_⟩
    rw [map_add, Pi.add_apply, Pi.add_apply]; exact k.1.add_mem (hx.2.2 j n) (hy.2.2 j n)
  zero_mem' := ⟨U.zero_mem, by simp, fun j n => by rw [map_zero]; exact k.1.zero_mem⟩
  neg_mem' {x} hx := ⟨U.neg_mem hx.1, by rw [norm_neg]; exact hx.2.1, fun j n => by
    rw [map_neg, Pi.neg_apply, Pi.neg_apply]; exact k.1.neg_mem (hx.2.2 j n)⟩

theorem integralRationalCoeffSubring_closed (S : Sv P r) (U : Subring S.K) (hU : IsClosed (U : Set S.K)) : IsClosed (IntegralRationalCoeffSubring S U : Set S.K) := by
  have : (IntegralRationalCoeffSubring S U : Set S.K) = (U : Set S.K) ∩ {x | ‖x‖ ≤ 1} ∩ ⋂ j, ⋂ n, (fun x => S.C.co x j n) ⁻¹' (k.1 : Set ℂ_[l]) := by
    ext x; simp [IntegralRationalCoeffSubring, Sv.CoverSeriesCondition, and_assoc]
  rw [this]
  exact (hU.inter (isClosed_le continuous_norm continuous_const)).inter
    (isClosed_iInter fun j => isClosed_iInter fun n => (isClosed_finiteExtension_padicComplex k).preimage (continuous_seriesCoeff S.C j n))

theorem isClosed_integralRationalCoeffSubring_A (S : Sv P r) : IsClosed (IntegralRationalCoeffSubring S S.C.A : Set S.K) := integralRationalCoeffSubring_closed S _ (isClosed_subring_A₂ S.C.toCe)
theorem isClosed_integralRationalCoeffSubring_B (S : Sv P r) : IsClosed (IntegralRationalCoeffSubring S S.C.B : Set S.K) := integralRationalCoeffSubring_closed S _ S.C.um.2.2.2
end D

section E
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem range_mul_vec_one_pair {K : Type} [CommRing K] (x g : K) : Set.range (fun q : Fin 2 => x * ![1, g] q) = {x, x * g} := by
  ext y; simp [Fin.exists_fin_two, eq_comm]

theorem range_vec_four {K : Type} [CommRing K] (a b c d : K) : Set.range ![a, b, c, d] = {a, b, c, d} := by
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  simp only [Set.insert_eq]

theorem factorProducts_mem {K : Type} [CommRing K] (U : Subring K) {n m : ℕ} (N : ℕ) (F : Fin n → Fin m → K)
    (hF : ∀ i q, F i q ∈ U) (q) : FactorProducts N F q ∈ U := by
  refine Fin.cases ?_ (fun q => ?_) q
  · simp only [FactorProducts, Fin.cons_zero]; exact U.one_mem
  · simp only [FactorProducts, Fin.cons_succ]; exact U.prod_mem fun p _ => hF _ _

theorem prod_pow_eq_prod_fin_prod {K : Type} [CommRing K] {n : ℕ} (N : ℕ) (d : Fin n → K) :
    ∏ i, d i ^ N = ∏ p : Fin n × Fin N, d p.1 := by
  rw [Fintype.prod_prod_type]; simp [Finset.prod_const]

theorem prod_pow_mul_factorProducts_mem {K : Type} [CommRing K] (U : Subring K) {n m : ℕ} (N : ℕ) (F : Fin n → Fin m → K) (d : Fin n → K)
    (hd : ∀ i, d i ∈ U) (hF : ∀ i q, d i * F i q ∈ U) (q) : (∏ i, d i ^ N) * FactorProducts N F q ∈ U := by
  refine Fin.cases ?_ (fun q => ?_) q
  · simp only [FactorProducts, Fin.cons_zero, mul_one]; exact U.prod_mem fun i _ => U.pow_mem (hd i) N
  · simp only [FactorProducts, Fin.cons_succ]
    rw [prod_pow_eq_prod_fin_prod, ← Finset.prod_mul_distrib]
    exact U.prod_mem fun p _ => hF _ _

theorem isUnit_prod_pow {K : Type} [CommRing K] {n : ℕ} (N : ℕ) (d : Fin n → K) (hd : ∀ i, IsUnit (d i)) : IsUnit (∏ i, d i ^ N) :=
  Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ => (hd i).pow N
end E

section F
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'} {T : Tm E S S'} {W : DoubleSeries S S'}

theorem termDenominator_mul_g (h : TermHasIntegralCoeffs T W) (i : Fin 3) : TermDenominator T W i * T.g W i = W.ψ T.y + W.C.c (T.p i).2 := by
  unfold Tm.g
  rw [mul_left_comm]
  have := Ring.mul_inverse_cancel _ (h.1 i)
  unfold TermDenominator at this ⊢
  rw [this, mul_one]

theorem termDenominator_mem_A (h : TermHasIntegralCoeffs T W) (i : Fin 3) : TermDenominator T W i ∈ W.C.A :=
  W.C.A.sub_mem h.2.2.2.2.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2.2.2.2.2 i).1

theorem term_numerator_mem_A (h : TermHasIntegralCoeffs T W) (i : Fin 3) : W.ψ T.y + W.C.c (T.p i).2 ∈ W.C.A :=
  W.C.A.add_mem h.2.2.2.2.2.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2.2.2.2.2 i).2

theorem termDenominator_zero_mem_coeffRing (h : TermHasIntegralCoeffs T W) : TermDenominator T W 0 ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S S.C.A) (isClosed_integralRationalCoeffSubring_A S) :=
  Subring.sub_mem _ h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1

theorem termDenominator_mem_coeffRing_of_ne_zero (h : TermHasIntegralCoeffs T W) (i : Fin 3) (hi : i ≠ 0) : TermDenominator T W i ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S S.C.B) (isClosed_integralRationalCoeffSubring_B S) :=
  Subring.sub_mem _ h.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2.2.1 i hi).1

theorem term_g_zero_mem_integralRational_A (h : TermHasIntegralCoeffs T W) : T.g W 0 ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S S.C.A) (isClosed_integralRationalCoeffSubring_A S) :=
  Subring.mul_mem _ (Subring.add_mem _ h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1) h.2.1

theorem term_g_one_mem_integralRational_B (h : TermHasIntegralCoeffs T W) : T.g W 1 ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S S.C.B) (isClosed_integralRationalCoeffSubring_B S) :=
  Subring.mul_mem _ (Subring.add_mem _ h.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2.2.1 1 (by decide)).2) h.2.2.1

theorem term_g_two_mem_integralRational_B (h : TermHasIntegralCoeffs T W) : T.g W 2 ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S S.C.B) (isClosed_integralRationalCoeffSubring_B S) :=
  Subring.mul_mem _ (Subring.add_mem _ h.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2.2.1 2 (by decide)).2) h.2.2.2.1
end F

theorem Id_of (hGc : AllTermsHaveIntegralCoeffs) (hP : ProductIdealsPointwise) : ProductPowerIdealGenerators := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' a ε E W n T α w hA hH N hN
  have hG : ∀ i, TermHasIntegralCoeffs (T i) W := fun i => hGc l f r r' k ρ R Ω κ P b S S' a ε E (T i) W
  have hF1 : ∀ i q, SourceFactorsPair T W i q ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S S.C.A) (isClosed_integralRationalCoeffSubring_A S) := by
    intro i q; fin_cases q
    · exact Subring.one_mem _
    · exact term_g_zero_mem_integralRational_A (hG i)
  have hF2 : ∀ i q, SourceFactorsQuadruple T W i q ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S S.C.B) (isClosed_integralRationalCoeffSubring_B S) := by
    intro i q; fin_cases q
    · exact Subring.one_mem _
    · exact term_g_one_mem_integralRational_B (hG i)
    · exact term_g_two_mem_integralRational_B (hG i)
    · exact Subring.mul_mem _ (term_g_one_mem_integralRational_B (hG i)) (term_g_two_mem_integralRational_B (hG i))
  have hy1 : (∏ i, TermDenominator (T i) W 0 ^ N) ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S S.C.A) (isClosed_integralRationalCoeffSubring_A S) :=
    Subring.prod_mem _ fun i _ => Subring.pow_mem _ (termDenominator_zero_mem_coeffRing (hG i)) N
  have hy2 : (∏ i, (TermDenominator (T i) W 1 * TermDenominator (T i) W 2) ^ N) ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S S.C.B) (isClosed_integralRationalCoeffSubring_B S) :=
    Subring.prod_mem _ fun i _ => Subring.pow_mem _ (Subring.mul_mem _ (termDenominator_mem_coeffRing_of_ne_zero (hG i) 1 (by decide)) (termDenominator_mem_coeffRing_of_ne_zero (hG i) 2 (by decide))) N
  refine ⟨_, _, FactorProducts N (SourceFactorsPair T W), FactorProducts N (SourceFactorsQuadruple T W), ∏ i, TermDenominator (T i) W 0 ^ N,
    ∏ i, (TermDenominator (T i) W 1 * TermDenominator (T i) W 2) ^ N,
    ⟨rfl, isUnit_prod_pow N _ fun i => (hG i).1 0, ?_, fun j m => ⟨hy1 j m, fun q => factorProducts_mem _ N _ hF1 q j m⟩⟩,
    ⟨rfl, isUnit_prod_pow N _ fun i => ((hG i).1 1).mul ((hG i).1 2), ?_, fun j m => ⟨hy2 j m, fun q => factorProducts_mem _ N _ hF2 q j m⟩⟩,
    fun s => ?_, fun ν u₂ v₂ hv j z hz => hP l f r r' k ρ R Ω κ P b S S' a ε E W n T α w hA hG N hN ν u₂ v₂ hv j z hz⟩
  · refine prod_pow_mul_factorProducts_mem W.C.A N _ _ (fun i => termDenominator_mem_A (hG i) 0) (fun i q => ?_)
    fin_cases q
    · change TermDenominator (T i) W 0 * 1 ∈ W.C.A
      rw [mul_one]; exact termDenominator_mem_A (hG i) 0
    · change TermDenominator (T i) W 0 * (T i).g W 0 ∈ W.C.A
      rw [termDenominator_mul_g (hG i)]; exact term_numerator_mem_A (hG i) 0
  · refine prod_pow_mul_factorProducts_mem W.C.A N _ _ (fun i => W.C.A.mul_mem (termDenominator_mem_A (hG i) 1) (termDenominator_mem_A (hG i) 2)) (fun i q => ?_)
    fin_cases q
    · change TermDenominator (T i) W 1 * TermDenominator (T i) W 2 * 1 ∈ W.C.A
      rw [mul_one]; exact W.C.A.mul_mem (termDenominator_mem_A (hG i) 1) (termDenominator_mem_A (hG i) 2)
    · change TermDenominator (T i) W 1 * TermDenominator (T i) W 2 * (T i).g W 1 ∈ W.C.A
      rw [mul_right_comm, termDenominator_mul_g (hG i)]; exact W.C.A.mul_mem (term_numerator_mem_A (hG i) 1) (termDenominator_mem_A (hG i) 2)
    · change TermDenominator (T i) W 1 * TermDenominator (T i) W 2 * (T i).g W 2 ∈ W.C.A
      rw [mul_assoc, termDenominator_mul_g (hG i)]; exact W.C.A.mul_mem (termDenominator_mem_A (hG i) 1) (term_numerator_mem_A (hG i) 2)
    · change TermDenominator (T i) W 1 * TermDenominator (T i) W 2 * ((T i).g W 1 * (T i).g W 2) ∈ W.C.A
      rw [show TermDenominator (T i) W 1 * TermDenominator (T i) W 2 * ((T i).g W 1 * (T i).g W 2) =
        (TermDenominator (T i) W 1 * (T i).g W 1) * (TermDenominator (T i) W 2 * (T i).g W 2) by ring, termDenominator_mul_g (hG i), termDenominator_mul_g (hG i)]
      exact W.C.A.mul_mem (term_numerator_mem_A (hG i) 1) (term_numerator_mem_A (hG i) 2)
  · refine forall_mul_factorProducts_mem_iff W.C.A N α (SourceFactorsPair T W) (SourceFactorsQuadruple T W) (fun i => rfl) (fun i => rfl) (fun i => ?_) s
    have e1 : Set.range (fun q => α i * SourceFactorsPair T W i q) = {α i, α i * (T i).g W 0} := range_mul_vec_one_pair _ _
    have e2 : Set.range (SourceFactorsQuadruple T W i) = {1, (T i).g W 1, (T i).g W 2, (T i).g W 1 * (T i).g W 2} := range_vec_four _ _ _ _
    rw [e1, e2]
    exact (hA i).2.2.2
end PadicSections.G.LocalCurveModels.Q
