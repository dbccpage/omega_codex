import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.AdaptedVector.SlicePairings
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_good
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction

open GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.FactorisationAtPlaces

variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {v : Pl k} [AdeleTopologyProperties k]

theorem pos (B : St_base) (hn : PoincareParseval.UnipotentQuotientFiniteMeasure) {A : G k m → ℂ} (c : Continuous A) (h : ∀ y g, Uni y → ‖A (y * g)‖ = ‖A g‖) (hi : Integrable (fun g => ‖A g‖ ^ 2) (qm k m 0)) {g₀} (h0 : A g₀ ≠ 0) :
    ∫ g, ‖A g‖ ^ 2 ∂qm k m 0 ≠ 0 := fun e => by
  obtain ⟨Ω, hΩ, hg⟩ := exists_compact_mem_nhds g₀
  obtain ⟨C, -, hC⟩ := (hn k m Ω hΩ).2
  have mF : Measurable fun g => ENNReal.ofReal (‖A g‖ ^ 2) := (c.norm.pow 2).measurable.ennreal_ofReal
  have h1 := hC _ mF (invq B.mat fun y g hy => by beta_reduce; rw [h y g hy.1])
  have h2 : ∫⁻ g, ENNReal.ofReal (‖A g‖ ^ 2) ∂qm k m 0 = 0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity), e, ENNReal.ofReal_zero]
  rw [le_antisymm ((setLIntegral_le_lintegral _ _).trans h2.le) zero_le, mul_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff mF, EventuallyEq, ae_restrict_iff' hΩ.measurableSet] at h1
  have h3 : Ω ∩ {g | A g ≠ 0} ∈ 𝓝 g₀ := inter_mem hg (c.continuousAt.eventually_ne h0)
  refine (Measure.measure_pos_of_mem_nhds (Measure.haar : Measure (G k m)) h3).ne' (measure_mono_null ?_ h1)
  intro g hg hh
  have := hh hg.1
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
  exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 hg.2) 2))

omit [AdeleTopologyProperties k] in
theorem ne_nrm (B : St_base) {A : G k m → ℂ} (h : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 A) (y g) (hy : Uni y) : ‖A (y * g)‖ = ‖A g‖ := by rw [h y g hy, norm_mul, (B.psi k).2.1, one_mul]

theorem sq_int (B : St_base) (hn : PoincareParseval.UnipotentQuotientFiniteMeasure) {A : G k m → ℂ} (c : Continuous A) (h : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 A) (cn : HasCompactSupportModUnipotent A) : Integrable (fun g => ‖A g‖ ^ 2) (qm k m 0) := by
  have := intg hn (A := fun g => A g * A g) (c.mul c) (fun y g hy => by simp only [norm_mul, ne_nrm B h y g hy]) (cn.imp fun Ω h => ⟨h.1, fun g hg => h.2 g (left_ne_zero_of_mul hg)⟩)
  simpa only [norm_mul, sq] using this.norm

section
variable (P : AdelicFactorPlace k (v.adicCompletion k)) (hs : ∀ x, P.s x = ev v x) (hj : (P.j : GL (Fin m) _ →* _) = finitePlaceEmbedding v) (hπ : (P.π : G k m →* _) = gv v) (A : PoincareParseval.PlaceFactorProperties P m)
include hs hj hπ A

omit [AdeleTopologyProperties k] hs hπ in
theorem off_j (x) (g : G k m) : P.off (g * finitePlaceEmbedding v x) = P.off g := by rw [A.off.1, ← hj, A.off.2.2.1, mul_one]

omit [AdeleTopologyProperties k] hj in
theorem off_ne (B : St_base) {b : G k m → ℂ} (h : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 b) (y g) (hy : Uni y) :
    psi (algebraMap k (Ad k) 1 * ev v (sup 0 (gv v y))) * b (P.off (y * g)) = psi (algebraMap k (Ad k) 1 * sup 0 y) * b (P.off g) := by
  obtain ⟨-, a, e⟩ := A.uni.2 y hy
  rw [A.off.1, h _ _ a, e, hs, hπ, mul_add, (B.psi k).1]; ring

omit [AdeleTopologyProperties k] hs hj hπ in
theorem logNormDet_off_unipotent_mul (B : St_base) (y g : G k m) (hy : Uni y) : lnd (P.off (y * g)) = lnd (P.off g) := by
  haveI := B.adl k
  have O := (B.om k m).lnd
  have : lnd (P.off y) = 0 := by
    have := O.2.2 1
    rw [map_one] at this
    unfold lnd at this ⊢
    rwa [((B.mat _ m).z0 _).2.2.2.2.2.2 (A.uni.2 y hy).2.1, ← map_one (GeneralLinearGroup.det (n := Fin m))]
  rw [A.off.1, O.2.1, this, zero_add]

omit [AdeleTopologyProperties k] hs in
theorem lnd_add_mul_log_eq_lnd_off (B : St_base) (g : G k m) (j : ℤ) (h : ‖(gv v g).val.det‖ = q v ^ (-j)) : lnd g + j * Real.log (q v) = lnd (P.off g) := by
  haveI := B.adl k
  conv_lhs => rw [← A.off.2.2.2.2 g, (B.om k m).lnd.2.1, hj, hπ, GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed (B.cmp k m) (B.ln k), GeneralLinearGroup.val_det_apply, h, Real.log_zpow]
  push_cast; ring

theorem nrm (B : St_base) (hP : GlobalIntegralFactorisation₂) (hn : PoincareParseval.UnipotentQuotientFiniteMeasure) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {t : v.adicCompletion k} (ht : t ≠ 0) {D : ℕ}
    {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (W1 : IsLocalWhittakerType v 1 W) (W2 : IsRightCongruenceInvariant t W) (W3 : Sp ϖ D W) {b : G k m → ℂ} (c : Continuous b) (ne : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 b)
    (hi : ∀ j, Integrable (fun g => ‖P.placeTensor (fj W j) b g‖ ^ 2) (qm k m 0)) :
    ∃ z : ℝ, 0 ≤ z ∧ ∀ j, ∫ g, ‖P.placeTensor (fj W j) b g‖ ^ 2 ∂qm k m 0 = (AdaptedFunctions.cf v ϖ W (fun h => conj (W (up m.le_succ h))) j).re * z := by
  refine ⟨∫ h in {h | NK v h}, ‖b (P.off h)‖ ^ 2 ∂qm k m 0, integral_nonneg fun _ => by positivity, fun j => ?_⟩
  have e : ∀ g, (fun h => fj W j h * conj (W (up m.le_succ h))) (gv v g) * ((‖b (P.off g)‖ ^ 2 : ℝ) : ℂ) = ((‖P.placeTensor (fj W j) b g‖ ^ 2 : ℝ) : ℂ) := fun g => by
    unfold AdelicFactorPlace.placeTensor fj
    rw [hπ]
    beta_reduce
    split_ifs
    · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul]; push_cast; ring
    · simp
  have := fac B hP hϖ ht (f := fun h => fj W j h * conj (W (up m.le_succ h))) (Fo := fun g => ((‖b (P.off g)‖ ^ 2 : ℝ) : ℂ)) (fun y g hy => ?_) (fun x hx g => ?_)
    (continuous_ofReal.comp ((c.comp A.cont.2.2).norm.pow 2)) (fun y g hy => ?_) (fun x h => by beta_reduce; rw [off_j P hj A]) (by simp only [e]; exact (hi j).ofReal)
  · simp only [e] at this
    rw [integral_complex_ofReal, integral_complex_ofReal, localZeta_mul_eq_coeff B hϖ W3] at this
    simpa using congrArg Complex.re this
  · beta_reduce
    rw [wh_fj_of_wh B W1 j y g hy, map_mul, W1 _ _ (uni_up B hy).1, (uni_up B hy).2, map_mul]
    have := Complex.mul_conj (psi (algebraMap k (Ad k) 1 * ev v (sup 0 y)))
    rw [Complex.normSq_eq_norm_sq, (B.psi k).2.1] at this
    linear_combination (norm := (push_cast; ring1)) fj W j g * conj (W (up m.le_succ g)) * this
  · beta_reduce
    rw [lt_fj_of_lt B W2 j x hx, map_mul, W2 _ (GeneralLinearForms.Proofs₂.MaximalCompactMean.up_Kl B.cmp B.mat v hx)]
  · have := congrArg norm (off_ne P hs hπ A B ne y g hy)
    rw [norm_mul, norm_mul, (B.psi k).2.1, (B.psi k).2.1, one_mul, one_mul] at this
    beta_reduce
    rw [this]
end

theorem term (B : St_base) {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k} (ht : t ≠ 0) {D : ℕ} {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (W2 : IsRightCongruenceInvariant t W) (W3 : Sp ϖ D W) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : Fin m → ℤ, ∀ κ ∈ KO v m, q v ^ twoRhoPairing l * (c * ‖W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ))‖ ^ 2) ≤ (AdaptedFunctions.cf v ϖ W (fun h => conj (W (up m.le_succ h))) (∑ i, l i)).re := by
  obtain ⟨c, hc, h⟩ := exists_mul_le_re_compactMean (m := m) B ht
  have q0 : 0 < q v := by linarith [q_gt v]
  have H : ∀ l : Fin m → ℤ, ∀ κ ∈ KO v m, q v ^ twoRhoPairing l * (c * ‖W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ))‖ ^ 2) ≤
      ((q v : ℂ) ^ twoRhoPairing l * mK v fun κ => W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ)) * conj (W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ)))).re := fun l κ hκ => by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← ofReal_zpow, re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left (h (fun κ => ‖W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ))‖ ^ 2) (fun x hx g => ?_) (fun _ => by positivity) κ hκ) (by positivity)
    beta_reduce
    rw [← mul_assoc, map_mul, W2 _ (GeneralLinearForms.Proofs₂.MaximalCompactMean.up_Kl B.cmp B.mat v hx)]
  refine ⟨c, hc, fun l κ hκ => ?_⟩
  rw [lc_eq B W3, Complex.re_sum]
  have p : ∀ l' ∈ BoundedWeightsOfDegree m D (∑ i, l i), _ := fun l' _ => le_trans (by positivity) (H l' 1 (one_mem _))
  by_cases e : W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ)) = 0
  · rw [e]; simpa using Finset.sum_nonneg p
  · exact (H l κ hκ).trans (Finset.single_le_sum p (mem_boundedWeightsOfDegree (W3 l κ hκ e) rfl))

end GeneralLinearForms.Proofs₂.FiniteTemperedness_good
