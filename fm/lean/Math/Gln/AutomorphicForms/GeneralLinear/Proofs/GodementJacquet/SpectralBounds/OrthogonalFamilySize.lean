import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SpectralBounds.OrthogonalSums
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.ConvolutionSymmetric

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OrthogonalCuspFamilyBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition (linear_cuspidal_and_centralInvariant integrable_kernel_mul godement_convolution_bound cvB)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {M : (Ad k)ˣ} {α : G k n → ℝ}

theorem convolution_sum_mul (K : Ker M α) {ι : Type} (s : Finset ι) (Φ : ι → AdelicBoundedContinuous k n) (c : ι → ℂ) (g : G k n) :
    cv α (fun x => ∑ i ∈ s, c i * Φ i x) g = ∑ i ∈ s, c i * cv α (Φ i) g := by
  have hI : ∀ i ∈ s, Integrable (fun y => (α y : ℂ) * (c i * Φ i (g * y))) (Measure.haar : Measure (G k n)) := fun i _ => by
    refine ((integrable_kernel_mul K (Φ i).continuous g).const_mul (c i)).congr (Eventually.of_forall fun y => ?_)
    show c i * ((α y : ℂ) * Φ i (g * y)) = (α y : ℂ) * (c i * Φ i (g * y))
    ring
  simp only [cv, Finset.mul_sum]
  rw [integral_finsetSum _ hI]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]; congr 1; funext y; ring

theorem point (ha : St_avg) (K : Ker M α) [IsFiniteMeasure (mu0 k n)] (C : ℝ)
    (hC : ∀ F : G k n → ℂ, Continuous F → IsCuspidalFunction₂ F → IsPositiveScalarInvariant F → Integrable F (mu0 k n) → ∀ g, ‖cv α F g‖ ≤ C * ∫ x, ‖F x‖ ∂mu0 k n)
    {ι : Type} (s : Finset ι) (Φ : ι → AdelicBoundedContinuous k n) (hΦ : ∀ i ∈ s, IsCuspidalFunction₂ (Φ i) ∧ IsPositiveScalarInvariant (Φ i)) (hp : ∀ i ∈ s, 0 < n2 (Φ i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ip (Φ i) (Φ j) = 0) (g : G k n) :
    ∑ i ∈ s, ‖cv α (Φ i) g‖ ^ 2 / n2 (Φ i) ≤ C ^ 2 * (mu0 k n).real Set.univ := by
  set c : ι → ℂ := fun i => conj (cv α (Φ i) g) / (n2 (Φ i) : ℂ) with hc
  set T : ℝ := ∑ i ∈ s, ‖cv α (Φ i) g‖ ^ 2 / n2 (Φ i) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hp i hi).le
  obtain ⟨V, -, hV⟩ := linear_cuspidal_and_centralInvariant (k := k) (m := n) ha
  set F : AdelicBoundedContinuous k n := ∑ i ∈ s, c i • Φ i with hF
  have hFV : F ∈ V := V.sum_mem fun i hi => V.smul_mem _ ((hV _).2 (hΦ i hi))
  have hFe : ⇑F = fun x => ∑ i ∈ s, c i * Φ i x := by
    funext x; simp [hF]
  have hcz := (hV _).1 hFV
  have h1 : cv α F g = (T : ℂ) := by
    rw [hFe, convolution_sum_mul K, hT]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc]; simp only
    rw [div_mul_eq_mul_div, Complex.conj_mul']
  have h2 : T ≤ C * ∫ x, ‖F x‖ ∂mu0 k n := by
    have := hC F F.continuous hcz.1 hcz.2 (F.integrable _) g
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg hT0] at this
  have h3 : ∫ x, ‖F x‖ ^ 2 ∂mu0 k n = T := by
    rw [hFe]; simp only
    rw [sq_sum (mu0 k n) s Φ c ho, hT]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpi := hp i hi
    show ‖c i‖ ^ 2 * n2 (Φ i) = _
    rw [hc]; simp only
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    field_simp
  have h4 := mean_sq (mu0 k n) F
  rw [h3] at h4
  have hm0 : 0 ≤ ∫ x, ‖F x‖ ∂mu0 k n := integral_nonneg fun _ => norm_nonneg _
  have h5 : T ^ 2 ≤ C ^ 2 * ((mu0 k n).real Set.univ * T) := by
    calc T ^ 2 ≤ (C * ∫ x, ‖F x‖ ∂mu0 k n) ^ 2 := pow_le_pow_left₀ hT0 h2 2
      _ = C ^ 2 * (∫ x, ‖F x‖ ∂mu0 k n) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  by_contra hlt
  rw [not_le] at hlt
  have hV0 : 0 ≤ C ^ 2 * (mu0 k n).real Set.univ := mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hTp : 0 < T := lt_of_le_of_lt hV0 hlt
  nlinarith [mul_lt_mul_of_pos_right hlt hTp]

theorem core (ha : St_avg) (hg : GodementBound) (h1 : ConvolutionLevelProperties) (hn : 0 < n) (K : Ker M α) [IsFiniteMeasure (mu0 k n)] (C c : ℝ)
    (hC : ∀ F : G k n → ℂ, Continuous F → IsCuspidalFunction₂ F → IsPositiveScalarInvariant F → Integrable F (mu0 k n) → ∀ g, ‖cv α F g‖ ≤ C * ∫ x, ‖F x‖ ∂mu0 k n)
    {ι : Type} (s : Finset ι) (Φ : ι → AdelicBoundedContinuous k n) (hΦ : ∀ i ∈ s, IsCuspidalFunction₂ (Φ i) ∧ IsPositiveScalarInvariant (Φ i)) (hp : ∀ i ∈ s, 0 < n2 (Φ i))
    (hc : ∀ i ∈ s, c * n2 (Φ i) ≤ n2 (cv α (Φ i)))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ip (Φ i) (Φ j) = 0) :
    (s.card : ℝ) * c ≤ C ^ 2 * (mu0 k n).real Set.univ * (mu0 k n).real Set.univ := by
  have hI : ∀ i ∈ s, Integrable (fun g => ‖cv α (Φ i) g‖ ^ 2 / n2 (Φ i)) (mu0 k n) := fun i hi => by
    obtain ⟨ψ, e, -⟩ := cvB hg h1 hn K (Φ i) (Φ i).continuous (hΦ i hi).1 (hΦ i hi).2 ((Φ i).integrable _)
    rw [← e]
    exact (int_sq (mu0 k n) ψ).div_const _
  have e1 : ∫ g, ∑ i ∈ s, ‖cv α (Φ i) g‖ ^ 2 / n2 (Φ i) ∂mu0 k n = ∑ i ∈ s, n2 (cv α (Φ i)) / n2 (Φ i) := by
    rw [integral_finsetSum _ hI]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_div]; rfl
  have e2 : ∫ g, ∑ i ∈ s, ‖cv α (Φ i) g‖ ^ 2 / n2 (Φ i) ∂mu0 k n ≤ ∫ _g, C ^ 2 * (mu0 k n).real Set.univ ∂mu0 k n :=
    integral_mono (integrable_finsetSum _ hI) (integrable_const _) fun g => point ha K C hC s Φ hΦ hp ho g
  rw [e1, integral_const, smul_eq_mul] at e2
  have e3 : (s.card : ℝ) * c ≤ ∑ i ∈ s, n2 (cv α (Φ i)) / n2 (Φ i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => (le_div_iff₀ (hp i hi)).2 (hc i hi)
  linarith

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.ConvolutionPairingAdjoint → ConverseTheoremPreliminaries.ConvolutionLevelProperties → ConverseTheoremPreliminaries.GodementBound → OrthogonalCuspidalFamilyCardBound := by
  intro hb hslz hsa2 hcv1 hgod k _ _ _ n M α c hn K hc
  haveI := (hslz k n hn).1
  obtain ⟨C, -, hC⟩ := godement_convolution_bound hgod hn K
  refine ⟨⌈C ^ 2 * (mu0 k n).real Set.univ * (mu0 k n).real Set.univ / c⌉₊, fun ι s φ h ho => ?_⟩
  have ex : ∀ i, ∃ Φ : AdelicBoundedContinuous k n, i ∈ s → ⇑Φ = φ i := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨⟨h1, ⟨B, hB⟩, -, -⟩, -⟩ := h i hi
      exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (φ i) h1 B hB, fun _ => rfl⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  choose Φ hΦ using ex
  have hp : ∀ i ∈ s, 0 < n2 (Φ i) := fun i hi => by
    obtain ⟨⟨-, -, h3, h4⟩, -, h6, -⟩ := h i hi
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun e => h6 ?_
    have := (hsa2 k n (fun _ => 0) (Φ i) hn continuous_const (fun _ _ _ => rfl) (fun _ _ => rfl) (integrable_zero _ _ _)
      (by rw [hΦ i hi]; exact h3) (by rw [hΦ i hi]; exact h4)).2.1 e.symm
    rw [← hΦ i hi, this]; rfl
  have := core hb.avg hgod hcv1 hn K C c hC s Φ (fun i hi => by rw [hΦ i hi]; exact ⟨(h i hi).2.1, (h i hi).1.2.2.2⟩) hp
    (fun i hi => by rw [hΦ i hi]; exact (h i hi).2.2.2) (fun i hi j hj hij => by rw [hΦ i hi, hΦ j hj]; exact ho i hi j hj hij)
  have h2 : (s.card : ℝ) ≤ C ^ 2 * (mu0 k n).real Set.univ * (mu0 k n).real Set.univ / c := (le_div_iff₀ hc).2 this
  exact_mod_cast h2.trans (Nat.le_ceil _)

end GeneralLinearForms.GodementJacquet.OrthogonalCuspFamilyBound
