import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (compactMean_mul_left B0_meas isClosed_maximalCompact)

theorem chi {z : ℂ} (hz : z ≠ 0) (s : ℝ) : z ^ (s : ℂ) * conj (((conj z)⁻¹) ^ (s : ℂ)) = 1 := by
  have hw : (conj z)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero _).2 hz)
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  have e : (conj z)⁻¹ = (((Complex.normSq z)⁻¹ : ℝ) : ℂ) * z := by
    rw [Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, mul_comm]
  have ha : Complex.arg (conj z)⁻¹ = Complex.arg z := by rw [e, Complex.arg_real_mul _ (inv_pos.2 hn)]
  have hl : conj (Complex.log (conj z)⁻¹) = -Complex.log z := by
    rw [Complex.log, Complex.log, ha, norm_inv, Complex.norm_conj, Real.log_inv]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_conj, ← Complex.exp_add, map_mul, hl, Complex.conj_ofReal]
  simp

theorem real_eq {X : Type} [MeasurableSpace X] (ν : Measure X) {r₁ r₂ : X → ℝ} (h1 : Integrable r₁ ν) (h2 : Integrable r₂ ν)
    (Hp : ∫⁻ x, ENNReal.ofReal (r₁ x) ∂ν = ∫⁻ x, ENNReal.ofReal (r₂ x) ∂ν) (Hn : ∫⁻ x, ENNReal.ofReal (-r₁ x) ∂ν = ∫⁻ x, ENNReal.ofReal (-r₂ x) ∂ν) :
    ∫ x, r₁ x ∂ν = ∫ x, r₂ x ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part h2, Hp, Hn]

theorem int_eq {X : Type} [MeasurableSpace X] (ν : Measure X) {g₁ g₂ : X → ℂ} (h1 : Integrable g₁ ν) (h2 : Integrable g₂ ν)
    (H : ∀ c : ℂ, ∫⁻ x, ENNReal.ofReal (c * g₁ x).re ∂ν = ∫⁻ x, ENNReal.ofReal (c * g₂ x).re ∂ν) : ∫ x, g₁ x ∂ν = ∫ x, g₂ x ∂ν := by
  apply Complex.ext
  · have a1 := Complex.reCLM.integral_comp_comm h1
    have a2 := Complex.reCLM.integral_comp_comm h2
    simp only [Complex.reCLM_apply] at a1 a2
    rw [← a1, ← a2]
    refine real_eq ν h1.re h2.re ?_ ?_
    · simpa using H 1
    · simpa using H (-1)
  · have a1 := Complex.imCLM.integral_comp_comm h1
    have a2 := Complex.imCLM.integral_comp_comm h2
    simp only [Complex.imCLM_apply] at a1 a2
    rw [← a1, ← a2]
    refine real_eq ν h1.im h2.im ?_ ?_
    · simpa using H (-Complex.I)
    · simpa using H Complex.I

section gen
variable {K : Type} [NormedField K] {n : ℕ} {J : Subgroup (GL (Fin n) K)} {ν : Measure (GL (Fin n) K)}

theorem nu_right (h : IsHaarProbabilityOn J ν) {y₀ : GL (Fin n) K} (hy : y₀ ∈ J) (f : GL (Fin n) K → ℂ) : ∫ y, f (y * y₀) ∂ν = ∫ y, f y ∂ν := by
  conv_rhs => rw [← (h.inv y₀ hy).2]
  exact ((Homeomorph.mulRight y₀).measurableEmbedding.integral_map f).symm

theorem nu_int (h : IsHaarProbabilityOn J ν) (hJ : IsCompact (J : Set (GL (Fin n) K))) {θ : GL (Fin n) K → ℂ} (hθ : Continuous θ) : Integrable θ ν := by
  have := h.prob
  obtain ⟨C, hC⟩ := hJ.exists_bound_of_continuousOn hθ.continuousOn
  exact Integrable.of_bound hθ.aestronglyMeasurable C (h.ae.mono fun y hy => hC y hy)

theorem uniq [SecondCountableTopology (GL (Fin n) K)] (h : IsHaarProbabilityOn J ν) (hJ : IsCompact (J : Set (GL (Fin n) K))) (m : Measure (GL (Fin n) K)) [IsFiniteMeasure m]
    (hm : ∀ᵐ p ∂m, p ∈ J) (hi : ∀ y ∈ J, ∀ f : GL (Fin n) K → ℂ, Continuous f → ∫ p, f (y * p) ∂m = ∫ p, f p ∂m)
    {θ : GL (Fin n) K → ℂ} (hθ : Continuous θ) : (m.real Set.univ : ℂ) * ∫ y, θ y ∂ν = ∫ p, θ p ∂m := by
  have := h.prob
  have hint : Integrable (Function.uncurry fun (p : GL (Fin n) K) (y : GL (Fin n) K) => θ (y * p)) (m.prod ν) := by
    obtain ⟨C, hC⟩ := hJ.exists_bound_of_continuousOn hθ.continuousOn
    refine Integrable.of_bound (hθ.comp (continuous_snd.mul continuous_fst)).aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm, Measure.quasiMeasurePreserving_snd.ae h.ae] with z h1 h2
    exact hC _ (J.mul_mem h2 h1)
  have e1 : ∫ p, ∫ y, θ (y * p) ∂ν ∂m = (m.real Set.univ : ℂ) * ∫ y, θ y ∂ν := by
    rw [integral_congr_ae (hm.mono fun p hp => nu_right h hp θ), integral_const]; simp
  have e2 : ∫ y, ∫ p, θ (y * p) ∂m ∂ν = ∫ p, θ p ∂m := by
    rw [integral_congr_ae (h.ae.mono fun y hy => hi y hy θ hθ), integral_const]; simp
  rw [← e1, ← e2, integral_integral_swap hint]
end gen

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {v : Pl k} {n : ℕ}

theorem compactMean_eq_integral [SecondCountableTopology (GL (Fin n) (v.adicCompletion k))] (hc : St_cmp) {ν : Measure (GL (Fin n) (v.adicCompletion k))} (h : IsHaarProbabilityOn (KO v n) ν)
    (hJ : IsCompact (KO v n : Set (GL (Fin n) (v.adicCompletion k)))) (hV : ((Measure.haar : Measure (G k n)) (B0 k n)).toReal ≠ 0)
    {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : Continuous θ) : mK v θ = ∫ y, θ y ∂ν := by
  have hfin : (Measure.haar : Measure (G k n)) (B0 k n) ≠ ⊤ := fun e => hV (by rw [e]; rfl)
  have hg : Measurable (gv (n := n) v : G k n → _) := ((hc k n).cont.2.2 v).measurable
  let m : Measure (GL (Fin n) (v.adicCompletion k)) := ((Measure.haar : Measure (G k n)).restrict (B0 k n)).map (gv v)
  have : IsFiniteMeasure ((Measure.haar : Measure (G k n)).restrict (B0 k n)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have : IsFiniteMeasure m := Measure.isFiniteMeasure_map _ _
  have im : ∀ f : GL (Fin n) (v.adicCompletion k) → ℂ, Continuous f → ∫ p, f p ∂m = ∫ y in B0 k n, f (gv v y) ∂Measure.haar := fun f hf =>
    integral_map hg.aemeasurable hf.aestronglyMeasurable
  have hmass : m.real Set.univ = ((Measure.haar : Measure (G k n)) (B0 k n)).toReal := by
    rw [Measure.real, Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
  have key : ∀ f : GL (Fin n) (v.adicCompletion k) → ℂ, ∫ y in B0 k n, f (gv v y) ∂Measure.haar = mK v f * ((Measure.haar : Measure (G k n)) (B0 k n)).toReal := fun f => by
    unfold mK; rw [div_mul_cancel₀]; exact_mod_cast hV
  have := uniq h hJ m ((ae_map_iff hg.aemeasurable (isClosed_maximalCompact hc v).measurableSet).2 (ae_restrict_of_forall_mem (B0_meas hc) fun y hy => hy.2 v))
    (fun y hy f hf => by rw [im (fun p => f (y * p)) (hf.comp (continuous_const_mul y)), im _ hf, key (fun p => f (y * p)), key f, compactMean_mul_left hc v hy f]) hθ
  rw [im _ hθ, key, hmass, mul_comm] at this
  exact (mul_right_cancel₀ (by exact_mod_cast hV) this).symm

end GeneralLinearForms.Proofs₂.InducedPairingInvariance
